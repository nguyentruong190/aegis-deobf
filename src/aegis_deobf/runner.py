"""Async subprocess job runner, persistence, and CFG evaluation bridge for PUSHAN."""

from __future__ import annotations

import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import IO, Any

from .config import AegisConfig, detect_environment, find_arm64_bin, load_config, win_to_wsl_path
from .dump_reader import parse_eval_output, parse_pushan_progress
from .script_gen import generate_pushan_script


@dataclass
class JobRecord:
    """State and metadata for a background PUSHAN execution job."""

    job_id: str
    kind: str
    backend: str
    workdir: Path
    script_path: Path | None
    command: list[str]
    log_path: Path
    timeout_sec: int
    started_at: float
    finished_at: float | None = None
    exit_code: int | None = None
    status: str = "running"
    container_name: str | None = None
    error: str | None = None
    eval_metrics: dict[str, Any] | None = None
    _proc: subprocess.Popen | None = field(default=None, repr=False)
    _cancel_requested: bool = field(default=False, repr=False)
    _done_event: threading.Event = field(default_factory=threading.Event, repr=False)

    def to_meta_dict(self) -> dict[str, Any]:
        return {
            "job_id": self.job_id,
            "kind": self.kind,
            "backend": self.backend,
            "workdir": str(self.workdir),
            "script_path": str(self.script_path) if self.script_path else None,
            "command": self.command,
            "log_path": str(self.log_path),
            "timeout_sec": self.timeout_sec,
            "started_at": self.started_at,
            "finished_at": self.finished_at,
            "exit_code": self.exit_code,
            "status": self.status,
            "container_name": self.container_name,
            "error": self.error,
            "eval_metrics": self.eval_metrics,
        }

    @classmethod
    def from_meta_dict(cls, data: dict[str, Any]) -> JobRecord:
        status = str(data.get("status", "unknown"))
        if status == "running":
            status = "interrupted"
        rec = cls(
            job_id=str(data["job_id"]),
            kind=str(data.get("kind", "deobfuscate")),
            backend=str(data.get("backend", "local")),
            workdir=Path(data["workdir"]),
            script_path=Path(data["script_path"]) if data.get("script_path") else None,
            command=list(data.get("command") or []),
            log_path=Path(data["log_path"]),
            timeout_sec=int(data.get("timeout_sec", 1800)),
            started_at=float(data.get("started_at", 0.0)),
            finished_at=float(data["finished_at"]) if data.get("finished_at") is not None else None,
            exit_code=int(data["exit_code"]) if data.get("exit_code") is not None else None,
            status=status,
            container_name=data.get("container_name"),
            error=data.get("error") or ("Process interrupted when server restarted." if status == "interrupted" else None),
            eval_metrics=data.get("eval_metrics"),
        )
        rec._done_event.set()
        return rec


def _tail_text(path: Path, max_lines: int, max_bytes: int = 262144) -> str:
    """Read the last N lines of a log file in O(tail_bytes) by seeking from EOF."""
    if not path.is_file() or max_lines <= 0:
        return ""
    chunk_size = 65536
    chunks: list[bytes] = []
    bytes_read = 0
    nl_count = 0

    with path.open("rb") as fp:
        fp.seek(0, os.SEEK_END)
        pos = fp.tell()
        while pos > 0 and bytes_read < max_bytes and nl_count <= max_lines:
            step = min(chunk_size, pos, max_bytes - bytes_read)
            pos -= step
            fp.seek(pos)
            buf = fp.read(step)
            chunks.append(buf)
            bytes_read += len(buf)
            nl_count += buf.count(b"\n")

    raw = b"".join(reversed(chunks))
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()
    return "\n".join(lines[-max_lines:])


def _discover_artifacts(workdir: Path) -> dict[str, Any]:
    artifacts: dict[str, Any] = {}
    for name in (
        "last_decomp_result.c",
        "ida_apply.py",
        "raw_ail_pickle.pickle",
        "inst_count.txt",
        "total_node_count",
    ):
        candidate = workdir / name
        if candidate.is_file():
            artifacts[name] = str(candidate)
    dumps = sorted(str(p) for p in workdir.glob("*.json.gz"))
    if dumps:
        artifacts["deobf_dumps"] = dumps
    logs_dir = workdir / "logs"
    if logs_dir.is_dir():
        log_files = sorted(str(p) for p in logs_dir.glob("*.log"))
        if log_files:
            artifacts["pushan_logs"] = log_files
    return artifacts


def _popen_session_kwargs() -> dict[str, Any]:
    if os.name == "nt":
        return {"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP}
    return {"start_new_session": True}


class JobManager:
    """Manages background PUSHAN deobfuscation and evaluation jobs across local, Docker, and WSL."""

    def __init__(self, config: AegisConfig | None = None) -> None:
        self.config = config or load_config()
        self._jobs: dict[str, JobRecord] = {}
        self._lock = threading.Lock()
        self._load_persisted_jobs()

    def _load_persisted_jobs(self) -> None:
        jobs_root = self.config.resolved_jobs_dir()
        loaded: list[JobRecord] = []
        for meta_file in jobs_root.glob("*/job_meta.json"):
            try:
                data = json.loads(meta_file.read_text(encoding="utf-8"))
                loaded.append(JobRecord.from_meta_dict(data))
            except (OSError, ValueError, KeyError, TypeError):
                continue
        loaded.sort(key=lambda r: r.started_at)
        for rec in loaded:
            self._jobs[rec.job_id] = rec

    @staticmethod
    def _save_meta(record: JobRecord) -> None:
        meta_path = record.workdir / "job_meta.json"
        tmp_path = record.workdir / "job_meta.json.tmp"
        try:
            tmp_path.write_text(json.dumps(record.to_meta_dict(), indent=2), encoding="utf-8")
            tmp_path.replace(meta_path)
        except OSError:
            pass

    def _check_concurrency_limit(self) -> None:
        with self._lock:
            active = [r.job_id for r in self._jobs.values() if r.status == "running"]
        if len(active) >= self.config.max_concurrent_jobs:
            raise RuntimeError(
                f"Max concurrent jobs ({self.config.max_concurrent_jobs}) reached; active: {', '.join(active)}"
            )

    def resolve_job_workdir(self, path_or_job_id: str) -> str:
        """Resolve a job_id to its workdir if matched; otherwise return input path unchanged."""
        with self._lock:
            rec = self._jobs.get(path_or_job_id)
        if rec is not None:
            return str(rec.workdir)
        candidate = self.config.resolved_jobs_dir() / path_or_job_id
        if candidate.is_dir():
            return str(candidate)
        return path_or_job_id

    def resolve_backend(self, requested: str | None = None) -> str:
        chosen = (requested or self.config.backend or "auto").strip().lower()
        if chosen in ("local", "docker", "wsl"):
            return chosen
        if chosen != "auto":
            raise ValueError(f"Unsupported backend {chosen!r}; expected auto, local, docker, or wsl.")

        env = detect_environment(self.config)
        effective = env["effective_backend"]
        if not effective:
            raise RuntimeError(
                "No PUSHAN runtime backend is ready. Build `pushan-artifact:latest` in Docker, "
                "install PUSHAN in WSL (/opt/pushan/bin/python), or set PUSHAN_BACKEND=local with PUSHAN_PYTHON."
            )
        return str(effective)

    def _docker_base_args(self, container_name: str | None = None) -> list[str]:
        cmd = ["docker", "run", "--rm"]
        if container_name:
            cmd.extend(["--name", container_name])
        if self.config.docker_memory:
            cmd.extend(["--memory", self.config.docker_memory])
        if self.config.docker_cpus:
            cmd.extend(["--cpus", self.config.docker_cpus])
        if self.config.docker_network:
            cmd.extend(["--network", self.config.docker_network])
        cmd.extend(["-e", "PYTHONUNBUFFERED=1"])
        return cmd

    def _build_script_command(
        self,
        backend: str,
        workdir: Path,
        script_path: Path,
        binary_path: Path | None,
        container_name: str | None,
    ) -> list[str]:
        if backend == "local":
            py_exe = self.config.pushan_python or sys.executable
            return [py_exe, "-u", str(script_path)]

        if backend == "wsl":
            py_exe = self.config.pushan_python or "/opt/pushan/bin/python"
            return [
                "wsl",
                "-d",
                self.config.wsl_distro,
                "--cd",
                win_to_wsl_path(str(workdir)),
                "--",
                "env",
                "PYTHONUNBUFFERED=1",
                py_exe,
                "-u",
                win_to_wsl_path(str(script_path)),
            ]

        if backend == "docker":
            cmd = self._docker_base_args(container_name or f"pushan-{workdir.name}")
            resolved_work = workdir.resolve()
            cmd.extend(["-v", f"{resolved_work}:/work", "-w", "/work"])
            if binary_path is not None and binary_path.parent.resolve() != resolved_work:
                cmd.extend(["-v", f"{binary_path.parent.resolve()}:/target:ro"])
            py_exe = self.config.pushan_python or "/opt/pushan/bin/python"
            if not py_exe.startswith("/"):
                py_exe = "/opt/pushan/bin/python"
            cmd.extend([self.config.docker_image, py_exe, "-u", script_path.name])
            return cmd

        raise ValueError(f"Unsupported backend: {backend}")

    def _watch_job(self, record: JobRecord, log_fp: IO[str]) -> None:
        proc = record._proc
        assert proc is not None
        try:
            exit_code = proc.wait(timeout=record.timeout_sec)
            with self._lock:
                record.exit_code = exit_code
                record.finished_at = time.time()
                if record._cancel_requested:
                    record.status = "cancelled"
                elif exit_code == 0:
                    record.status = "completed"
                else:
                    record.status = "failed"
        except subprocess.TimeoutExpired:
            with self._lock:
                if not record._cancel_requested:
                    record.status = "timeout"
                    record.error = f"Exceeded timeout of {record.timeout_sec}s"
            self._kill_backend_process(record)
            with self._lock:
                record.finished_at = time.time()
                record.exit_code = proc.poll()
        except Exception as exc:  # pragma: no cover - defensive guard
            with self._lock:
                record.status = "failed"
                record.error = str(exc)
                record.finished_at = time.time()
        finally:
            try:
                log_fp.flush()
                log_fp.close()
            except OSError:
                pass
            if record.kind == "evaluate":
                try:
                    raw_out = record.log_path.read_text(encoding="utf-8", errors="replace")
                    record.eval_metrics = parse_eval_output(raw_out)
                except OSError:
                    pass
            self._save_meta(record)
            record._done_event.set()

    @staticmethod
    def _kill_backend_process(record: JobRecord) -> None:
        if record.backend == "docker" and record.container_name:
            try:
                subprocess.run(
                    ["docker", "rm", "-f", record.container_name],
                    capture_output=True,
                    timeout=10,
                    check=False,
                )
            except (OSError, subprocess.TimeoutExpired):
                pass
        proc = record._proc
        if proc and proc.poll() is None:
            if os.name == "nt":
                try:
                    subprocess.run(
                        ["taskkill", "/T", "/F", "/PID", str(proc.pid)],
                        capture_output=True,
                        timeout=5,
                        check=False,
                    )
                except (OSError, subprocess.TimeoutExpired):
                    pass
                if proc.poll() is None:
                    try:
                        proc.kill()
                    except OSError:
                        pass
            else:
                try:
                    os.killpg(os.getpgid(proc.pid), signal.SIGTERM)
                    proc.wait(timeout=3)
                except (OSError, subprocess.TimeoutExpired):
                    try:
                        os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                    except OSError:
                        try:
                            proc.kill()
                        except OSError:
                            pass

    def start_deobfuscation(
        self,
        *,
        binary_path: str | None = None,
        start_addr: int | str | None = None,
        preset: str = "vmp",
        vsp_reg: str | None = None,
        backend: str | None = None,
        timeout_sec: int = 1800,
        wait_sec: float = 0.0,
        run_in_source_dir: bool = False,
        script_override: str | None = None,
        existing_script_path: str | None = None,
        script_kwargs: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Create a job directory, write/reuse script.py, launch PUSHAN, and optionally wait briefly."""
        self._check_concurrency_limit()
        chosen_backend = self.resolve_backend(backend)
        job_id = uuid.uuid4().hex[:12]

        resolved_bin: Path | None = None
        if binary_path:
            resolved_bin = Path(binary_path).resolve()
            if not resolved_bin.is_file():
                raise FileNotFoundError(f"Target binary not found: {binary_path}")

        if existing_script_path:
            src_script = Path(existing_script_path).resolve()
            if not src_script.is_file():
                raise FileNotFoundError(f"Existing script not found: {existing_script_path}")
            if run_in_source_dir:
                workdir = src_script.parent
                script_path = src_script
            else:
                workdir = self.config.resolved_jobs_dir() / job_id
                workdir.mkdir(parents=True, exist_ok=True)
                script_path = workdir / "script.py"
                shutil.copy2(src_script, script_path)
        else:
            workdir = self.config.resolved_jobs_dir() / job_id
            workdir.mkdir(parents=True, exist_ok=True)
            script_path = workdir / "script.py"
            if script_override:
                script_path.write_text(script_override, encoding="utf-8")
            else:
                if resolved_bin is None or start_addr is None:
                    raise ValueError("Provide binary_path and start_addr (or existing_script_path / script_override).")
                if chosen_backend == "docker":
                    script_bin = (
                        f"/work/{resolved_bin.name}"
                        if resolved_bin.parent.resolve() == workdir.resolve()
                        else f"/target/{resolved_bin.name}"
                    )
                elif chosen_backend == "wsl":
                    script_bin = win_to_wsl_path(str(resolved_bin))
                else:
                    script_bin = str(resolved_bin)

                kwargs = dict(script_kwargs or {})
                if chosen_backend == "docker" and kwargs.get("deobf_dump_path"):
                    kwargs["deobf_dump_path"] = Path(str(kwargs["deobf_dump_path"])).name
                elif chosen_backend == "wsl" and kwargs.get("deobf_dump_path"):
                    kwargs["deobf_dump_path"] = win_to_wsl_path(str(kwargs["deobf_dump_path"]))

                script_text = generate_pushan_script(
                    script_bin,
                    start_addr,
                    preset=preset,
                    vsp_reg=vsp_reg,
                    **kwargs,
                )
                script_path.write_text(script_text, encoding="utf-8")

        log_path = workdir / f"mcp_run_{job_id}.log" if run_in_source_dir else workdir / "mcp_run.log"
        container_name = f"pushan-{job_id}" if chosen_backend == "docker" else None
        cmd = self._build_script_command(chosen_backend, workdir, script_path, resolved_bin, container_name)

        child_env = {**os.environ, "PYTHONUNBUFFERED": "1"}
        log_fp = log_path.open("w", encoding="utf-8", errors="replace")
        try:
            proc = subprocess.Popen(
                cmd,
                cwd=str(workdir),
                stdout=log_fp,
                stderr=subprocess.STDOUT,
                text=True,
                shell=False,
                env=child_env,
                **_popen_session_kwargs(),
            )
        except Exception:
            log_fp.close()
            raise

        record = JobRecord(
            job_id=job_id,
            kind="deobfuscate",
            backend=chosen_backend,
            workdir=workdir,
            script_path=script_path,
            command=cmd,
            log_path=log_path,
            timeout_sec=max(1, int(timeout_sec)),
            started_at=time.time(),
            container_name=container_name,
            _proc=proc,
        )
        with self._lock:
            self._jobs[job_id] = record
        self._save_meta(record)

        watcher = threading.Thread(target=self._watch_job, args=(record, log_fp), daemon=True)
        watcher.start()

        bounded_wait = max(0.0, min(float(wait_sec), 60.0))
        if bounded_wait > 0 and record._done_event.wait(timeout=bounded_wait):
            return self.get_status(job_id)

        return {
            "job_id": job_id,
            "status": record.status,
            "backend": chosen_backend,
            "workdir": str(workdir),
            "script_path": str(script_path),
            "log_path": str(log_path),
            "command": cmd,
            "timeout_sec": record.timeout_sec,
        }

    def get_status(self, job_id: str, tail_lines: int = 80) -> dict[str, Any]:
        """Return live status, stage progress, log tail, and output artifacts for a job."""
        with self._lock:
            record = self._jobs.get(job_id)
            if record is None:
                raise KeyError(f"Unknown job_id: {job_id}")
            end_time = record.finished_at or time.time()
            snapshot: dict[str, Any] = {
                "job_id": record.job_id,
                "kind": record.kind,
                "backend": record.backend,
                "status": record.status,
                "exit_code": record.exit_code,
                "elapsed_sec": round(end_time - record.started_at, 2),
                "workdir": str(record.workdir),
                "script_path": str(record.script_path) if record.script_path else None,
                "log_path": str(record.log_path),
                "error": record.error,
            }
            if record.eval_metrics is not None:
                snapshot["eval_metrics"] = record.eval_metrics

        log_tail = _tail_text(Path(snapshot["log_path"]), tail_lines)
        artifacts = _discover_artifacts(Path(snapshot["workdir"]))
        snapshot["log_tail"] = log_tail
        snapshot["artifacts"] = artifacts

        if snapshot["kind"] == "deobfuscate":
            pushan_logs = artifacts.get("pushan_logs") or []
            if pushan_logs:
                progress_src = _tail_text(Path(pushan_logs[-1]), 400) + "\n" + log_tail
            else:
                progress_src = log_tail
            snapshot["progress"] = parse_pushan_progress(progress_src)

        return snapshot

    def list_jobs(self, status_filter: str | None = None, limit: int = 30) -> dict[str, Any]:
        """List tracked and persisted jobs sorted newest first."""
        cap = max(1, min(int(limit), 200))
        with self._lock:
            all_recs = sorted(self._jobs.values(), key=lambda r: r.started_at, reverse=True)
            active_count = sum(1 for r in all_recs if r.status == "running")
            filtered = [
                r for r in all_recs if status_filter is None or r.status == status_filter.strip().lower()
            ]
            items = [
                {
                    "job_id": r.job_id,
                    "kind": r.kind,
                    "backend": r.backend,
                    "status": r.status,
                    "exit_code": r.exit_code,
                    "elapsed_sec": round((r.finished_at or time.time()) - r.started_at, 2),
                    "workdir": str(r.workdir),
                    "error": r.error,
                }
                for r in filtered[:cap]
            ]
        return {
            "total_jobs": len(all_recs),
            "active_jobs": active_count,
            "max_concurrent_jobs": self.config.max_concurrent_jobs,
            "returned": len(items),
            "jobs": items,
        }

    def cleanup_jobs(
        self,
        *,
        older_than_hours: float | None = None,
        job_ids: list[str] | None = None,
        dry_run: bool = False,
    ) -> dict[str, Any]:
        """Delete finished job workdirs inside jobs_dir while preserving running jobs."""
        jobs_root = self.config.resolved_jobs_dir().resolve()
        now = time.time()
        id_set = set(job_ids) if job_ids is not None else None
        cutoff_sec = older_than_hours * 3600.0 if older_than_hours is not None else None

        removed: list[str] = []
        skipped_running: list[str] = []
        skipped_external: list[str] = []

        with self._lock:
            candidates = list(self._jobs.values())

        for rec in candidates:
            if id_set is not None and rec.job_id not in id_set:
                continue
            if cutoff_sec is not None and (now - rec.started_at) < cutoff_sec:
                continue
            if rec.status == "running":
                skipped_running.append(rec.job_id)
                continue
            if rec.workdir.resolve().parent != jobs_root:
                skipped_external.append(rec.job_id)
                continue
            removed.append(rec.job_id)
            if not dry_run:
                shutil.rmtree(rec.workdir, ignore_errors=True)
                with self._lock:
                    self._jobs.pop(rec.job_id, None)

        return {
            "dry_run": dry_run,
            "removed": removed,
            "removed_count": len(removed),
            "skipped_running": skipped_running,
            "skipped_external": skipped_external,
        }

    def cancel(self, job_id: str) -> dict[str, Any]:
        """Terminate a running job (and remove its Docker container if applicable)."""
        with self._lock:
            record = self._jobs.get(job_id)
            if record is None:
                raise KeyError(f"Unknown job_id: {job_id}")
            if record.status != "running":
                return {
                    "job_id": job_id,
                    "status": record.status,
                    "cancelled": False,
                    "message": f"Job already in terminal state {record.status!r}.",
                }
            record._cancel_requested = True

        self._kill_backend_process(record)
        with self._lock:
            if record.status == "running":
                record.status = "cancelled"
                record.finished_at = time.time()
                if record._proc:
                    record.exit_code = record._proc.poll()
            self._save_meta(record)
            record._done_event.set()

        return {"job_id": job_id, "status": record.status, "cancelled": True}

    def _build_eval_command(
        self,
        chosen_backend: str,
        orig_bin: Path,
        pickle_file: Path,
        names_file: Path | None,
        addr_str: str,
        timeout_sec: int,
        cores: int,
        debug: bool,
        container_name: str | None = None,
    ) -> list[str]:
        if chosen_backend == "local":
            eval_py = self.config.eval_python or self.config.pushan_python or sys.executable
            cmd = [
                eval_py,
                "-u",
                "-m",
                "pushan_eval",
                "--original_binary_path",
                str(orig_bin),
                "--deobfuscated_pickle_path",
                str(pickle_file),
                "--function_addr",
                addr_str,
                "--timeout",
                str(timeout_sec),
                "--cores",
                str(max(1, int(cores))),
            ]
            if names_file:
                cmd.extend(["--func-names-path", str(names_file)])
            if debug:
                cmd.append("--debug")
            return cmd

        if chosen_backend == "wsl":
            eval_py = self.config.eval_python or "/opt/eval/bin/python"
            cmd = [
                "wsl",
                "-d",
                self.config.wsl_distro,
                "--cd",
                win_to_wsl_path(str(pickle_file.parent)),
                "--",
                "env",
                "PYTHONUNBUFFERED=1",
                eval_py,
                "-u",
                "-m",
                "pushan_eval",
                "--original_binary_path",
                win_to_wsl_path(str(orig_bin)),
                "--deobfuscated_pickle_path",
                win_to_wsl_path(str(pickle_file)),
                "--function_addr",
                addr_str,
                "--timeout",
                str(timeout_sec),
                "--cores",
                str(max(1, int(cores))),
            ]
            if names_file:
                cmd.extend(["--func-names-path", win_to_wsl_path(str(names_file))])
            if debug:
                cmd.append("--debug")
            return cmd

        if chosen_backend == "docker":
            eval_py = self.config.eval_python if self.config.eval_python.startswith("/") else "/opt/eval/bin/python"
            cmd = self._docker_base_args(container_name)
            mount_map: dict[Path, str] = {pickle_file.parent.resolve(): "/work"}
            cmd.extend(["-v", f"{pickle_file.parent.resolve()}:/work", "-w", "/work"])

            orig_dir = orig_bin.parent.resolve()
            if orig_dir not in mount_map:
                mount_map[orig_dir] = "/orig"
                cmd.extend(["-v", f"{orig_dir}:/orig:ro"])
            orig_cpath = f"{mount_map[orig_dir]}/{orig_bin.name}"

            names_cpath = None
            if names_file:
                names_dir = names_file.parent.resolve()
                if names_dir not in mount_map:
                    mount_map[names_dir] = "/meta"
                    cmd.extend(["-v", f"{names_dir}:/meta:ro"])
                names_cpath = f"{mount_map[names_dir]}/{names_file.name}"

            cmd.extend(
                [
                    self.config.docker_image,
                    eval_py,
                    "-u",
                    "-m",
                    "pushan_eval",
                    "--original_binary_path",
                    orig_cpath,
                    "--deobfuscated_pickle_path",
                    f"/work/{pickle_file.name}",
                    "--function_addr",
                    addr_str,
                    "--timeout",
                    str(timeout_sec),
                    "--cores",
                    str(max(1, int(cores))),
                ]
            )
            if names_cpath:
                cmd.extend(["--func-names-path", names_cpath])
            if debug:
                cmd.append("--debug")
            return cmd

        raise ValueError(f"Unsupported backend: {chosen_backend}")

    def evaluate_cfg(
        self,
        *,
        original_binary_path: str,
        deobfuscated_pickle_path: str,
        function_addr: int | str,
        func_names_path: str | None = None,
        timeout_sec: int = 600,
        cores: int = 1,
        debug: bool = False,
        backend: str | None = None,
        async_mode: bool = False,
    ) -> dict[str, Any]:
        """Run pushan-eval synchronously or as a tracked background job."""
        orig_bin = Path(original_binary_path).resolve()
        pickle_file = Path(deobfuscated_pickle_path).resolve()
        if not orig_bin.is_file():
            raise FileNotFoundError(f"Original binary not found: {original_binary_path}")
        if not pickle_file.is_file():
            raise FileNotFoundError(f"Deobfuscated pickle not found: {deobfuscated_pickle_path}")

        names_file = Path(func_names_path).resolve() if func_names_path else None
        if names_file and not names_file.is_file():
            raise FileNotFoundError(f"func_names_path not found: {func_names_path}")

        chosen_backend = self.resolve_backend(backend)
        addr_str = hex(function_addr) if isinstance(function_addr, int) else str(function_addr).strip()
        cwd = str(pickle_file.parent)

        if async_mode:
            self._check_concurrency_limit()
            job_id = uuid.uuid4().hex[:12]
            workdir = self.config.resolved_jobs_dir() / job_id
            workdir.mkdir(parents=True, exist_ok=True)
            log_path = workdir / "mcp_run.log"
            container_name = f"pushan-eval-{job_id}" if chosen_backend == "docker" else None
            cmd = self._build_eval_command(
                chosen_backend, orig_bin, pickle_file, names_file, addr_str, timeout_sec, cores, debug, container_name
            )
            child_env = {**os.environ, "PYTHONUNBUFFERED": "1"}
            log_fp = log_path.open("w", encoding="utf-8", errors="replace")
            try:
                proc = subprocess.Popen(
                    cmd,
                    cwd=cwd,
                    stdout=log_fp,
                    stderr=subprocess.STDOUT,
                    text=True,
                    shell=False,
                    env=child_env,
                    **_popen_session_kwargs(),
                )
            except Exception:
                log_fp.close()
                raise

            record = JobRecord(
                job_id=job_id,
                kind="evaluate",
                backend=chosen_backend,
                workdir=workdir,
                script_path=None,
                command=cmd,
                log_path=log_path,
                timeout_sec=max(30, int(timeout_sec) + 30),
                started_at=time.time(),
                container_name=container_name,
                _proc=proc,
            )
            with self._lock:
                self._jobs[job_id] = record
            self._save_meta(record)
            watcher = threading.Thread(target=self._watch_job, args=(record, log_fp), daemon=True)
            watcher.start()
            return {
                "job_id": job_id,
                "kind": "evaluate",
                "status": record.status,
                "backend": chosen_backend,
                "workdir": str(workdir),
                "log_path": str(log_path),
                "command": cmd,
            }

        cmd = self._build_eval_command(
            chosen_backend, orig_bin, pickle_file, names_file, addr_str, timeout_sec, cores, debug
        )
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=max(30, int(timeout_sec) + 30),
            env={**os.environ, "PYTHONUNBUFFERED": "1"},
            check=False,
        )
        metrics = parse_eval_output(proc.stdout)
        return {
            "backend": chosen_backend,
            "exit_code": proc.returncode,
            "command": cmd,
            "metrics": metrics,
            "stdout_tail": "\n".join(proc.stdout.splitlines()[-60:]),
            "stderr_tail": "\n".join(proc.stderr.splitlines()[-40:]),
        }

    def _require_arm64_bin(self) -> str:
        exe = find_arm64_bin(self.config)
        if not exe:
            raise FileNotFoundError(
                "aegis-arm64 binary not found. Build it with `cd rust && cargo build --release` "
                "or set AEGIS_ARM64_BIN."
            )
        return exe

    def _run_arm64_json(self, args: list[str], timeout_sec: int = 120) -> dict[str, Any]:
        exe = self._require_arm64_bin()
        proc = subprocess.run(
            [exe, *args],
            capture_output=True,
            text=True,
            timeout=max(5, int(timeout_sec)),
            check=False,
        )
        if proc.returncode != 0:
            err_msg = (proc.stderr or proc.stdout or f"exit code {proc.returncode}").strip()
            raise RuntimeError(f"aegis-arm64 failed: {err_msg}")
        return json.loads(proc.stdout)

    def run_arm64_recon(
        self,
        *,
        binary_path: str,
        min_entropy: float = 5.0,
        max_candidates: int = 30,
        base_addr: str | None = None,
    ) -> dict[str, Any]:
        """Scan an ELF64 AArch64 or Mach-O ARM64 binary in parallel using the Rust engine."""
        resolved = Path(binary_path).resolve()
        if not resolved.is_file():
            raise FileNotFoundError(f"Target binary not found: {binary_path}")
        args = [
            "recon",
            str(resolved),
            "--min-entropy",
            str(min_entropy),
            "--max-candidates",
            str(max(1, int(max_candidates))),
        ]
        if base_addr:
            args.extend(["--base-addr", base_addr])
        return self._run_arm64_json(args, timeout_sec=120)

    def run_arm64_simplify_mba(self, expr: str) -> dict[str, Any]:
        """Simplify a 64-bit MBA expression via the Rust egg e-graph engine."""
        return self._run_arm64_json(["simplify-mba", expr], timeout_sec=30)

    def run_arm64_prove_predicate(self, expr: str, width: int = 64) -> dict[str, Any]:
        """Prove bitvector predicate truth/unsat via KnownBits + truth-table + batsat CDCL."""
        w = max(1, min(64, int(width)))
        return self._run_arm64_json(["prove-predicate", expr, "--width", str(w)], timeout_sec=30)

    def run_arm64_evaluate_cfg(
        self,
        *,
        recovered_gz: str,
        reference_gz: str,
    ) -> dict[str, Any]:
        """Compute exact/WL-kernel/GED structural metrics between two .json.gz CFG dumps."""
        rec = Path(recovered_gz).resolve()
        ref = Path(reference_gz).resolve()
        if not rec.is_file():
            raise FileNotFoundError(f"Recovered CFG dump not found: {recovered_gz}")
        if not ref.is_file():
            raise FileNotFoundError(f"Reference CFG dump not found: {reference_gz}")
        return self._run_arm64_json(["evaluate-cfg", str(rec), str(ref)], timeout_sec=60)

    def run_arm64_deobfuscate(
        self,
        *,
        binary_path: str,
        start_addr: str,
        stop_addrs: list[str] | None = None,
        init_regs: dict[str, str] | None = None,
        vpc_reg: str | None = None,
        vsp_reg: str | None = None,
        vpc_mem_loc: str | None = None,
        bytecode_regions: list[str] | None = None,
        min_entropy: float = 6.8,
        auto_vpc_finder: bool = True,
        unroll_same_vpc_loop: bool = False,
        structured_c: bool = True,
        max_steps: int = 4000,
        max_unroll: int = 64,
        max_blocks: int = 512,
        simplify_mba: bool = True,
        base_addr: str | None = None,
        mem_overlays: list[str] | None = None,
        snapshot_path: str | None = None,
        inline_depth: int = 2,
        max_inline_insns: int = 64,
        use_smt: bool = True,
        export_format: str | None = None,
        emit_ida_script: bool = False,
        save_artifacts: bool = True,
        timeout_sec: int = 120,
    ) -> dict[str, Any]:
        """Run trace-free ARM64 deobfuscation with the Rust engine and optionally persist artifacts."""
        resolved = Path(binary_path).resolve()
        if not resolved.is_file():
            raise FileNotFoundError(f"Target binary not found: {binary_path}")

        eff_export = export_format
        if emit_ida_script and not save_artifacts and not eff_export:
            eff_export = "idapython"

        args = [
            "deobfuscate",
            str(resolved),
            "--start-addr",
            str(start_addr),
            "--min-entropy",
            str(float(min_entropy)),
            "--max-steps",
            str(max(1, int(max_steps))),
            "--max-unroll",
            str(max(1, int(max_unroll))),
            "--max-blocks",
            str(max(1, int(max_blocks))),
            "--inline-depth",
            str(max(0, int(inline_depth))),
            "--max-inline-insns",
            str(max(1, int(max_inline_insns))),
        ]
        for sa in stop_addrs or []:
            args.extend(["--stop-addr", str(sa)])
        for reg_name, reg_val in (init_regs or {}).items():
            args.extend(["--init-reg", f"{reg_name}={reg_val}"])
        if vpc_reg:
            args.extend(["--vpc-reg", vpc_reg])
        if vsp_reg:
            args.extend(["--vsp-reg", vsp_reg])
        if vpc_mem_loc:
            args.extend(["--vpc-mem", vpc_mem_loc])
        for br in bytecode_regions or []:
            args.extend(["--bytecode-range", str(br)])
        if not auto_vpc_finder:
            args.append("--no-auto-vpc")
        if unroll_same_vpc_loop:
            args.append("--unroll-same-vpc")
        if not structured_c:
            args.append("--flat-ir")
        if not simplify_mba:
            args.append("--no-mba")
        if not use_smt:
            args.append("--no-smt")
        if base_addr:
            args.extend(["--base-addr", base_addr])
        if snapshot_path:
            snap_resolved = Path(snapshot_path).resolve()
            if not snap_resolved.is_file():
                raise FileNotFoundError(f"Snapshot manifest not found: {snapshot_path}")
            args.extend(["--snapshot", str(snap_resolved)])
        for ov in mem_overlays or []:
            args.extend(["--mem-overlay", str(ov)])
        if eff_export:
            args.extend(["--export-format", eff_export])

        job_id: str | None = None
        workdir: Path | None = None
        started = time.time()
        if save_artifacts:
            job_id = uuid.uuid4().hex[:12]
            workdir = self.config.resolved_jobs_dir() / job_id
            workdir.mkdir(parents=True, exist_ok=True)
            args.extend(["--output-dir", str(workdir)])
            if emit_ida_script:
                args.extend(["--ida-script", str(workdir / "ida_apply.py")])

        result = self._run_arm64_json(args, timeout_sec=timeout_sec)

        if save_artifacts and job_id is not None and workdir is not None:
            log_path = workdir / "mcp_run.log"
            log_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
            rec = JobRecord(
                job_id=job_id,
                kind="arm64_deobfuscate",
                backend="rust_arm64",
                workdir=workdir,
                script_path=None,
                command=[self._require_arm64_bin(), *args],
                log_path=log_path,
                timeout_sec=timeout_sec,
                started_at=started,
                finished_at=time.time(),
                exit_code=0,
                status="completed",
            )
            rec._done_event.set()
            with self._lock:
                self._jobs[job_id] = rec
            self._save_meta(rec)
            result["job_id"] = job_id
            result["workdir"] = str(workdir)

        return result
