"""Async subprocess job runner and CFG evaluation bridge for PUSHAN."""

from __future__ import annotations

import shutil
import subprocess
import sys
import threading
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import IO, Any

from .config import PushanConfig, detect_environment, load_config, win_to_wsl_path
from .dump_reader import parse_eval_output
from .script_gen import generate_pushan_script


@dataclass
class JobRecord:
    """State and metadata for a background PUSHAN execution job."""

    job_id: str
    kind: str
    backend: str
    workdir: Path
    script_path: Path
    command: list[str]
    log_path: Path
    timeout_sec: int
    started_at: float
    finished_at: float | None = None
    exit_code: int | None = None
    status: str = "running"
    container_name: str | None = None
    error: str | None = None
    _proc: subprocess.Popen | None = field(default=None, repr=False)
    _cancel_requested: bool = field(default=False, repr=False)


def _tail_text(path: Path, max_lines: int) -> str:
    if not path.is_file() or max_lines <= 0:
        return ""
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    return "\n".join(lines[-max_lines:])


def _discover_artifacts(workdir: Path) -> dict[str, Any]:
    artifacts: dict[str, Any] = {}
    for name in ("last_decomp_result.c", "raw_ail_pickle.pickle", "inst_count.txt", "total_node_count"):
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


class JobManager:
    """Manages background PUSHAN deobfuscation jobs across local, Docker, and WSL backends."""

    def __init__(self, config: PushanConfig | None = None) -> None:
        self.config = config or load_config()
        self._jobs: dict[str, JobRecord] = {}
        self._lock = threading.Lock()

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
            return [py_exe, str(script_path)]

        if backend == "wsl":
            py_exe = self.config.pushan_python or "/opt/pushan/bin/python"
            return [
                "wsl",
                "-d",
                self.config.wsl_distro,
                "--cd",
                win_to_wsl_path(str(workdir)),
                "--",
                py_exe,
                win_to_wsl_path(str(script_path)),
            ]

        if backend == "docker":
            cmd = [
                "docker",
                "run",
                "--rm",
                "--name",
                container_name or f"pushan-{workdir.name}",
                "-v",
                f"{workdir}:/work",
                "-w",
                "/work",
            ]
            if binary_path is not None:
                cmd.extend(["-v", f"{binary_path.parent}:/target:ro"])
            py_exe = self.config.pushan_python or "/opt/pushan/bin/python"
            if not py_exe.startswith("/"):
                py_exe = "/opt/pushan/bin/python"
            cmd.extend([self.config.docker_image, py_exe, script_path.name])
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
                log_fp.close()
            except OSError:
                pass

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
            try:
                proc.terminate()
                proc.wait(timeout=5)
            except (OSError, subprocess.TimeoutExpired):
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
        script_override: str | None = None,
        existing_script_path: str | None = None,
        script_kwargs: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Create an isolated job directory, write script.py, and launch PUSHAN asynchronously."""
        chosen_backend = self.resolve_backend(backend)
        job_id = uuid.uuid4().hex[:12]
        workdir = self.config.resolved_jobs_dir() / job_id
        workdir.mkdir(parents=True, exist_ok=True)
        script_path = workdir / "script.py"
        log_path = workdir / "mcp_run.log"

        resolved_bin: Path | None = None
        if binary_path:
            resolved_bin = Path(binary_path).resolve()
            if not resolved_bin.is_file():
                raise FileNotFoundError(f"Target binary not found: {binary_path}")

        if existing_script_path:
            src_script = Path(existing_script_path).resolve()
            if not src_script.is_file():
                raise FileNotFoundError(f"Existing script not found: {existing_script_path}")
            shutil.copy2(src_script, script_path)
        elif script_override:
            script_path.write_text(script_override, encoding="utf-8")
        else:
            if resolved_bin is None or start_addr is None:
                raise ValueError("Provide binary_path and start_addr (or existing_script_path / script_override).")
            if chosen_backend == "docker":
                script_bin = f"/target/{resolved_bin.name}"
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

        container_name = f"pushan-{job_id}" if chosen_backend == "docker" else None
        cmd = self._build_script_command(chosen_backend, workdir, script_path, resolved_bin, container_name)

        log_fp = log_path.open("w", encoding="utf-8", errors="replace")
        try:
            proc = subprocess.Popen(
                cmd,
                cwd=str(workdir),
                stdout=log_fp,
                stderr=subprocess.STDOUT,
                text=True,
                shell=False,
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

        watcher = threading.Thread(target=self._watch_job, args=(record, log_fp), daemon=True)
        watcher.start()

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
        """Return live status, elapsed time, log tail, and output artifacts for a job."""
        with self._lock:
            record = self._jobs.get(job_id)
            if record is None:
                raise KeyError(f"Unknown job_id: {job_id}")
            end_time = record.finished_at or time.time()
            snapshot = {
                "job_id": record.job_id,
                "kind": record.kind,
                "backend": record.backend,
                "status": record.status,
                "exit_code": record.exit_code,
                "elapsed_sec": round(end_time - record.started_at, 2),
                "workdir": str(record.workdir),
                "script_path": str(record.script_path),
                "log_path": str(record.log_path),
                "error": record.error,
            }
        snapshot["log_tail"] = _tail_text(Path(snapshot["log_path"]), tail_lines)
        snapshot["artifacts"] = _discover_artifacts(Path(snapshot["workdir"]))
        return snapshot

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

        return {"job_id": job_id, "status": record.status, "cancelled": True}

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
    ) -> dict[str, Any]:
        """Run pushan-eval synchronously and return parsed CFG similarity metrics."""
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

        if chosen_backend == "local":
            eval_py = self.config.eval_python or self.config.pushan_python or sys.executable
            cmd = [
                eval_py,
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
            cwd = str(pickle_file.parent)

        elif chosen_backend == "wsl":
            eval_py = self.config.eval_python or "/opt/eval/bin/python"
            cmd = [
                "wsl",
                "-d",
                self.config.wsl_distro,
                "--cd",
                win_to_wsl_path(str(pickle_file.parent)),
                "--",
                eval_py,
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
            cwd = str(pickle_file.parent)

        elif chosen_backend == "docker":
            eval_py = self.config.eval_python if self.config.eval_python.startswith("/") else "/opt/eval/bin/python"
            cmd = [
                "docker",
                "run",
                "--rm",
                "-v",
                f"{orig_bin.parent}:/orig:ro",
                "-v",
                f"{pickle_file.parent}:/work",
                "-w",
                "/work",
            ]
            if names_file:
                cmd.extend(["-v", f"{names_file.parent}:/meta:ro"])
            cmd.extend(
                [
                    self.config.docker_image,
                    eval_py,
                    "-m",
                    "pushan_eval",
                    "--original_binary_path",
                    f"/orig/{orig_bin.name}",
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
            if names_file:
                cmd.extend(["--func-names-path", f"/meta/{names_file.name}"])
            if debug:
                cmd.append("--debug")
            cwd = str(pickle_file.parent)
        else:
            raise ValueError(f"Unsupported backend: {chosen_backend}")

        proc = subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=max(30, int(timeout_sec) + 30),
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
