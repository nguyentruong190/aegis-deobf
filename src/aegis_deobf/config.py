"""Environment detection and configuration for aegis-deobf."""

from __future__ import annotations

import concurrent.futures
import copy
import importlib.util
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass
from pathlib import Path

VALID_BACKENDS = ("auto", "local", "docker", "wsl")
_WIN_DRIVE_RE = re.compile(r"^([A-Za-z]):[\\/](.*)$")
_ENV_CACHE_LOCK = threading.Lock()
_ENV_CACHE: dict[tuple, tuple[float, dict]] = {}


@dataclass
class AegisConfig:
    """Runtime settings loaded from AEGIS_* (with PUSHAN_* fallback) environment variables."""

    backend: str = "auto"
    pushan_python: str = ""
    eval_python: str = ""
    docker_image: str = "pushan-artifact:latest"
    wsl_distro: str = "Ubuntu"
    repo_dir: str = ""
    jobs_dir: str = ""
    max_concurrent_jobs: int = 2
    docker_memory: str = ""
    docker_cpus: str = ""
    docker_network: str = "none"
    arm64_bin: str = ""

    def resolved_jobs_dir(self) -> Path:
        base = Path(self.jobs_dir) if self.jobs_dir else Path(tempfile.gettempdir()) / "aegis_deobf_jobs"
        base.mkdir(parents=True, exist_ok=True)
        return base

    def cache_key(self) -> tuple:
        return (
            self.backend,
            self.pushan_python,
            self.eval_python,
            self.docker_image,
            self.wsl_distro,
            self.repo_dir,
            self.jobs_dir,
            self.arm64_bin,
        )


def _parse_positive_int(raw: str | None, default: int) -> int:
    if not raw:
        return default
    try:
        return max(1, int(raw.strip()))
    except ValueError:
        return default


def _env_first(*names: str, default: str = "") -> str:
    for name in names:
        if name in os.environ:
            return os.environ[name].strip()
    return default


def load_config() -> AegisConfig:
    """Build an AegisConfig from AEGIS_* (or legacy PUSHAN_*) environment variables."""
    backend = _env_first("AEGIS_BACKEND", "PUSHAN_BACKEND", default="auto").lower()
    if backend not in VALID_BACKENDS:
        backend = "auto"

    return AegisConfig(
        backend=backend,
        pushan_python=_env_first("AEGIS_PUSHAN_PYTHON", "PUSHAN_PYTHON"),
        eval_python=_env_first("AEGIS_EVAL_PYTHON", "PUSHAN_EVAL_PYTHON"),
        docker_image=_env_first("AEGIS_DOCKER_IMAGE", "PUSHAN_DOCKER_IMAGE", default="pushan-artifact:latest"),
        wsl_distro=_env_first("AEGIS_WSL_DISTRO", "PUSHAN_WSL_DISTRO", default="Ubuntu"),
        repo_dir=_env_first("AEGIS_REPO_DIR", "PUSHAN_REPO_DIR"),
        jobs_dir=_env_first("AEGIS_JOBS_DIR", "PUSHAN_JOBS_DIR"),
        max_concurrent_jobs=_parse_positive_int(
            _env_first("AEGIS_MAX_CONCURRENT_JOBS", "PUSHAN_MAX_CONCURRENT_JOBS", default="2"), 2
        ),
        docker_memory=_env_first("AEGIS_DOCKER_MEMORY", "PUSHAN_DOCKER_MEMORY"),
        docker_cpus=_env_first("AEGIS_DOCKER_CPUS", "PUSHAN_DOCKER_CPUS"),
        docker_network=_env_first("AEGIS_DOCKER_NETWORK", "PUSHAN_DOCKER_NETWORK", default="none"),
        arm64_bin=_env_first("AEGIS_ARM64_BIN", "PUSHAN_ARM64_BIN"),
    )


PushanConfig = AegisConfig


def find_arm64_bin(config: AegisConfig | None = None) -> str | None:
    """Locate the compiled aegis-arm64 Rust engine binary."""
    cfg = config or load_config()
    if cfg.arm64_bin:
        p = Path(cfg.arm64_bin)
        if p.is_file():
            return str(p.resolve())

    exe_names = ("aegis-arm64.exe", "pushan-arm64.exe") if os.name == "nt" else ("aegis-arm64", "pushan-arm64")
    repo_root = Path(__file__).resolve().parents[2]
    for profile in ("release", "debug"):
        for exe_name in exe_names:
            candidate = repo_root / "rust" / "target" / profile / exe_name
            if candidate.is_file():
                return str(candidate.resolve())

    return shutil.which("aegis-arm64") or shutil.which("pushan-arm64")


def clear_environment_cache() -> None:
    """Clear the cached backend readiness snapshot."""
    with _ENV_CACHE_LOCK:
        _ENV_CACHE.clear()


def win_to_wsl_path(path: str) -> str:
    """Convert a Windows path like D:\\dir\\file to /mnt/d/dir/file."""
    norm = path.strip()
    if norm.startswith("/"):
        return norm
    match = _WIN_DRIVE_RE.match(norm)
    if match:
        drive = match.group(1).lower()
        rest = match.group(2).replace("\\", "/").lstrip("/")
        return f"/mnt/{drive}/{rest}" if rest else f"/mnt/{drive}"
    return norm.replace("\\", "/")


def _run_probe(cmd: list[str], timeout: float = 4.0) -> tuple[bool, str]:
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        out = (proc.stdout or proc.stderr or "").strip()
        return proc.returncode == 0, out
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, str(exc)


def _has_local_module(module_name: str, python_exe: str = "") -> bool:
    if not python_exe or Path(python_exe).resolve() == Path(sys.executable).resolve():
        try:
            return importlib.util.find_spec(module_name) is not None
        except (ImportError, ValueError):
            return False
    if not Path(python_exe).is_file():
        return False
    ok, _ = _run_probe(
        [
            python_exe,
            "-c",
            f"import importlib.util, sys; sys.exit(0 if importlib.util.find_spec({module_name!r}) else 1)",
        ]
    )
    return ok


def _probe_local(cfg: AegisConfig) -> dict:
    local_py = cfg.pushan_python or sys.executable
    local_eval_py = cfg.eval_python or sys.executable
    return {
        "python": local_py,
        "pushan_available": _has_local_module("angr.analyses.vm_deobfuscation", local_py),
        "eval_available": _has_local_module("pushan_eval", local_eval_py),
    }


def _probe_docker(cfg: AegisConfig) -> dict:
    docker_cli = shutil.which("docker")
    daemon_ok = False
    image_ready = False
    detail = "docker CLI not found"
    if docker_cli:
        daemon_ok, detail = _run_probe([docker_cli, "info"])
        if daemon_ok:
            image_ready, img_out = _run_probe([docker_cli, "image", "inspect", cfg.docker_image])
            detail = "image available" if image_ready else f"image {cfg.docker_image!r} missing: {img_out}"
    return {
        "cli_found": bool(docker_cli),
        "daemon_running": daemon_ok,
        "image": cfg.docker_image,
        "image_available": image_ready,
        "detail": detail,
    }


def _probe_wsl(cfg: AegisConfig) -> dict:
    wsl_cli = shutil.which("wsl")
    pushan_ok = False
    eval_ok = False
    detail = "wsl not available"
    if wsl_cli:
        wsl_py = cfg.pushan_python or "/opt/pushan/bin/python"
        wsl_eval = cfg.eval_python or "/opt/eval/bin/python"
        q_py = shlex.quote(wsl_py)
        q_eval = shlex.quote(wsl_eval)
        script = (
            f"p_exec=0; p_mod=0; e_exec=0; "
            f"[ -x {q_py} ] && p_exec=1 && {q_py} -c \"import importlib.util,sys; "
            f"sys.exit(0 if importlib.util.find_spec('angr.analyses.vm_deobfuscation') else 1)\" "
            f"2>/dev/null && p_mod=1; "
            f"[ -x {q_eval} ] && e_exec=1; "
            f'printf "%s %s %s\\n" "$p_exec" "$p_mod" "$e_exec"'
        )
        ok, out = _run_probe([wsl_cli, "-d", cfg.wsl_distro, "--", "sh", "-c", script], timeout=6.0)
        parts = out.splitlines()[-1].split() if ok and out else []
        if len(parts) == 3:
            p_exec, p_mod, e_exec = parts
            pushan_ok = p_exec == "1" and p_mod == "1"
            eval_ok = e_exec == "1"
            if pushan_ok:
                detail = f"ready ({wsl_py})"
            elif p_exec == "1":
                detail = f"{wsl_py} exists in WSL {cfg.wsl_distro}, but angr.analyses.vm_deobfuscation is missing"
            else:
                detail = f"{wsl_py} not found in WSL {cfg.wsl_distro}"
        else:
            detail = f"probe failed in WSL {cfg.wsl_distro}" + (f" ({out})" if out else "")
    return {
        "cli_found": bool(wsl_cli),
        "distro": cfg.wsl_distro,
        "pushan_available": pushan_ok,
        "eval_available": eval_ok,
        "detail": detail,
    }


def detect_environment(
    config: AegisConfig | None = None,
    *,
    refresh: bool = False,
    ttl_sec: float = 30.0,
) -> dict:
    """Probe available local, WSL, and Docker PUSHAN execution backends concurrently with TTL cache."""
    cfg = config or load_config()
    key = cfg.cache_key()

    if not refresh and ttl_sec > 0:
        with _ENV_CACHE_LOCK:
            cached = _ENV_CACHE.get(key)
            if cached and (time.monotonic() - cached[0]) < ttl_sec:
                snap = copy.deepcopy(cached[1])
                snap["cached"] = True
                return snap

    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        fut_local = pool.submit(_probe_local, cfg)
        fut_docker = pool.submit(_probe_docker, cfg)
        fut_wsl = pool.submit(_probe_wsl, cfg)
        local_info = fut_local.result()
        docker_info = fut_docker.result()
        wsl_info = fut_wsl.result()

    effective_backend: str | None
    if cfg.backend != "auto":
        effective_backend = cfg.backend
    elif local_info["pushan_available"]:
        effective_backend = "local"
    elif docker_info["daemon_running"] and docker_info["image_available"]:
        effective_backend = "docker"
    elif wsl_info["pushan_available"]:
        effective_backend = "wsl"
    else:
        effective_backend = None

    repo_exists = bool(cfg.repo_dir and Path(cfg.repo_dir).is_dir())
    arm64_path = find_arm64_bin(cfg)
    recommendations: list[str] = []
    if effective_backend is None:
        recommendations.append(
            "Build the upstream Docker image (`docker build -t pushan-artifact:latest .` in sefcom/pushan) "
            "or install PUSHAN into a Python environment and set PUSHAN_PYTHON / PUSHAN_BACKEND."
        )
    if docker_info["cli_found"] and not docker_info["daemon_running"]:
        recommendations.append("Docker CLI is installed, but the Docker daemon is not running.")

    result = {
        "configured_backend": cfg.backend,
        "effective_backend": effective_backend,
        "cached": False,
        "jobs_dir": str(cfg.resolved_jobs_dir()),
        "max_concurrent_jobs": cfg.max_concurrent_jobs,
        "docker_limits": {
            "memory": cfg.docker_memory or None,
            "cpus": cfg.docker_cpus or None,
            "network": cfg.docker_network or None,
        },
        "repo_dir": cfg.repo_dir or None,
        "repo_dir_exists": repo_exists,
        "backends": {
            "local": local_info,
            "docker": docker_info,
            "wsl": wsl_info,
            "arm64_rust_engine": {
                "available": bool(arm64_path),
                "binary": arm64_path,
            },
        },
        "recommendations": recommendations,
    }

    with _ENV_CACHE_LOCK:
        _ENV_CACHE[key] = (time.monotonic(), copy.deepcopy(result))

    return result
