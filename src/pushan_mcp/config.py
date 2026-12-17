"""Environment detection and configuration for pushan-mcp."""

from __future__ import annotations

import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

VALID_BACKENDS = ("auto", "local", "docker", "wsl")
_WIN_DRIVE_RE = re.compile(r"^([A-Za-z]):[\\/](.*)$")


@dataclass
class PushanConfig:
    """Runtime settings loaded from environment variables."""

    backend: str = "auto"
    pushan_python: str = ""
    eval_python: str = ""
    docker_image: str = "pushan-artifact:latest"
    wsl_distro: str = "Ubuntu"
    repo_dir: str = ""
    jobs_dir: str = ""

    def resolved_jobs_dir(self) -> Path:
        base = Path(self.jobs_dir) if self.jobs_dir else Path(tempfile.gettempdir()) / "pushan_mcp_jobs"
        base.mkdir(parents=True, exist_ok=True)
        return base


def load_config() -> PushanConfig:
    """Build a PushanConfig from PUSHAN_* environment variables."""
    backend = os.environ.get("PUSHAN_BACKEND", "auto").strip().lower()
    if backend not in VALID_BACKENDS:
        backend = "auto"

    return PushanConfig(
        backend=backend,
        pushan_python=os.environ.get("PUSHAN_PYTHON", "").strip(),
        eval_python=os.environ.get("PUSHAN_EVAL_PYTHON", "").strip(),
        docker_image=os.environ.get("PUSHAN_DOCKER_IMAGE", "pushan-artifact:latest").strip(),
        wsl_distro=os.environ.get("PUSHAN_WSL_DISTRO", "Ubuntu").strip(),
        repo_dir=os.environ.get("PUSHAN_REPO_DIR", "").strip(),
        jobs_dir=os.environ.get("PUSHAN_JOBS_DIR", "").strip(),
    )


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
    ok, _ = _run_probe([python_exe, "-c", f"import importlib.util, sys; sys.exit(0 if importlib.util.find_spec({module_name!r}) else 1)"])
    return ok


def detect_environment(config: PushanConfig | None = None) -> dict:
    """Probe available local, WSL, and Docker PUSHAN execution backends."""
    cfg = config or load_config()
    local_py = cfg.pushan_python or sys.executable
    local_eval_py = cfg.eval_python or sys.executable

    local_pushan = _has_local_module("angr.analyses.vm_deobfuscation", local_py)
    local_eval = _has_local_module("pushan_eval", local_eval_py)

    docker_cli = shutil.which("docker")
    docker_daemon_ok = False
    docker_image_ready = False
    docker_detail = "docker CLI not found"
    if docker_cli:
        docker_daemon_ok, docker_detail = _run_probe([docker_cli, "info"])
        if docker_daemon_ok:
            docker_image_ready, img_out = _run_probe([docker_cli, "image", "inspect", cfg.docker_image])
            docker_detail = "image available" if docker_image_ready else f"image {cfg.docker_image!r} missing: {img_out}"

    wsl_cli = shutil.which("wsl")
    wsl_pushan_ok = False
    wsl_eval_ok = False
    wsl_detail = "wsl not available"
    if wsl_cli:
        wsl_py = cfg.pushan_python or "/opt/pushan/bin/python"
        wsl_eval = cfg.eval_python or "/opt/eval/bin/python"
        wsl_pushan_ok, wsl_out = _run_probe([wsl_cli, "-d", cfg.wsl_distro, "--", "test", "-x", wsl_py])
        wsl_eval_ok, _ = _run_probe([wsl_cli, "-d", cfg.wsl_distro, "--", "test", "-x", wsl_eval])
        wsl_detail = f"ready ({wsl_py})" if wsl_pushan_ok else f"{wsl_py} not found in WSL {cfg.wsl_distro}" + (f" ({wsl_out})" if wsl_out else "")

    effective_backend: str | None
    if cfg.backend != "auto":
        effective_backend = cfg.backend
    elif local_pushan:
        effective_backend = "local"
    elif docker_daemon_ok and docker_image_ready:
        effective_backend = "docker"
    elif wsl_pushan_ok:
        effective_backend = "wsl"
    else:
        effective_backend = None

    repo_exists = bool(cfg.repo_dir and Path(cfg.repo_dir).is_dir())
    recommendations: list[str] = []
    if effective_backend is None:
        recommendations.append(
            "Build the upstream Docker image (`docker build -t pushan-artifact:latest .` in sefcom/pushan) "
            "or install PUSHAN into a Python environment and set PUSHAN_PYTHON / PUSHAN_BACKEND."
        )
    if docker_cli and not docker_daemon_ok:
        recommendations.append("Docker CLI is installed, but the Docker daemon is not running.")

    return {
        "configured_backend": cfg.backend,
        "effective_backend": effective_backend,
        "jobs_dir": str(cfg.resolved_jobs_dir()),
        "repo_dir": cfg.repo_dir or None,
        "repo_dir_exists": repo_exists,
        "backends": {
            "local": {
                "python": local_py,
                "pushan_available": local_pushan,
                "eval_available": local_eval,
            },
            "docker": {
                "cli_found": bool(docker_cli),
                "daemon_running": docker_daemon_ok,
                "image": cfg.docker_image,
                "image_available": docker_image_ready,
                "detail": docker_detail,
            },
            "wsl": {
                "cli_found": bool(wsl_cli),
                "distro": cfg.wsl_distro,
                "pushan_available": wsl_pushan_ok,
                "eval_available": wsl_eval_ok,
                "detail": wsl_detail,
            },
        },
        "recommendations": recommendations,
    }
