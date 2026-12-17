"""MCPServer exposing PUSHAN binary inspection, deobfuscation, and evaluation tools."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer

from . import __version__
from .binary_info import inspect_binary
from .config import detect_environment, load_config
from .dump_reader import inspect_deobf_dump, read_decompiled_result
from .runner import JobManager
from .script_gen import generate_pushan_script, list_samples

mcp = MCPServer("pushan-mcp", version=__version__)
_CONFIG = load_config()
_JOBS = JobManager(_CONFIG)


def _err(exc: Exception) -> dict[str, Any]:
    return {"error": f"{type(exc).__name__}: {exc}"}


@mcp.tool()
def pushan_health() -> dict[str, Any]:
    """Check PUSHAN environment readiness across local Python, Docker, and WSL backends."""
    return detect_environment(_CONFIG)


@mcp.tool()
def pushan_inspect_binary(binary_path: str, entropy_threshold: float = 5.0) -> dict[str, Any]:
    """Inspect a PE/ELF binary or memory dump, reporting sections, entropy, and PUSHAN preset hints."""
    try:
        return inspect_binary(binary_path, entropy_threshold=entropy_threshold)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_list_samples(query: str | None = None) -> dict[str, Any]:
    """List available PUSHAN samples from PUSHAN_REPO_DIR or the built-in upstream catalog."""
    try:
        return list_samples(repo_dir=_CONFIG.repo_dir or None, query=query)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_generate_script(
    binary_path: str,
    start_addr: str,
    preset: str = "vmp",
    vsp_reg: str | None = None,
    vm_start_addr: str | None = None,
    deobfuscation_start_addr: str | None = None,
    deobfuscation_end_addr: list[str] | None = None,
    stop_addrs: list[str] | None = None,
    remove_insts: list[str] | None = None,
    nodes_to_prune: list[str] | None = None,
    avoid_runs: list[str] | None = None,
    byte_code_regions: list[list[str]] | None = None,
    prev_unroll_vm_addrs: list[list[Any]] | None = None,
    vpc_loc: str | None = None,
    vpc_mem_loc: str | None = None,
    base_addr: str | None = None,
    calling_convention: str | None = None,
    selfmodifying_code: bool = True,
    use_cfg_fast: bool = False,
    enable_verification: bool = True,
    stdin_hex: str | None = None,
    deobf_dump_path: str | None = None,
    extra_options: dict[str, Any] | None = None,
    output_script_path: str | None = None,
) -> dict[str, Any]:
    """Generate a ready-to-run PUSHAN script.py for a binary and optional VM configuration."""
    try:
        script_text = generate_pushan_script(
            binary_path,
            start_addr,
            preset=preset,
            vsp_reg=vsp_reg,
            vm_start_addr=vm_start_addr,
            deobfuscation_start_addr=deobfuscation_start_addr,
            deobfuscation_end_addr=deobfuscation_end_addr,
            stop_addrs=stop_addrs,
            remove_insts=remove_insts,
            nodes_to_prune=nodes_to_prune,
            avoid_runs=avoid_runs,
            byte_code_regions=byte_code_regions,
            prev_unroll_vm_addrs=prev_unroll_vm_addrs,
            vpc_loc=vpc_loc,
            vpc_mem_loc=vpc_mem_loc,
            base_addr=base_addr,
            calling_convention=calling_convention,
            selfmodifying_code=selfmodifying_code,
            use_cfg_fast=use_cfg_fast,
            enable_verification=enable_verification,
            stdin_hex=stdin_hex,
            deobf_dump_path=deobf_dump_path,
            extra_options=extra_options,
        )
        saved_to = None
        if output_script_path:
            out_path = Path(output_script_path)
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(script_text, encoding="utf-8")
            saved_to = str(out_path.resolve())
        return {
            "preset": preset,
            "saved_to": saved_to,
            "line_count": len(script_text.splitlines()),
            "script": script_text,
        }
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_deobfuscate(
    binary_path: str | None = None,
    start_addr: str | None = None,
    preset: str = "vmp",
    vsp_reg: str | None = None,
    vm_start_addr: str | None = None,
    deobfuscation_start_addr: str | None = None,
    deobfuscation_end_addr: list[str] | None = None,
    stop_addrs: list[str] | None = None,
    remove_insts: list[str] | None = None,
    nodes_to_prune: list[str] | None = None,
    avoid_runs: list[str] | None = None,
    byte_code_regions: list[list[str]] | None = None,
    prev_unroll_vm_addrs: list[list[Any]] | None = None,
    vpc_loc: str | None = None,
    vpc_mem_loc: str | None = None,
    base_addr: str | None = None,
    calling_convention: str | None = None,
    selfmodifying_code: bool = True,
    use_cfg_fast: bool = False,
    enable_verification: bool = True,
    stdin_hex: str | None = None,
    deobf_dump_path: str | None = None,
    extra_options: dict[str, Any] | None = None,
    existing_script_path: str | None = None,
    script_override: str | None = None,
    backend: str | None = None,
    timeout_sec: int = 1800,
) -> dict[str, Any]:
    """Start a background PUSHAN deobfuscation job and immediately return its job_id."""
    try:
        script_kwargs = {
            "vm_start_addr": vm_start_addr,
            "deobfuscation_start_addr": deobfuscation_start_addr,
            "deobfuscation_end_addr": deobfuscation_end_addr,
            "stop_addrs": stop_addrs,
            "remove_insts": remove_insts,
            "nodes_to_prune": nodes_to_prune,
            "avoid_runs": avoid_runs,
            "byte_code_regions": byte_code_regions,
            "prev_unroll_vm_addrs": prev_unroll_vm_addrs,
            "vpc_loc": vpc_loc,
            "vpc_mem_loc": vpc_mem_loc,
            "base_addr": base_addr,
            "calling_convention": calling_convention,
            "selfmodifying_code": selfmodifying_code,
            "use_cfg_fast": use_cfg_fast,
            "enable_verification": enable_verification,
            "stdin_hex": stdin_hex,
            "deobf_dump_path": deobf_dump_path,
            "extra_options": extra_options,
        }
        return _JOBS.start_deobfuscation(
            binary_path=binary_path,
            start_addr=start_addr,
            preset=preset,
            vsp_reg=vsp_reg,
            backend=backend,
            timeout_sec=timeout_sec,
            script_override=script_override,
            existing_script_path=existing_script_path,
            script_kwargs=script_kwargs,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_job_status(job_id: str, tail_lines: int = 80) -> dict[str, Any]:
    """Get status, elapsed time, log tail, and produced artifacts for a PUSHAN job."""
    try:
        return _JOBS.get_status(job_id, tail_lines=tail_lines)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_job_cancel(job_id: str) -> dict[str, Any]:
    """Cancel a running PUSHAN job and stop its process or Docker container."""
    try:
        return _JOBS.cancel(job_id)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_read_decompiled(path: str, start_line: int = 1, end_line: int | None = None) -> dict[str, Any]:
    """Read decompiled C output (last_decomp_result.c) or job directory output with line slicing."""
    try:
        return read_decompiled_result(path, start_line=start_line, end_line=end_line)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_inspect_deobf_dump(path: str, include_blocks: bool = False, max_blocks: int = 20) -> dict[str, Any]:
    """Inspect a gzipped JSON or JSON CFG dump emitted by PUSHAN deobf_writer."""
    try:
        return inspect_deobf_dump(path, include_blocks=include_blocks, max_blocks=max_blocks)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def pushan_evaluate_cfg(
    original_binary_path: str,
    deobfuscated_pickle_path: str,
    function_addr: str,
    func_names_path: str | None = None,
    timeout_sec: int = 600,
    cores: int = 1,
    debug: bool = False,
    backend: str | None = None,
) -> dict[str, Any]:
    """Run pushan-eval to measure Graph Edit Distance and CFG similarity against an original binary."""
    try:
        return _JOBS.evaluate_cfg(
            original_binary_path=original_binary_path,
            deobfuscated_pickle_path=deobfuscated_pickle_path,
            function_addr=function_addr,
            func_names_path=func_names_path,
            timeout_sec=timeout_sec,
            cores=cores,
            debug=debug,
            backend=backend,
        )
    except Exception as exc:
        return _err(exc)


def main() -> None:
    """Run the pushan-mcp server over stdio."""
    mcp.run(transport="stdio")
