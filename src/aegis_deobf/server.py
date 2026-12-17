"""MCPServer exposing aegis-deobf binary inspection, deobfuscation, and CFG evaluation tools."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer

from . import __version__
from .binary_info import inspect_binary
from .config import detect_environment, load_config
from .dump_reader import inspect_deobf_dump, read_decompiled_result
from .runner import JobManager
from .script_gen import generate_pushan_script, list_samples, read_sample

mcp = MCPServer("aegis-deobf", version=__version__)
_CONFIG = load_config()
_JOBS = JobManager(_CONFIG)


def _err(exc: Exception) -> dict[str, Any]:
    return {"error": f"{type(exc).__name__}: {exc}"}


@mcp.tool()
def aegis_health(refresh: bool = False) -> dict[str, Any]:
    """Check PUSHAN environment readiness (cached 30s unless refresh=True) and active job counts."""
    env = detect_environment(_CONFIG, refresh=refresh)
    jobs_summary = _JOBS.list_jobs(limit=1)
    env["active_jobs"] = jobs_summary["active_jobs"]
    env["total_jobs"] = jobs_summary["total_jobs"]
    return env


@mcp.tool()
def aegis_inspect_binary(binary_path: str, entropy_threshold: float = 5.0) -> dict[str, Any]:
    """Inspect a PE/ELF binary or memory dump: sections, entropy, exports, TLS callbacks, and preset hints."""
    try:
        return inspect_binary(binary_path, entropy_threshold=entropy_threshold)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_list_samples(query: str | None = None) -> dict[str, Any]:
    """List available PUSHAN samples from PUSHAN_REPO_DIR or the built-in upstream catalog."""
    try:
        return list_samples(repo_dir=_CONFIG.repo_dir or None, query=query)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_read_sample(sample_name: str, file_kind: str = "script", max_lines: int = 200) -> dict[str, Any]:
    """Read a sample script, reference decompilation, or file listing from PUSHAN_REPO_DIR or catalog."""
    try:
        return read_sample(sample_name, repo_dir=_CONFIG.repo_dir or None, file_kind=file_kind, max_lines=max_lines)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_generate_script(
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
    hooks: list[dict[str, Any]] | None = None,
    load_win32api_definitions: bool = False,
    main_func_prototype: str | None = None,
    init_regs: dict[str, str] | None = None,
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
            hooks=hooks,
            load_win32api_definitions=load_win32api_definitions,
            main_func_prototype=main_func_prototype,
            init_regs=init_regs,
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
def aegis_deobfuscate(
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
    hooks: list[dict[str, Any]] | None = None,
    load_win32api_definitions: bool = False,
    main_func_prototype: str | None = None,
    init_regs: dict[str, str] | None = None,
    extra_options: dict[str, Any] | None = None,
    existing_script_path: str | None = None,
    run_in_source_dir: bool = False,
    script_override: str | None = None,
    backend: str | None = None,
    timeout_sec: int = 1800,
    wait_sec: float = 0.0,
) -> dict[str, Any]:
    """Start a background PUSHAN job (optionally waiting up to 60s via wait_sec) and return job_id or status."""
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
            "hooks": hooks,
            "load_win32api_definitions": load_win32api_definitions,
            "main_func_prototype": main_func_prototype,
            "init_regs": init_regs,
            "extra_options": extra_options,
        }
        return _JOBS.start_deobfuscation(
            binary_path=binary_path,
            start_addr=start_addr,
            preset=preset,
            vsp_reg=vsp_reg,
            backend=backend,
            timeout_sec=timeout_sec,
            wait_sec=wait_sec,
            run_in_source_dir=run_in_source_dir,
            script_override=script_override,
            existing_script_path=existing_script_path,
            script_kwargs=script_kwargs,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_job_status(
    job_id: str | None = None,
    tail_lines: int = 80,
    status_filter: str | None = None,
    limit: int = 30,
) -> dict[str, Any]:
    """Get status, stage progress, log tail, and artifacts for job_id; or list all jobs if job_id is omitted."""
    try:
        if job_id is None:
            return _JOBS.list_jobs(status_filter=status_filter, limit=limit)
        return _JOBS.get_status(job_id, tail_lines=tail_lines)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_job_cancel(job_id: str) -> dict[str, Any]:
    """Cancel a running PUSHAN job and terminate its process tree or Docker container."""
    try:
        return _JOBS.cancel(job_id)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_cleanup_jobs(
    older_than_hours: float | None = None,
    job_ids: list[str] | None = None,
    dry_run: bool = False,
) -> dict[str, Any]:
    """Delete finished job workdirs inside AEGIS_JOBS_DIR (or PUSHAN_JOBS_DIR) while keeping running jobs untouched."""
    try:
        return _JOBS.cleanup_jobs(older_than_hours=older_than_hours, job_ids=job_ids, dry_run=dry_run)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_read_decompiled(
    path: str,
    start_line: int = 1,
    end_line: int | None = None,
    search_pattern: str | None = None,
    context_lines: int = 2,
) -> dict[str, Any]:
    """Read or regex-search decompiled C output by file path, workdir path, or job_id."""
    try:
        resolved = _JOBS.resolve_job_workdir(path)
        return read_decompiled_result(
            resolved,
            start_line=start_line,
            end_line=end_line,
            search_pattern=search_pattern,
            context_lines=context_lines,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_inspect_deobf_dump(
    path: str,
    include_blocks: bool = False,
    max_blocks: int = 20,
    block_key: str | None = None,
    export_format: str | None = None,
) -> dict[str, Any]:
    """Inspect, inspect a single block, or export (mermaid/dot) a PUSHAN dump by path, workdir, or job_id."""
    try:
        resolved = _JOBS.resolve_job_workdir(path)
        return inspect_deobf_dump(
            resolved,
            include_blocks=include_blocks,
            max_blocks=max_blocks,
            block_key=block_key,
            export_format=export_format,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_evaluate_cfg(
    original_binary_path: str,
    deobfuscated_pickle_path: str,
    function_addr: str,
    func_names_path: str | None = None,
    timeout_sec: int = 600,
    cores: int = 1,
    debug: bool = False,
    backend: str | None = None,
    async_mode: bool = False,
) -> dict[str, Any]:
    """Run pushan-eval synchronously or asynchronously (async_mode=True) for GED and CFG similarity."""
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
            async_mode=async_mode,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_arm64_recon(
    binary_path: str,
    min_entropy: float = 5.0,
    max_candidates: int = 30,
    base_addr: str | None = None,
) -> dict[str, Any]:
    """Scan an Android ELF64 .so or iOS Mach-O ARM64 binary in parallel via Rust aegis-arm64."""
    try:
        return _JOBS.run_arm64_recon(
            binary_path=binary_path,
            min_entropy=min_entropy,
            max_candidates=max_candidates,
            base_addr=base_addr,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_arm64_deobfuscate(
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
    """Run trace-free Rust ARM64 deobfuscation (auto-VPC, VSP folding, jump tables, overlays, BL inlining, NEON/crypto, MBA/SMT, structured C, IDAPython export)."""
    try:
        return _JOBS.run_arm64_deobfuscate(
            binary_path=binary_path,
            start_addr=start_addr,
            stop_addrs=stop_addrs,
            init_regs=init_regs,
            vpc_reg=vpc_reg,
            vsp_reg=vsp_reg,
            vpc_mem_loc=vpc_mem_loc,
            bytecode_regions=bytecode_regions,
            min_entropy=min_entropy,
            auto_vpc_finder=auto_vpc_finder,
            unroll_same_vpc_loop=unroll_same_vpc_loop,
            structured_c=structured_c,
            max_steps=max_steps,
            max_unroll=max_unroll,
            max_blocks=max_blocks,
            simplify_mba=simplify_mba,
            base_addr=base_addr,
            mem_overlays=mem_overlays,
            snapshot_path=snapshot_path,
            inline_depth=inline_depth,
            max_inline_insns=max_inline_insns,
            use_smt=use_smt,
            export_format=export_format,
            emit_ida_script=emit_ida_script,
            save_artifacts=save_artifacts,
            timeout_sec=timeout_sec,
        )
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_arm64_simplify_mba(expr: str) -> dict[str, Any]:
    """Simplify a 64-bit Mixed Boolean-Arithmetic expression using the Rust egg e-graph engine."""
    try:
        return _JOBS.run_arm64_simplify_mba(expr)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_arm64_prove_predicate(expr: str, width: int = 64) -> dict[str, Any]:
    """Prove whether a bitvector predicate is always true, always false, or satisfiable via KnownBits + truth-table + batsat CDCL."""
    try:
        return _JOBS.run_arm64_prove_predicate(expr, width=width)
    except Exception as exc:
        return _err(exc)


@mcp.tool()
def aegis_arm64_evaluate_cfg(recovered_gz: str, reference_gz: str) -> dict[str, Any]:
    """Evaluate exact node/edge match, Weisfeiler-Lehman kernel similarity, approximate GED, and reduction ratio between two .json.gz CFG dumps."""
    try:
        return _JOBS.run_arm64_evaluate_cfg(
            recovered_gz=recovered_gz,
            reference_gz=reference_gz,
        )
    except Exception as exc:
        return _err(exc)


def main() -> None:
    """Run the aegis-deobf MCP server over stdio."""
    mcp.run(transport="stdio")
