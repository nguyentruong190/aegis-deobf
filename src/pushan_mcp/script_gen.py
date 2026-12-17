"""Preset-driven PUSHAN deobfuscation script generator and sample catalog."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

CALLING_CONVENTIONS: dict[str, str] = {
    "ms_amd64": "SimCCMicrosoftAMD64",
    "sysv_amd64": "SimCCSystemVAMD64",
    "ms_cdecl": "SimCCMicrosoftCdecl",
    "cdecl": "SimCCCdecl",
    "ms_fastcall": "SimCCMicrosoftFastcall",
    "stdcall": "SimCCStdcall",
    "aarch64_aapcs": "SimCCAArch64",
    "arm_aapcs": "SimCCARM",
}

PRESETS: dict[str, dict[str, Any]] = {
    "vmp": {
        "use_vip_finder": True,
        "start_deobfuscation_immediately": True,
        "allow_global_dead_ass_elim": True,
        "keep_sp_changes_dae": True,
        "max_symbolizer_iterations": 3,
        "constant_prop_level": 0,
    },
    "vmp_ultra": {
        "use_vip_finder": True,
        "start_deobfuscation_immediately": True,
        "allow_global_dead_ass_elim": True,
        "keep_sp_changes_dae": True,
        "max_symbolizer_iterations": 3,
        "constant_prop_level": 0,
        "remove_vmp_semantically_same_branch": True,
        "unroll_same_vpc_loop": True,
        "hook_other_functions": True,
        "min_entropy_threshold": 5.0,
    },
    "themida": {
        "themida_split_branches": True,
        "allow_global_dead_ass_elim": True,
        "keep_sp_changes_dae": True,
        "max_symbolizer_iterations": 5,
        "constant_prop_level": 0,
        "start_deobfuscation_immediately": False,
    },
    "themida_tiger": {
        "themida_split_branches": True,
        "allow_global_dead_ass_elim": True,
        "keep_sp_changes_dae": True,
        "max_symbolizer_iterations": 5,
        "constant_prop_level": 0,
        "start_deobfuscation_immediately": False,
        "unroll_same_vpc_loop": True,
        "use_mem_vpc_finder": True,
    },
    "ctf": {
        "use_ctf_vpc_finder": True,
        "max_symbolizer_iterations": 5,
        "keep_sp_changes_dae": True,
    },
    "tigress": {
        "use_ctf_vpc_finder": False,
        "allow_global_dead_ass_elim": True,
        "max_symbolizer_iterations": 3,
    },
    "android_arm64": {
        "allow_global_dead_ass_elim": True,
        "keep_sp_changes_dae": True,
        "max_symbolizer_iterations": 3,
        "constant_prop_level": 0,
        "use_mem_vpc_finder": True,
    },
    "custom": {},
}

# Verified VMDeobfuscation.__init__ parameter names from sefcom/pushan.
ALLOWED_VM_DEOBF_PARAMS: frozenset[str] = frozenset(
    {
        "vsp_reg",
        "prev_unroll_vm_addrs",
        "start_addr",
        "start_state",
        "cfg_fast_graph",
        "avoid_runs",
        "vm_start_addr",
        "verification_state",
        "remove_insts",
        "constant_prop_func_replacements",
        "semantic_verf_hooks",
        "decomp_start_end_node_str",
        "decomp_function_addresses",
        "decomp_function_prototypes",
        "decomp_main_func_prototype",
        "keep_sp_changes_dae",
        "start_deobfuscation_immediately",
        "deobfuscation_start_addr",
        "deobfuscation_end_addr",
        "vpc_loc",
        "vpc_mem_loc",
        "allow_global_dead_ass_elim",
        "max_symbolizer_iterations",
        "allow_global_mem_simplifications",
        "constant_prop_level",
        "use_vip_finder",
        "skip_call_ret",
        "symbolizer_start_state",
        "nodes_to_prune",
        "themida_split_branches",
        "remove_dead_simprocedures",
        "only_verification_test",
        "ail_propagator_init_values",
        "unroll_same_vpc_loop",
        "byte_code_regions",
        "min_entropy_threshold",
        "use_mem_vpc_finder",
        "hook_other_functions",
        "remove_vmp_semantically_same_branch",
        "use_ctf_vpc_finder",
        "enable_pre_decompilation_vex_simplifications",
    }
)

BUILTIN_SAMPLE_CATALOG: list[dict[str, str]] = [
    {"name": "just_if_vmp", "obfuscator": "VMProtect", "preset": "vmp", "notes": "Minimal conditional VMProtect PE example"},
    {"name": "blaster_vmp", "obfuscator": "VMProtect", "preset": "vmp", "notes": "Blaster malware protected by VMProtect"},
    {"name": "blaster_ultra_vmp", "obfuscator": "VMProtect Ultra", "preset": "vmp_ultra", "notes": "VMProtect Ultra configuration"},
    {"name": "blaster_themida", "obfuscator": "Themida", "preset": "themida", "notes": "Blaster protected by Themida"},
    {"name": "blaster_tiger_themida", "obfuscator": "Themida (Tiger)", "preset": "themida_tiger", "notes": "Themida Tiger VM configuration"},
    {"name": "blaster_dolphin_themida", "obfuscator": "Themida (Dolphin)", "preset": "themida", "notes": "Themida Dolphin VM configuration"},
    {"name": "diskgen", "obfuscator": "VMProtect (memory dump)", "preset": "vmp_ultra", "notes": "Real-world VMProtect dump case study"},
    {"name": "vmwhere1-uiuctf", "obfuscator": "Custom CTF VM", "preset": "ctf", "notes": "UIUCTF custom stack-VM challenge"},
    {"name": "simple_vm_RCTF2018", "obfuscator": "Custom CTF VM", "preset": "ctf", "notes": "RCTF 2018 custom VM challenge"},
    {"name": "uoftctf_2025-highlyoptimized", "obfuscator": "Custom CTF VM", "preset": "ctf", "notes": "UofTCTF 2025 virtualized challenge"},
    {"name": "tigress-large-scale", "obfuscator": "Tigress", "preset": "tigress", "notes": "1000 Tigress-virtualized benchmark binaries"},
]

_REG_NAME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9_]{0,15}$")
_PROTO_RE = re.compile(r"^\s*([a-zA-Z_][a-zA-Z0-9_]*)\s*\(([^)]*)\)\s*$")
_SIM_TYPE_EXPRS: dict[str, str] = {
    "void": "SimTypeBottom(label='void')",
    "int": "SimTypeInt()",
    "uint": "SimTypeInt(signed=False)",
    "long": "SimTypeLong()",
    "ulong": "SimTypeLong(signed=False)",
    "char": "SimTypeChar()",
    "double": "SimTypeDouble()",
    "ptr": "SimTypePointer(SimTypeTop())",
}


def parse_addr(value: int | str) -> int:
    """Strictly parse a hex ('0x...') or decimal integer address."""
    if isinstance(value, bool):
        raise ValueError(f"Boolean is not a valid address: {value!r}")
    if isinstance(value, int):
        if value < 0:
            raise ValueError(f"Address must be non-negative: {value!r}")
        return value
    if isinstance(value, str):
        text = value.strip()
        if not text:
            raise ValueError("Address string must not be empty")
        base = 16 if text.lower().startswith("0x") else 10
        parsed = int(text, base)
        if parsed < 0:
            raise ValueError(f"Address must be non-negative: {value!r}")
        return parsed
    raise ValueError(f"Unsupported address type {type(value).__name__}: {value!r}")


def _parse_addr_list(items: list[int | str] | None) -> list[int]:
    return [parse_addr(x) for x in (items or [])]


def _parse_prototype_expr(spec: str) -> str:
    """Parse a concise prototype like 'int(int, ptr)' into an angr SimTypeFunction expression."""
    match = _PROTO_RE.match(spec)
    if not match:
        raise ValueError(
            f"Invalid main_func_prototype {spec!r}; expected 'ret(arg1, arg2, ...)' using types: {', '.join(_SIM_TYPE_EXPRS)}"
        )
    ret_key = match.group(1).strip().lower()
    if ret_key not in _SIM_TYPE_EXPRS:
        raise ValueError(f"Unsupported return type {ret_key!r}; expected one of: {', '.join(_SIM_TYPE_EXPRS)}")
    raw_args = match.group(2).strip()
    arg_exprs: list[str] = []
    if raw_args and raw_args.lower() != "void":
        for tok in raw_args.split(","):
            arg_key = tok.strip().lower()
            if arg_key not in _SIM_TYPE_EXPRS or arg_key == "void":
                raise ValueError(f"Unsupported argument type {arg_key!r} in prototype {spec!r}")
            arg_exprs.append(_SIM_TYPE_EXPRS[arg_key])
    return f"SimTypeFunction([{', '.join(arg_exprs)}], {_SIM_TYPE_EXPRS[ret_key]})"


def _build_hook_lines(hooks: list[dict[str, Any]]) -> list[str]:
    lines: list[str] = []
    for idx, entry in enumerate(hooks):
        if not isinstance(entry, dict) or "addr" not in entry:
            raise ValueError(f"Hook #{idx} must be a dict with 'addr', got {entry!r}")
        addr_int = parse_addr(entry["addr"])
        if "library" in entry and "symbol" in entry:
            lib = json.dumps(str(entry["library"]))
            sym = json.dumps(str(entry["symbol"]))
            method = "get_stub" if entry.get("use_stub", True) else "get"
            lines.append(f"proj.hook({hex(addr_int)}, angr.SIM_LIBRARIES.get({lib}).{method}({sym}, proj.arch), replace=True)")
        elif entry.get("stub") == "ReturnUnconstrained":
            disp = json.dumps(str(entry.get("name", f"stub_{hex(addr_int)}")))
            lines.append(
                f"proj.hook({hex(addr_int)}, angr.SIM_PROCEDURES['stubs']['ReturnUnconstrained'](display_name={disp}), replace=True)"
            )
        else:
            raise ValueError(
                f"Hook #{idx} must specify ('library' + 'symbol') or ('stub': 'ReturnUnconstrained'), got {entry!r}"
            )
    return lines


def list_samples(repo_dir: str | None = None, query: str | None = None) -> dict:
    """List local repository samples if PUSHAN_REPO_DIR is configured, else return built-in catalog."""
    q = (query or "").strip().lower()
    catalog_by_name = {entry["name"]: entry for entry in BUILTIN_SAMPLE_CATALOG}

    if repo_dir and (Path(repo_dir) / "samples").is_dir():
        samples_root = Path(repo_dir) / "samples"
        items: list[dict[str, Any]] = []
        for child in sorted(samples_root.iterdir(), key=lambda p: p.name.lower()):
            if not child.is_dir():
                continue
            if q and q not in child.name.lower():
                continue
            meta = catalog_by_name.get(child.name, {})
            scripts = sorted(p.name for p in child.glob("script*.py"))
            has_decomp = (child / "last_decomp_result.c").is_file()
            items.append(
                {
                    "name": child.name,
                    "path": str(child),
                    "scripts": scripts,
                    "has_reference_decomp": has_decomp,
                    "obfuscator": meta.get("obfuscator"),
                    "preset": meta.get("preset"),
                    "notes": meta.get("notes"),
                }
            )
        return {"source": "local_repo", "repo_dir": repo_dir, "count": len(items), "samples": items}

    filtered = [
        entry
        for entry in BUILTIN_SAMPLE_CATALOG
        if not q or q in entry["name"].lower() or q in entry["obfuscator"].lower() or q in entry["notes"].lower()
    ]
    return {"source": "builtin_catalog", "repo_dir": None, "count": len(filtered), "samples": filtered}


def read_sample(
    sample_name: str,
    repo_dir: str | None = None,
    file_kind: str = "script",
    max_lines: int = 200,
) -> dict[str, Any]:
    """Read a sample script/decomp/file list from PUSHAN_REPO_DIR or return built-in reference info."""
    name = sample_name.strip()
    if not name or ".." in name or "/" in name or "\\" in name:
        raise ValueError(f"Invalid sample_name: {sample_name!r}")
    if file_kind not in ("script", "decomp", "list"):
        raise ValueError(f"Invalid file_kind {file_kind!r}; expected 'script', 'decomp', or 'list'.")

    cap = max(1, min(int(max_lines), 1000))
    if repo_dir and (Path(repo_dir) / "samples" / name).is_dir():
        sample_dir = Path(repo_dir) / "samples" / name
        files = [
            {"name": p.name, "size_bytes": p.stat().st_size}
            for p in sorted(sample_dir.iterdir(), key=lambda x: x.name.lower())
            if p.is_file()
        ]
        if file_kind == "list":
            return {"source": "local_repo", "sample": name, "path": str(sample_dir), "files": files}

        if file_kind == "script":
            candidates = [sample_dir / "script.py", *sorted(sample_dir.glob("script*.py"))]
        else:
            candidates = [sample_dir / "last_decomp_result.c", sample_dir / "paper_decomp_result.c"]

        target = next((c for c in candidates if c.is_file()), None)
        if target is None:
            raise FileNotFoundError(f"No matching {file_kind} file in {sample_dir}")
        all_lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
        return {
            "source": "local_repo",
            "sample": name,
            "file": str(target),
            "total_lines": len(all_lines),
            "truncated": len(all_lines) > cap,
            "content": "\n".join(all_lines[:cap]),
        }

    meta = next((entry for entry in BUILTIN_SAMPLE_CATALOG if entry["name"] == name), None)
    if meta is None:
        raise FileNotFoundError(f"Sample {name!r} not found in local repo or built-in catalog.")
    return {
        "source": "builtin_catalog",
        **meta,
        "github_url": f"https://github.com/sefcom/pushan/tree/main/samples/{name}",
        "note": "Set PUSHAN_REPO_DIR to a local clone of sefcom/pushan to inspect local sample files directly.",
    }


def generate_pushan_script(
    binary_path: str,
    start_addr: int | str,
    *,
    preset: str = "vmp",
    vsp_reg: str | None = None,
    vm_start_addr: int | str | None = None,
    deobfuscation_start_addr: int | str | None = None,
    deobfuscation_end_addr: list[int | str] | None = None,
    stop_addrs: list[int | str] | None = None,
    remove_insts: list[int | str] | None = None,
    nodes_to_prune: list[int | str] | None = None,
    avoid_runs: list[int | str] | None = None,
    byte_code_regions: list[list[int | str]] | None = None,
    prev_unroll_vm_addrs: list[list[Any]] | None = None,
    vpc_loc: str | None = None,
    vpc_mem_loc: int | str | None = None,
    base_addr: int | str | None = None,
    calling_convention: str | None = None,
    selfmodifying_code: bool = True,
    use_cfg_fast: bool = False,
    enable_verification: bool = True,
    stdin_hex: str | None = None,
    deobf_dump_path: str | None = None,
    hooks: list[dict[str, Any]] | None = None,
    load_win32api_definitions: bool = False,
    main_func_prototype: str | None = None,
    init_regs: dict[str, int | str] | None = None,
    recursion_limit: int = 20000,
    extra_options: dict[str, Any] | None = None,
) -> str:
    """Generate a self-contained Python runner script for PUSHAN's VMDeobfuscation."""
    if preset not in PRESETS:
        raise ValueError(f"Unknown preset {preset!r}. Expected one of: {', '.join(PRESETS)}")

    if calling_convention is not None and calling_convention not in CALLING_CONVENTIONS:
        raise ValueError(
            f"Unknown calling_convention {calling_convention!r}. Expected one of: {', '.join(CALLING_CONVENTIONS)}"
        )

    start_addr_int = parse_addr(start_addr)
    vm_start_int = parse_addr(vm_start_addr) if vm_start_addr is not None else start_addr_int
    deobf_start_int = parse_addr(deobfuscation_start_addr) if deobfuscation_start_addr is not None else None
    deobf_end_ints = _parse_addr_list(deobfuscation_end_addr) if deobfuscation_end_addr is not None else None
    stop_ints = _parse_addr_list(stop_addrs)
    remove_ints = _parse_addr_list(remove_insts)
    prune_ints = _parse_addr_list(nodes_to_prune)
    avoid_ints = _parse_addr_list(avoid_runs)
    vpc_mem_int = parse_addr(vpc_mem_loc) if vpc_mem_loc is not None else None
    base_addr_int = parse_addr(base_addr) if base_addr is not None else None

    if stdin_hex is not None:
        bytes.fromhex(stdin_hex)

    parsed_regions: list[list[int]] | None = None
    if byte_code_regions is not None:
        parsed_regions = []
        for pair in byte_code_regions:
            if len(pair) != 2:
                raise ValueError(f"byte_code_regions entries must have 2 addresses, got {pair!r}")
            parsed_regions.append([parse_addr(pair[0]), parse_addr(pair[1])])

    parsed_unroll: list[tuple[int, list[int], str]] | None = None
    if prev_unroll_vm_addrs is not None:
        parsed_unroll = []
        for entry in prev_unroll_vm_addrs:
            if len(entry) != 3:
                raise ValueError(f"prev_unroll_vm_addrs entries must be [vm_start, [end_addrs], vip_reg], got {entry!r}")
            parsed_unroll.append((parse_addr(entry[0]), _parse_addr_list(entry[1]), str(entry[2])))

    parsed_regs: list[tuple[str, int]] = []
    if init_regs:
        for reg_name, reg_val in init_regs.items():
            if not _REG_NAME_RE.match(reg_name):
                raise ValueError(f"Invalid register name {reg_name!r}")
            parsed_regs.append((reg_name, parse_addr(reg_val)))

    proto_expr = _parse_prototype_expr(main_func_prototype) if main_func_prototype else None
    hook_lines = _build_hook_lines(hooks) if hooks else []

    vm_kwargs: dict[str, Any] = dict(PRESETS[preset])
    if deobf_start_int is not None:
        vm_kwargs["deobfuscation_start_addr"] = deobf_start_int
    if deobf_end_ints is not None:
        vm_kwargs["deobfuscation_end_addr"] = deobf_end_ints
    if remove_ints:
        vm_kwargs["remove_insts"] = remove_ints
    if prune_ints:
        vm_kwargs["nodes_to_prune"] = prune_ints
    if avoid_ints:
        vm_kwargs["avoid_runs"] = avoid_ints
    if parsed_regions is not None:
        vm_kwargs["byte_code_regions"] = parsed_regions
    if vpc_loc is not None:
        vm_kwargs["vpc_loc"] = vpc_loc
    if vpc_mem_int is not None:
        vm_kwargs["vpc_mem_loc"] = vpc_mem_int

    if extra_options:
        unknown = sorted(set(extra_options) - ALLOWED_VM_DEOBF_PARAMS)
        if unknown:
            raise ValueError(f"Unsupported VMDeobfuscation option(s): {', '.join(unknown)}")
        vm_kwargs.update(extra_options)

    main_opts: dict[str, Any] = {}
    if base_addr_int is not None:
        main_opts["base_addr"] = base_addr_int

    cc_cls_name = CALLING_CONVENTIONS.get(calling_convention) if calling_convention else None
    lines = [
        "import logging",
        "import os",
        "import sys",
        "import time",
        "import angr",
        "import claripy",
        "from angr.analyses.vm_deobfuscation.vm_deobfuscation import InputConcretizeEngine",
        "from angr.state_plugins.inspect import BP, BP_BEFORE",
        "from angr.storage.memory_mixins import DefaultListPagesMemory",
    ]
    if proto_expr:
        lines.append(
            "from angr.sim_type import SimTypeBottom, SimTypeChar, SimTypeDouble, SimTypeFunction, "
            "SimTypeInt, SimTypeLong, SimTypePointer, SimTypeTop"
        )

    lines.extend(
        [
            "",
            f"sys.setrecursionlimit({max(1000, int(recursion_limit))})",
            "os.makedirs('logs', exist_ok=True)",
            "log_file = os.path.join('logs', time.strftime('%Y%m%d_%H%M%S') + '.log')",
            "fh = logging.FileHandler(log_file)",
            "fh.setLevel(logging.INFO)",
            "fh.setFormatter(logging.Formatter('%(asctime)s - %(name)s - %(levelname)s - %(message)s'))",
            "for logger_name in ('angr.analyses.cfg.cfg_vm_deobfuscation', 'angr.analyses.vm_deobfuscation'):",
            "    lg = logging.getLogger(logger_name)",
            "    lg.setLevel(logging.INFO)",
            "    lg.addHandler(fh)",
            "",
            f"BINARY_PATH = {json.dumps(binary_path)}",
            f"MAIN_OPTS = {repr(main_opts)}",
            "proj = angr.Project(",
            "    BINARY_PATH,",
            "    auto_load_libs=False,",
            "    engine=InputConcretizeEngine,",
            f"    selfmodifying_code={bool(selfmodifying_code)!r},",
            "    main_opts=MAIN_OPTS,",
            ")",
            "angr.SimState._presets['default']._default_plugins['sym_memory'] = DefaultListPagesMemory",
            "",
        ]
    )

    if load_win32api_definitions:
        lines.append("angr.procedures.definitions.load_win32api_definitions()")
    if deobf_dump_path:
        lines.append(f"proj.vm_deob_dump_path = {json.dumps(deobf_dump_path)}")
    if cc_cls_name:
        lines.append(f"proj.factory._default_cc = angr.calling_conventions.{cc_cls_name}")

    lines.extend(hook_lines)
    lines.extend(
        [
            f"START_ADDR = {hex(start_addr_int)}",
            f"VM_START_ADDR = {hex(vm_start_int)}",
            "start_state = proj.factory.blank_state(",
            "    addr=START_ADDR,",
            "    add_options={angr.sim_options.REPLACEMENT_SOLVER, angr.sim_options.DO_CCALLS},",
            ")",
            "start_state.globals['concretized_load_addr_dict'] = {}",
            "start_state.globals['replaced_asts_str'] = {}",
            "start_state.globals['skip_bt_insts'] = True",
            "",
        ]
    )

    for reg_name, reg_val in parsed_regs:
        lines.append(f"setattr(start_state.regs, {json.dumps(reg_name)}, {hex(reg_val)})")

    lines.extend(
        [
            "actual_sp = start_state.solver.eval(start_state.regs.sp)",
            "start_state.regs.sp = start_state.solver.BVS('precon_sp', proj.arch.bits)",
            "start_state.preconstrainer.preconstrain(actual_sp, start_state.regs.sp)",
            "proj.initial_sp_value = start_state.solver.eval(start_state.regs.sp)",
            "",
        ]
    )

    if stop_ints:
        lines.extend(
            [
                "def _stop_analysis(state):",
                "    state.globals['stop_analysis'] = True",
                "",
                f"for stop_addr in {stop_ints!r}:",
                "    start_state.inspect.add_breakpoint('irsb', BP(BP_BEFORE, address=stop_addr, action=_stop_analysis))",
                "",
            ]
        )

    if enable_verification:
        verf_args = [
            "    addr=START_ADDR,",
            "    add_options={",
            "        angr.sim_options.DO_CCALLS,",
            "        angr.sim_options.CONCRETIZE,",
            "        angr.sim_options.INITIALIZE_ZERO_REGISTERS,",
            "    },",
            "    concrete_fs=True,",
            "    chroot=os.path.dirname(os.path.abspath(BINARY_PATH)),",
        ]
        if stdin_hex:
            lines.append(f"verf_stdin = claripy.BVV(bytes.fromhex({json.dumps(stdin_hex)}))")
            verf_args.append("    stdin=verf_stdin,")
        lines.append("verification_state = proj.factory.blank_state(")
        lines.extend(verf_args)
        lines.append(")")
    else:
        lines.append("verification_state = None")

    if use_cfg_fast:
        lines.extend(
            [
                "cfg_fast_proj = angr.Project(BINARY_PATH, auto_load_libs=False, main_opts=MAIN_OPTS)",
                "cfg_fast_graph = cfg_fast_proj.analyses.CFGFast(normalize=False, resolve_indirect_jumps=False)",
            ]
        )
    else:
        lines.append("cfg_fast_graph = None")

    if proto_expr:
        lines.append(f"decomp_main_func_prototype = {proto_expr}")
        proto_kwarg = "    decomp_main_func_prototype=decomp_main_func_prototype,"
    else:
        proto_kwarg = None

    lines.extend(
        [
            "",
            f"vsp_reg = {vsp_reg!r}",
            f"prev_unroll_vm_addrs = {parsed_unroll!r}",
            f"vm_options = {repr(vm_kwargs)}",
            "proj.analyses.VMDeobfuscation(",
            "    vsp_reg,",
            "    prev_unroll_vm_addrs=prev_unroll_vm_addrs,",
            "    start_addr=START_ADDR,",
            "    start_state=start_state,",
            "    cfg_fast_graph=cfg_fast_graph,",
            "    vm_start_addr=VM_START_ADDR,",
            "    verification_state=verification_state,",
            *([proto_kwarg] if proto_kwarg else []),
            "    **vm_options,",
            ")",
            "print('[*] PUSHAN deobfuscation finished')",
        ]
    )
    return "\n".join(lines) + "\n"
