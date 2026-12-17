"""Pure-Python parsers for PUSHAN outputs: deobf dumps, C pseudocode, and pushan-eval metrics."""

from __future__ import annotations

import gzip
import json
import re
from pathlib import Path

_EVAL_PATTERNS: dict[str, tuple[str, type]] = {
    "ged": (r"\[\+\]\s*GED:\s*([+-]?\d+(?:\.\d+)?)", float),
    "similarity_percent": (r"\[\+\]\s*Similarity score:\s*([+-]?\d+(?:\.\d+)?)%", float),
    "node_diff": (r"\[\+\]\s*Node diff:\s*([+-]?\d+)", int),
    "edge_diff": (r"\[\+\]\s*Edge diff:\s*([+-]?\d+)", int),
    "signed_node_diff": (r"\[\+\]\s*Signed node diff:\s*([+-]?\d+)", int),
    "signed_edge_diff": (r"\[\+\]\s*Signed edge diff:\s*([+-]?\d+)", int),
    "original_nodes": (r"\[\+\]\s*Original nodes:\s*(\d+)", int),
    "original_edges": (r"\[\+\]\s*Original edges:\s*(\d+)", int),
    "deobfuscated_nodes": (r"\[\+\]\s*Deobfuscated nodes:\s*(\d+)", int),
    "deobfuscated_edges": (r"\[\+\]\s*Deobfuscated edges:\s*(\d+)", int),
}


def _fmt_big_addr(raw: str | int | None) -> str | None:
    if raw is None:
        return None
    val = int(raw, 10) if isinstance(raw, str) else int(raw)
    if val < 0:
        return str(val)
    return hex(val) if val.bit_length() <= 64 else f"{str(val)[:24]}...({val.bit_length()}b)"


def inspect_deobf_dump(path: str, include_blocks: bool = False, max_blocks: int = 20) -> dict:
    """Summarize a gzipped JSON or plain JSON graph dump written by PUSHAN deobf_writer."""
    dump_path = Path(path)
    if not dump_path.is_file():
        raise FileNotFoundError(f"Deobfuscation dump not found: {path}")

    raw_bytes = dump_path.read_bytes()
    if raw_bytes[:2] == b"\x1f\x8b":
        text = gzip.decompress(raw_bytes).decode("utf-8")
    else:
        text = raw_bytes.decode("utf-8")

    doc = json.loads(text)
    nodes = doc.get("nodes") or []
    edges = doc.get("edges") or []
    callees = doc.get("callees") or []
    func = doc.get("function") or {}

    edge_types: dict[str, int] = {}
    for edge in edges:
        etype = str(edge.get("type", "unknown"))
        edge_types[etype] = edge_types.get(etype, 0) + 1

    total_stmts = 0
    for node in nodes:
        irsb = node.get("irsb") or {}
        total_stmts += len(irsb.get("statements") or [])

    summary: dict = {
        "path": str(dump_path.resolve()),
        "format_version": doc.get("format_version"),
        "producer": doc.get("producer"),
        "project": doc.get("project"),
        "function": {
            "name": func.get("name"),
            "addr": _fmt_big_addr(func.get("addr")),
            "prototype": func.get("prototype"),
            "calling_convention": func.get("calling_convention"),
            "normalized": func.get("normalized"),
            "returning": func.get("returning"),
            "startpoint": func.get("startpoint"),
            "ret_sites_count": len(func.get("ret_sites") or []),
        },
        "counts": {
            "nodes": len(nodes),
            "edges": len(edges),
            "callees": len(callees),
            "vex_statements": total_stmts,
            "enc_addr_map_entries": len(doc.get("enc_addr_map") or []),
            "callsite_prototypes": len(doc.get("callsite_prototypes") or []),
        },
        "edge_types": edge_types,
    }

    if include_blocks:
        cap = max(1, min(max_blocks, 100))
        preview = []
        for node in nodes[:cap]:
            irsb = node.get("irsb") or {}
            preview.append(
                {
                    "key": node.get("key"),
                    "addr": _fmt_big_addr(node.get("addr")),
                    "size": node.get("size"),
                    "name": node.get("name"),
                    "simprocedure_name": node.get("simprocedure_name"),
                    "instruction_count": len(node.get("instruction_addrs") or []),
                    "stmt_count": len(irsb.get("statements") or []),
                    "no_ret": node.get("no_ret"),
                }
            )
        summary["blocks_preview"] = preview
        summary["blocks_truncated"] = len(nodes) > cap

    return summary


def read_decompiled_result(path: str, start_line: int = 1, end_line: int | None = None) -> dict:
    """Read decompiled C output (e.g. last_decomp_result.c) with bounded line slicing."""
    target = Path(path)
    if target.is_dir():
        target = target / "last_decomp_result.c"
    if not target.is_file():
        raise FileNotFoundError(f"Decompiled C file not found: {target}")

    all_lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
    total_lines = len(all_lines)
    start = max(1, start_line)
    effective_end = min(total_lines, end_line) if end_line is not None else min(total_lines, start + 399)
    if effective_end < start and total_lines > 0:
        effective_end = min(total_lines, start)

    sliced = all_lines[start - 1 : effective_end] if total_lines > 0 else []

    sibling_stats: dict[str, str] = {}
    for fname in ("inst_count.txt", "total_node_count"):
        candidate = target.parent / fname
        if candidate.is_file():
            sibling_stats[fname] = candidate.read_text(encoding="utf-8", errors="replace").strip()

    return {
        "path": str(target.resolve()),
        "total_lines": total_lines,
        "start_line": start,
        "end_line": effective_end,
        "truncated": effective_end < total_lines,
        "content": "\n".join(sliced),
        "sibling_stats": sibling_stats,
    }


def parse_eval_output(stdout: str) -> dict:
    """Parse structured CFG similarity metrics from pushan-eval CLI stdout."""
    metrics: dict[str, float | int] = {}
    for key, (pattern, caster) in _EVAL_PATTERNS.items():
        match = re.search(pattern, stdout)
        if match:
            metrics[key] = caster(match.group(1))
    return metrics
