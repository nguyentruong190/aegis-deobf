"""Pure-Python parsers for PUSHAN outputs: deobf dumps, C pseudocode, logs, and pushan-eval metrics."""

from __future__ import annotations

import gzip
import json
import re
import threading
from collections import OrderedDict
from pathlib import Path
from typing import Any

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

_DUMP_CACHE_LOCK = threading.Lock()
_DUMP_CACHE: OrderedDict[tuple[str, int, int], dict[str, Any]] = OrderedDict()
_MAX_CACHED_DUMPS = 4

_STARTED_RE = re.compile(r"\bStarted:\s+(.+?)\s*$")
_FINISHED_RE = re.compile(r"\bFinished:\s+(.+?)\s*$")
_TIMING_RE = re.compile(r"\[timing\]\s*(.+?)\s+took\s+([0-9.]+)\s+seconds")
_ELAPSED_RE = re.compile(r"time taken so far\s+([0-9.]+)\s+seconds")


def _fmt_big_addr(raw: str | int | None) -> str | None:
    if raw is None:
        return None
    val = int(raw, 10) if isinstance(raw, str) else int(raw)
    if val < 0:
        return str(val)
    return hex(val) if val.bit_length() <= 64 else f"{str(val)[:24]}...({val.bit_length()}b)"


def _load_dump_cached(dump_path: Path) -> tuple[dict[str, Any], bool]:
    resolved = dump_path.resolve()
    st = resolved.stat()
    key = (str(resolved), st.st_mtime_ns, st.st_size)

    with _DUMP_CACHE_LOCK:
        hit = _DUMP_CACHE.get(key)
        if hit is not None:
            _DUMP_CACHE.move_to_end(key)
            return hit, True

    raw_bytes = resolved.read_bytes()
    text = gzip.decompress(raw_bytes).decode("utf-8") if raw_bytes[:2] == b"\x1f\x8b" else raw_bytes.decode("utf-8")
    doc = json.loads(text)

    with _DUMP_CACHE_LOCK:
        _DUMP_CACHE[key] = doc
        _DUMP_CACHE.move_to_end(key)
        while len(_DUMP_CACHE) > _MAX_CACHED_DUMPS:
            _DUMP_CACHE.popitem(last=False)

    return doc, False


def _export_cfg(nodes: list[dict], edges: list[dict], fmt: str, max_nodes: int = 250) -> tuple[str, bool]:
    kept_nodes = nodes[:max_nodes]
    kept_keys = {str(n.get("key")) for n in kept_nodes}
    truncated = len(nodes) > max_nodes

    if fmt == "mermaid":
        lines = ["flowchart TD"]
        for node in kept_nodes:
            key = str(node.get("key", ""))
            safe_id = re.sub(r"[^a-zA-Z0-9_]", "_", key)
            addr = _fmt_big_addr(node.get("addr")) or "?"
            stmt_cnt = len((node.get("irsb") or {}).get("statements") or [])
            label = f"{key} @ {addr} ({stmt_cnt} stmts)".replace('"', "'")
            lines.append(f'    {safe_id}["{label}"]')
        for edge in edges:
            src = str(edge.get("src", ""))
            dst = str(edge.get("dst") or edge.get("callee") or "")
            if src in kept_keys and dst in kept_keys:
                s_id = re.sub(r"[^a-zA-Z0-9_]", "_", src)
                d_id = re.sub(r"[^a-zA-Z0-9_]", "_", dst)
                etype = str(edge.get("type", "transition")).replace("|", "/")
                lines.append(f"    {s_id} -->|{etype}| {d_id}")
        return "\n".join(lines), truncated

    if fmt == "dot":
        lines = ["digraph pushan_cfg {"]
        for node in kept_nodes:
            key = str(node.get("key", ""))
            addr = _fmt_big_addr(node.get("addr")) or "?"
            stmt_cnt = len((node.get("irsb") or {}).get("statements") or [])
            label = f"{key}\\n{addr}\\n{stmt_cnt} stmts".replace('"', '\\"')
            lines.append(f'    "{key}" [label="{label}"];')
        for edge in edges:
            src = str(edge.get("src", ""))
            dst = str(edge.get("dst") or edge.get("callee") or "")
            if src in kept_keys and dst in kept_keys:
                etype = str(edge.get("type", "transition")).replace('"', '\\"')
                lines.append(f'    "{src}" -> "{dst}" [label="{etype}"];')
        lines.append("}")
        return "\n".join(lines), truncated

    raise ValueError(f"Unsupported export_format {fmt!r}; expected 'mermaid' or 'dot'.")


def inspect_deobf_dump(
    path: str,
    include_blocks: bool = False,
    max_blocks: int = 20,
    block_key: str | None = None,
    export_format: str | None = None,
) -> dict:
    """Summarize or export a gzipped JSON or plain JSON graph dump written by PUSHAN deobf_writer."""
    dump_path = Path(path)
    if dump_path.is_dir():
        dumps = sorted(dump_path.glob("*.json.gz")) or sorted(dump_path.glob("*.json"))
        if not dumps:
            raise FileNotFoundError(f"No deobfuscation dump found in directory: {dump_path}")
        dump_path = dumps[0]
    if not dump_path.is_file():
        raise FileNotFoundError(f"Deobfuscation dump not found: {path}")

    doc, cache_hit = _load_dump_cached(dump_path)
    nodes = doc.get("nodes") or []
    edges = doc.get("edges") or []
    callees = doc.get("callees") or []
    func = doc.get("function") or {}

    if block_key is not None:
        node = next((n for n in nodes if n.get("key") == block_key), None)
        if node is None:
            raise KeyError(f"Block key {block_key!r} not found in {dump_path}")
        irsb = node.get("irsb") or {}
        stmts = irsb.get("statements") or []
        return {
            "path": str(dump_path.resolve()),
            "cache_hit": cache_hit,
            "key": node.get("key"),
            "addr": _fmt_big_addr(node.get("addr")),
            "addr_raw": node.get("addr"),
            "size": node.get("size"),
            "name": node.get("name"),
            "simprocedure_name": node.get("simprocedure_name"),
            "no_ret": node.get("no_ret"),
            "block_id": node.get("block_id"),
            "instruction_addrs": [_fmt_big_addr(a) for a in (node.get("instruction_addrs") or [])],
            "statement_count": len(stmts),
            "statements_truncated": len(stmts) > 120,
            "statements": stmts[:120],
        }

    edge_types: dict[str, int] = {}
    for edge in edges:
        etype = str(edge.get("type", "unknown"))
        edge_types[etype] = edge_types.get(etype, 0) + 1

    total_stmts = 0
    for node in nodes:
        irsb = node.get("irsb") or {}
        total_stmts += len(irsb.get("statements") or [])

    summary: dict[str, Any] = {
        "path": str(dump_path.resolve()),
        "cache_hit": cache_hit,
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

    if export_format is not None:
        graph_text, graph_truncated = _export_cfg(nodes, edges, export_format.strip().lower())
        summary["export_format"] = export_format.strip().lower()
        summary["graph_truncated"] = graph_truncated
        summary["graph"] = graph_text

    return summary


def read_decompiled_result(
    path: str,
    start_line: int = 1,
    end_line: int | None = None,
    search_pattern: str | None = None,
    context_lines: int = 2,
) -> dict:
    """Read or regex-search decompiled C output (last_decomp_result.c) with bounded slicing."""
    target = Path(path)
    if target.is_dir():
        target = target / "last_decomp_result.c"
    if not target.is_file():
        raise FileNotFoundError(f"Decompiled C file not found: {target}")

    all_lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
    total_lines = len(all_lines)

    sibling_stats: dict[str, str] = {}
    for fname in ("inst_count.txt", "total_node_count"):
        candidate = target.parent / fname
        if candidate.is_file():
            sibling_stats[fname] = candidate.read_text(encoding="utf-8", errors="replace").strip()

    if search_pattern is not None:
        try:
            regex = re.compile(search_pattern, re.IGNORECASE)
        except re.error as exc:
            raise ValueError(f"Invalid search_pattern regex: {exc}") from exc

        ctx = max(0, min(int(context_lines), 10))
        matches: list[dict[str, Any]] = []
        total_matches = 0
        for idx, line in enumerate(all_lines):
            if regex.search(line):
                total_matches += 1
                if len(matches) < 50:
                    lo = max(0, idx - ctx)
                    hi = min(total_lines, idx + ctx + 1)
                    matches.append(
                        {
                            "line_number": idx + 1,
                            "line": line,
                            "snippet": "\n".join(f"{ln + 1}: {all_lines[ln]}" for ln in range(lo, hi)),
                        }
                    )
        return {
            "path": str(target.resolve()),
            "total_lines": total_lines,
            "search_pattern": search_pattern,
            "total_matches": total_matches,
            "matches_truncated": total_matches > 50,
            "matches": matches,
            "sibling_stats": sibling_stats,
        }

    start = max(1, start_line)
    effective_end = min(total_lines, end_line) if end_line is not None else min(total_lines, start + 399)
    if effective_end < start and total_lines > 0:
        effective_end = min(total_lines, start)

    sliced = all_lines[start - 1 : effective_end] if total_lines > 0 else []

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


def parse_pushan_progress(log_text: str) -> dict[str, Any]:
    """Extract active stage, completed stage timings, elapsed seconds, and tracebacks from PUSHAN logs."""
    stage_stack: list[str] = []
    completed: list[dict[str, Any]] = []
    last_elapsed: float | None = None

    lines = log_text.splitlines()
    for line in lines:
        m_start = _STARTED_RE.search(line)
        if m_start:
            stage_stack.append(m_start.group(1).strip())
            continue
        m_fin = _FINISHED_RE.search(line)
        if m_fin:
            fin_name = m_fin.group(1).strip()
            if stage_stack and stage_stack[-1] == fin_name:
                stage_stack.pop()
            elif fin_name in stage_stack:
                stage_stack.remove(fin_name)
            continue
        m_time = _TIMING_RE.search(line)
        if m_time:
            completed.append(
                {
                    "stage": m_time.group(1).strip(),
                    "seconds": float(m_time.group(2)),
                }
            )
            continue
        m_elapsed = _ELAPSED_RE.search(line)
        if m_elapsed:
            last_elapsed = float(m_elapsed.group(1))

    traceback_tail: str | None = None
    for idx in range(len(lines) - 1, -1, -1):
        if "Traceback (most recent call last):" in lines[idx]:
            traceback_tail = "\n".join(lines[idx : idx + 25])
            break

    return {
        "current_stage": stage_stack[-1] if stage_stack else None,
        "active_stages": stage_stack,
        "completed_stages": completed[-20:],
        "last_elapsed_logged_sec": last_elapsed,
        "traceback_tail": traceback_tail,
    }
