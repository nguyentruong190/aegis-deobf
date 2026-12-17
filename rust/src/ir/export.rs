use std::fs::File;
use std::io::Write;
use std::path::Path;

use flate2::write::GzEncoder;
use flate2::Compression;
use serde_json::{json, Value};

use crate::engine::cfg_recovery::{FoldedPredicate, ResolvedBranch};
use crate::loader::BinaryImage;

use super::{BinOp, CfgGraph, Expr, ExprArena, ExprId, Stmt, Terminator, UnOp};

pub fn to_pseudocode(cfg: &CfgGraph, arena: &ExprArena, func_name: &str) -> String {
    let mut out = Vec::new();
    out.push(format!("// Recovered by aegis-arm64 ({} blocks, {} edges)", cfg.blocks.len(), cfg.edge_count()));
    out.push(format!("uint64_t {func_name}(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3) {{"));

    for (bid, block) in &cfg.blocks {
        out.push(format!("loc_{bid:x}: // orig={:#x}", block.orig_addr));
        for stmt in &block.stmts {
            match stmt {
                Stmt::AssignReg { reg, val, .. } => {
                    out.push(format!("    {reg} = {};", arena.format_expr(*val)));
                }
                Stmt::AssignTemp { temp, val } => {
                    out.push(format!("    uint64_t t{temp} = {};", arena.format_expr(*val)));
                }
                Stmt::Store { addr, val, bytes } => {
                    out.push(format!(
                        "    *(uint{}_t*)({}) = {};",
                        u16::from(*bytes) * 8,
                        arena.format_expr(*addr),
                        arena.format_expr(*val)
                    ));
                }
                Stmt::Call { target, symbol, ins_addr } => {
                    let callee = symbol
                        .as_deref()
                        .map(str::to_string)
                        .unwrap_or_else(|| arena.format_expr(*target));
                    out.push(format!("    x0 = {callee}(x0, x1, x2, x3); // @ {ins_addr:#x}"));
                }
                Stmt::Comment(c) => {
                    out.push(format!("    // {c}"));
                }
            }
        }
        match &block.term {
            Terminator::Jump(t) => out.push(format!("    goto loc_{t:x};")),
            Terminator::CondBranch {
                cond,
                true_target,
                false_target,
            } => {
                out.push(format!(
                    "    if ({}) goto loc_{true_target:x}; else goto loc_{false_target:x};",
                    arena.format_expr(*cond)
                ));
            }
            Terminator::IndirectBranch {
                target,
                resolved_targets,
            } => {
                if resolved_targets.is_empty() {
                    out.push(format!("    // indirect jump to {}", arena.format_expr(*target)));
                } else {
                    let targets: Vec<String> = resolved_targets.iter().map(|t| format!("loc_{t:x}")).collect();
                    out.push(format!(
                        "    switch ({}) {{ /* {} */ }}",
                        arena.format_expr(*target),
                        targets.join(", ")
                    ));
                }
            }
            Terminator::Switch { index, cases, default } => {
                out.push(format!("    switch ({}) {{", arena.format_expr(*index)));
                for &(val, tgt) in cases {
                    out.push(format!("        case {val}: goto loc_{tgt:x};"));
                }
                if let Some(d) = default {
                    out.push(format!("        default: goto loc_{d:x};"));
                }
                out.push("    }".to_string());
            }
            Terminator::Ret => out.push("    return x0;".to_string()),
            Terminator::Unreachable => out.push("    __builtin_unreachable();".to_string()),
        }
    }
    out.push("}".to_string());
    out.join("\n") + "\n"
}

pub fn to_mermaid(cfg: &CfgGraph, arena: &ExprArena) -> String {
    let mut lines = vec!["flowchart TD".to_string()];
    for (bid, block) in cfg.blocks.iter().take(250) {
        let label = format!("n{bid} @ {:#x} ({} stmts)", block.orig_addr, block.stmts.len());
        lines.push(format!("    n{bid}[\"{label}\"]"));
    }
    for (bid, block) in cfg.blocks.iter().take(250) {
        match &block.term {
            Terminator::Jump(t) => lines.push(format!("    n{bid} -->|jump| n{t}")),
            Terminator::CondBranch {
                cond,
                true_target,
                false_target,
            } => {
                let c_str = arena.format_expr(*cond).replace('"', "'").replace('|', "/");
                lines.push(format!("    n{bid} -->|T: {c_str}| n{true_target}"));
                lines.push(format!("    n{bid} -->|F| n{false_target}"));
            }
            Terminator::IndirectBranch { resolved_targets, .. } => {
                for t in resolved_targets {
                    lines.push(format!("    n{bid} -->|indirect| n{t}"));
                }
            }
            Terminator::Switch { cases, default, .. } => {
                for &(val, t) in cases {
                    lines.push(format!("    n{bid} -->|case {val}| n{t}"));
                }
                if let Some(d) = default {
                    lines.push(format!("    n{bid} -->|default| n{d}"));
                }
            }
            Terminator::Ret | Terminator::Unreachable => {}
        }
    }
    lines.join("\n")
}

pub fn to_dot(cfg: &CfgGraph, arena: &ExprArena) -> String {
    let mut lines = vec!["digraph aegis_arm64_cfg {".to_string()];
    for (bid, block) in cfg.blocks.iter().take(250) {
        lines.push(format!(
            "    \"n{bid}\" [label=\"n{bid}\\n{:#x}\\n{} stmts\"];",
            block.orig_addr,
            block.stmts.len()
        ));
    }
    for (bid, block) in cfg.blocks.iter().take(250) {
        match &block.term {
            Terminator::Jump(t) => lines.push(format!("    \"n{bid}\" -> \"n{t}\" [label=\"jump\"];")),
            Terminator::CondBranch {
                cond,
                true_target,
                false_target,
            } => {
                let c_str = arena.format_expr(*cond).replace('"', "\\\"");
                lines.push(format!("    \"n{bid}\" -> \"n{true_target}\" [label=\"T: {c_str}\"];"));
                lines.push(format!("    \"n{bid}\" -> \"n{false_target}\" [label=\"F\"];"));
            }
            Terminator::IndirectBranch { resolved_targets, .. } => {
                for t in resolved_targets {
                    lines.push(format!("    \"n{bid}\" -> \"n{t}\" [label=\"indirect\"];"));
                }
            }
            Terminator::Switch { cases, default, .. } => {
                for &(val, t) in cases {
                    lines.push(format!("    \"n{bid}\" -> \"n{t}\" [label=\"case {val}\"];"));
                }
                if let Some(d) = default {
                    lines.push(format!("    \"n{bid}\" -> \"n{d}\" [label=\"default\"];"));
                }
            }
            Terminator::Ret | Terminator::Unreachable => {}
        }
    }
    lines.push("}".to_string());
    lines.join("\n")
}

fn expr_to_vex_json(arena: &ExprArena, id: ExprId) -> Value {
    match arena.get(id) {
        Expr::Const(v) => json!({"tag": "Const", "ty": "Ity_I64", "value": v.to_string()}),
        Expr::Reg(r) => json!({"tag": "Get", "reg": r.to_string(), "ty": "Ity_I64"}),
        Expr::Temp(t) => json!({"tag": "RdTmp", "tmp": t}),
        Expr::UnOp(op, a) => {
            let op_name = match op {
                UnOp::Not => "Iop_Not64",
                UnOp::Neg => "Iop_Neg64",
                UnOp::ZExt32 => "Iop_32Uto64",
                UnOp::SExt32 => "Iop_32Sto64",
                UnOp::ZExt16 => "Iop_16Uto64",
                UnOp::SExt16 => "Iop_16Sto64",
                UnOp::ZExt8 => "Iop_8Uto64",
                UnOp::SExt8 => "Iop_8Sto64",
            };
            json!({"tag": "Unop", "op": op_name, "args": [expr_to_vex_json(arena, *a)]})
        }
        Expr::BinOp(op, a, b) => {
            let op_name = match op {
                BinOp::Add => "Iop_Add64",
                BinOp::Sub => "Iop_Sub64",
                BinOp::Mul => "Iop_Mul64",
                BinOp::UDiv => "Iop_DivU64",
                BinOp::SDiv => "Iop_DivS64",
                BinOp::And => "Iop_And64",
                BinOp::Or => "Iop_Or64",
                BinOp::Xor => "Iop_Xor64",
                BinOp::Shl => "Iop_Shl64",
                BinOp::Lsr => "Iop_Shr64",
                BinOp::Asr => "Iop_Sar64",
                BinOp::Ror => "Iop_Ror64",
                BinOp::Eq => "Iop_CmpEQ64",
                BinOp::Ne => "Iop_CmpNE64",
                BinOp::Ult => "Iop_CmpLT64U",
                BinOp::Ule => "Iop_CmpLE64U",
                BinOp::Slt => "Iop_CmpLT64S",
                BinOp::Sle => "Iop_CmpLE64S",
            };
            json!({"tag": "Binop", "op": op_name, "args": [expr_to_vex_json(arena, *a), expr_to_vex_json(arena, *b)]})
        }
        Expr::Select(c, t, f) => json!({
            "tag": "ITE",
            "cond": expr_to_vex_json(arena, *c),
            "iftrue": expr_to_vex_json(arena, *t),
            "iffalse": expr_to_vex_json(arena, *f),
        }),
        Expr::Load { addr, bytes, .. } => json!({
            "tag": "Load",
            "ty": format!("Ity_I{}", u16::from(*bytes) * 8),
            "addr": expr_to_vex_json(arena, *addr),
        }),
        Expr::Intrinsic { op, args } => json!({
            "tag": "CCall",
            "callee": op,
            "args": args.iter().map(|&a| expr_to_vex_json(arena, a)).collect::<Vec<_>>(),
        }),
        Expr::Unknown(s) => json!({"tag": "Binder", "note": s}),
    }
}

/// Emit gzipped JSON compatible with Aegis/PUSHAN's `deobf_schema.py` so `aegis_inspect_deobf_dump` and `aegis-arm64 evaluate-cfg` read it directly.
pub fn write_deobf_dump_gz(
    cfg: &CfgGraph,
    arena: &ExprArena,
    image: &BinaryImage,
    func_name: &str,
    path: impl AsRef<Path>,
) -> std::io::Result<()> {
    let mut nodes = Vec::with_capacity(cfg.blocks.len());
    let mut edges = Vec::new();
    let mut ret_sites = Vec::new();

    for (bid, block) in &cfg.blocks {
        let key = format!("n{bid}");
        let mut stmts_json = vec![json!({"tag": "IMark", "addr": block.orig_addr.to_string(), "len": block.ins_addrs.len() * 4})];
        for s in &block.stmts {
            match s {
                Stmt::AssignReg { reg, val, .. } => stmts_json.push(json!({
                    "tag": "Put",
                    "reg": reg.to_string(),
                    "data": expr_to_vex_json(arena, *val),
                })),
                Stmt::AssignTemp { temp, val } => stmts_json.push(json!({
                    "tag": "WrTmp",
                    "tmp": temp,
                    "data": expr_to_vex_json(arena, *val),
                })),
                Stmt::Store { addr, val, .. } => stmts_json.push(json!({
                    "tag": "Store",
                    "addr": expr_to_vex_json(arena, *addr),
                    "data": expr_to_vex_json(arena, *val),
                })),
                Stmt::Call { target, symbol, ins_addr } => stmts_json.push(json!({
                    "tag": "Dirty",
                    "ins_addr": ins_addr.to_string(),
                    "symbol": symbol,
                    "target": expr_to_vex_json(arena, *target),
                })),
                Stmt::Comment(c) => stmts_json.push(json!({"tag": "NoOp", "comment": c})),
            }
        }
        if let Terminator::CondBranch { cond, true_target, .. } = &block.term {
            stmts_json.push(json!({
                "tag": "Exit",
                "guard": expr_to_vex_json(arena, *cond),
                "dst": true_target.to_string(),
            }));
        }

        if matches!(block.term, Terminator::Ret) {
            ret_sites.push(key.clone());
        }

        let ins_strs: Vec<String> = block.ins_addrs.iter().map(|a| a.to_string()).collect();
        nodes.push(json!({
            "key": key,
            "addr": block.orig_addr.to_string(),
            "size": block.ins_addrs.len() * 4,
            "name": image.symbol_at(block.orig_addr),
            "simprocedure_name": Value::Null,
            "no_ret": false,
            "is_syscall": false,
            "function_address": cfg.entry_id.to_string(),
            "thumb": false,
            "byte_string": Value::Null,
            "instruction_addrs": ins_strs,
            "block_id": [block.orig_addr.to_string()],
            "irsb": {"statements": stmts_json},
        }));

        for succ in CfgGraph::successors(&block.term) {
            edges.push(json!({
                "type": "transition",
                "src": key,
                "dst": format!("n{succ}"),
                "outside": false,
            }));
        }
    }

    let entry_orig_addr = cfg
        .blocks
        .get(&cfg.entry_id)
        .map_or(cfg.entry_id, |b| b.orig_addr);

    let doc = json!({
        "format_version": 1,
        "addr_encoding": "raw",
        "tmp_type_sentinel": "tmp removed",
        "producer": {
            "tool": "aegis-arm64",
            "version": env!("CARGO_PKG_VERSION"),
            "platform": image.platform.as_str(),
            "arch": "AArch64",
        },
        "project": {
            "binary": image.path,
            "arch": "AArch64",
            "base_addr": image.base_addr.to_string(),
        },
        "function": {
            "addr": entry_orig_addr.to_string(),
            "name": func_name,
            "prototype": Value::Null,
            "calling_convention": "SimCCAArch64",
            "normalized": true,
            "returning": !ret_sites.is_empty(),
            "startpoint": format!("n{}", cfg.entry_id),
            "ret_sites": ret_sites,
        },
        "nodes": nodes,
        "callees": [],
        "edges": edges,
        "callsite_prototypes": [],
        "enc_addr_map": [],
    });

    let file = File::create(path)?;
    let mut gz = GzEncoder::new(file, Compression::default());
    let serialized = serde_json::to_vec(&doc).map_err(std::io::Error::other)?;
    gz.write_all(&serialized)?;
    gz.finish()?;
    Ok(())
}

pub fn to_idapython(
    cfg: &CfgGraph,
    _arena: &ExprArena,
    func_name: &str,
    start_addr: u64,
    resolved_branches: &[ResolvedBranch],
    folded_predicates: &[FoldedPredicate],
) -> String {
    let fname_lit = serde_json::to_string(func_name).unwrap_or_else(|_| "\"sub\"".to_string());
    let mut lines = Vec::new();
    lines.push("\"\"\"IDAPython deobfuscation applier generated by aegis-arm64.\"\"\"".to_string());
    lines.push("import struct".to_string());
    lines.push("from typing import Optional".to_string());
    lines.push(String::new());
    lines.push(format!("FUNC_NAME = {fname_lit}"));
    lines.push(format!("FUNC_START = {start_addr:#x}"));
    lines.push(format!("RECOVERED_BLOCKS = {}", cfg.blocks.len()));
    lines.push(
        "APPLY_PATCHES = False  # Opt-in only: flip to True to patch folded branches via ida_bytes.patch_bytes"
            .to_string(),
    );
    lines.push("ARM64_NOP = b\"\\x1f\\x20\\x03\\xd5\"".to_string());
    lines.push(String::new());

    lines.push("RESOLVED_BRANCHES = [".to_string());
    for rb in resolved_branches {
        let tgts = rb.targets.join(", ");
        lines.push(format!("    ({}, [{tgts}]),", rb.ins_addr));
    }
    lines.push("]".to_string());
    lines.push(String::new());

    lines.push("FOLDED_PREDICATES = [".to_string());
    for fp in folded_predicates {
        let tier_lit = serde_json::to_string(&fp.tier).unwrap_or_else(|_| "\"unknown\"".to_string());
        let pred_lit = serde_json::to_string(&fp.predicate).unwrap_or_else(|_| "\"\"".to_string());
        let taken_py = if fp.always_taken { "True" } else { "False" };
        lines.push(format!(
            "    ({}, {taken_py}, {}, {tier_lit}, {pred_lit}),",
            fp.ins_addr, fp.target_taken
        ));
    }
    lines.push("]".to_string());
    lines.push(String::new());

    lines.extend(
        [
            "def _encode_arm64_b(src_ea: int, dst_ea: int) -> Optional[bytes]:",
            "    delta = dst_ea - src_ea",
            "    if delta % 4 != 0 or delta < -0x08000000 or delta > 0x07FFFFFC:",
            "        return None",
            "    imm26 = (delta >> 2) & 0x03FFFFFF",
            "    return struct.pack(\"<I\", 0x14000000 | imm26)",
            "",
            "",
            "def apply() -> None:",
            "    import ida_bytes",
            "    import ida_funcs",
            "    import ida_xref",
            "    import idc",
            "",
            "    idc.set_cmt(FUNC_START, f\"[aegis-arm64] {FUNC_NAME}: {RECOVERED_BLOCKS} blocks\", 1)",
            "",
            "    for src_ea, targets in RESOLVED_BRANCHES:",
            "        for dst_ea in targets:",
            "            ida_xref.add_cref(src_ea, dst_ea, ida_xref.fl_JN)",
            "        tgt_str = \", \".join(hex(t) for t in targets)",
            "        idc.set_cmt(src_ea, f\"[aegis-arm64] BR targets -> {tgt_str}\", 0)",
            "",
            "    for ins_ea, always_taken, target_ea, tier, pred in FOLDED_PREDICATES:",
            "        status = \"always_taken\" if always_taken else \"never_taken\"",
            "        idc.set_cmt(ins_ea, f\"[aegis-arm64] folded ({tier}, {status} -> {hex(target_ea)}): {pred}\", 0)",
            "        if APPLY_PATCHES:",
            "            if always_taken:",
            "                enc = _encode_arm64_b(ins_ea, target_ea)",
            "                if enc is not None:",
            "                    ida_bytes.patch_bytes(ins_ea, enc)",
            "            else:",
            "                ida_bytes.patch_bytes(ins_ea, ARM64_NOP)",
            "            ida_funcs.reanalyze_function(FUNC_START)",
            "",
            "",
            "if __name__ == \"__main__\":",
            "    apply()",
        ]
        .into_iter()
        .map(str::to_string),
    );
    lines.join("\n") + "\n"
}
