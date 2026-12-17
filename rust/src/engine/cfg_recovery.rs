use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;

use serde::Serialize;

use crate::arm64::decode::decode_at;
use crate::arm64::lift::{eval_cond_expr, lift_instruction, BranchKind};
use crate::ir::export::{to_dot, to_mermaid, to_pseudocode};
use crate::ir::mba::simplify_expr;
use crate::ir::passes::{optimize_cfg, OptStats};
use crate::ir::{BasicBlock, BinOp, CfgGraph, Expr, ExprArena, ExprId, Reg, Stmt, Terminator};
use crate::loader::BinaryImage;

use super::state::{is_internal_stack, AbstractState};

#[derive(Debug, Clone)]
pub struct DeobfConfig {
    pub start_addr: u64,
    pub stop_addrs: HashSet<u64>,
    pub init_regs: Vec<(Reg, u64)>,
    pub vpc_reg: Option<Reg>,
    pub max_steps: usize,
    pub max_unroll: usize,
    pub max_blocks: usize,
    pub simplify_mba: bool,
    pub func_name: Option<String>,
}

impl Default for DeobfConfig {
    fn default() -> Self {
        Self {
            start_addr: 0,
            stop_addrs: HashSet::new(),
            init_regs: Vec::new(),
            vpc_reg: None,
            max_steps: 4000,
            max_unroll: 64,
            max_blocks: 512,
            simplify_mba: true,
            func_name: None,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DeobfReport {
    pub start_addr: String,
    pub func_name: String,
    pub platform: String,
    pub total_steps_executed: usize,
    pub blocks_recovered: usize,
    pub edges_recovered: usize,
    pub indirect_branches_resolved: usize,
    pub indirect_branches_unresolved: usize,
    pub opaque_predicates_folded: usize,
    pub optimization: OptStats,
    pub elapsed_ms: u128,
    pub pseudocode: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub graph: Option<String>,
}

pub struct DeobfOutcome {
    pub cfg: CfgGraph,
    pub arena: ExprArena,
    pub report: DeobfReport,
}

struct WorkItem {
    block_id: u64,
    pc: u64,
    state: AbstractState,
}

fn apply_branch_constraint(state: &mut AbstractState, arena: &mut ExprArena, cond: ExprId, taken: bool) {
    // Collapse any Select(cond, t, f) currently stored in registers or stack slots.
    for slot in state.regs.iter_mut() {
        if let Expr::Select(c, t, f) = arena.get(*slot).clone() {
            if c == cond {
                *slot = if taken { t } else { f };
            }
        }
    }
    match arena.get(cond).clone() {
        Expr::BinOp(BinOp::Eq, a, b) if taken => {
            if let (Expr::Reg(r), Expr::Const(_)) = (arena.get(a).clone(), arena.get(b).clone()) {
                state.set_reg(r, b);
            }
        }
        Expr::BinOp(BinOp::Ne, a, b) if !taken => {
            if let (Expr::Reg(r), Expr::Const(_)) = (arena.get(a).clone(), arena.get(b).clone()) {
                state.set_reg(r, b);
            }
        }
        _ => {}
    }
}

pub fn deobfuscate_function(
    image: &BinaryImage,
    cfg_opts: &DeobfConfig,
    export_format: Option<&str>,
) -> Result<DeobfOutcome, String> {
    let t0 = Instant::now();
    let mut arena = ExprArena::new();
    let init_state = AbstractState::new(&mut arena, &cfg_opts.init_regs);

    let func_name = cfg_opts
        .func_name
        .clone()
        .or_else(|| image.symbol_at(cfg_opts.start_addr).map(str::to_string))
        .unwrap_or_else(|| format!("sub_{:x}", cfg_opts.start_addr));

    let mut cfg = CfgGraph {
        entry_id: 0,
        blocks: Default::default(),
    };

    let mut next_block_id: u64 = 1;
    let mut visited: HashMap<(u64, u64), u64> = HashMap::new();
    let mut first_block_for_pc: HashMap<u64, u64> = HashMap::new();
    let mut pc_visits: HashMap<u64, usize> = HashMap::new();
    let mut queue = VecDeque::new();

    let init_hash = init_state.ctx_hash(&arena, cfg_opts.vpc_reg);
    visited.insert((cfg_opts.start_addr, init_hash), 0);
    first_block_for_pc.insert(cfg_opts.start_addr, 0);
    queue.push_back(WorkItem {
        block_id: 0,
        pc: cfg_opts.start_addr,
        state: init_state,
    });

    let mut total_steps = 0usize;
    let mut br_resolved = 0usize;
    let mut br_unresolved = 0usize;
    let mut opaque_folded = 0usize;

    let resolve_or_enqueue = |target_pc: u64,
                                  state: AbstractState,
                                  arena: &ExprArena,
                                  visited: &mut HashMap<(u64, u64), u64>,
                                  first_block_for_pc: &mut HashMap<u64, u64>,
                                  pc_visits: &mut HashMap<u64, usize>,
                                  next_block_id: &mut u64,
                                  queue: &mut VecDeque<WorkItem>|
     -> u64 {
        let h = state.ctx_hash(arena, cfg_opts.vpc_reg);
        if let Some(&existing) = visited.get(&(target_pc, h)) {
            return existing;
        }
        let visits = pc_visits.get(&target_pc).copied().unwrap_or(0);
        if visits >= cfg_opts.max_unroll || visited.len() >= cfg_opts.max_blocks {
            if let Some(&first_id) = first_block_for_pc.get(&target_pc) {
                return first_id;
            }
        }
        let bid = *next_block_id;
        *next_block_id += 1;
        visited.insert((target_pc, h), bid);
        first_block_for_pc.entry(target_pc).or_insert(bid);
        *pc_visits.entry(target_pc).or_insert(0) += 1;
        queue.push_back(WorkItem {
            block_id: bid,
            pc: target_pc,
            state,
        });
        bid
    };

    while let Some(item) = queue.pop_front() {
        let mut pc = item.pc;
        let mut state = item.state;
        let mut block = BasicBlock {
            id: item.block_id,
            orig_addr: pc,
            ins_addrs: Vec::new(),
            stmts: Vec::new(),
            term: Terminator::Unreachable,
        };

        let mut block_steps = 0usize;
        loop {
            if total_steps >= cfg_opts.max_steps || block_steps >= 512 {
                block.term = Terminator::Ret;
                break;
            }
            if cfg_opts.stop_addrs.contains(&pc) && !block.ins_addrs.is_empty() {
                let next_id = resolve_or_enqueue(
                    pc,
                    state,
                    &arena,
                    &mut visited,
                    &mut first_block_for_pc,
                    &mut pc_visits,
                    &mut next_block_id,
                    &mut queue,
                );
                block.term = Terminator::Jump(next_id);
                break;
            }
            if cfg_opts.stop_addrs.contains(&pc) && block.ins_addrs.is_empty() {
                block.term = Terminator::Ret;
                break;
            }

            let Some(inst) = decode_at(image, pc) else {
                block.stmts.push(Stmt::Comment(format!("decode failed @ {pc:#x}")));
                block.term = Terminator::Unreachable;
                break;
            };
            block.ins_addrs.push(pc);
            total_steps += 1;
            block_steps += 1;

            let lifted = lift_instruction(pc, &inst, &mut arena);
            for stmt in &lifted.stmts {
                match stmt {
                    Stmt::AssignReg { reg, val, .. } => {
                        let ev = state.eval_expr(*val, &mut arena, image, cfg_opts.simplify_mba);
                        state.set_reg(*reg, ev);
                    }
                    Stmt::AssignTemp { temp, val } => {
                        let ev = state.eval_expr(*val, &mut arena, image, cfg_opts.simplify_mba);
                        block.stmts.push(Stmt::AssignTemp { temp: *temp, val: ev });
                    }
                    Stmt::Store { addr, val, bytes } => {
                        let ea = state.eval_expr(*addr, &mut arena, image, cfg_opts.simplify_mba);
                        let ev = state.eval_expr(*val, &mut arena, image, cfg_opts.simplify_mba);
                        let internal_stack = state.write_mem(ea, ev, *bytes, &arena);
                        if !internal_stack {
                            block.stmts.push(Stmt::Store {
                                addr: ea,
                                val: ev,
                                bytes: *bytes,
                            });
                        }
                    }
                    Stmt::Call { .. } | Stmt::Comment(_) => {
                        block.stmts.push(stmt.clone());
                    }
                }
            }

            if let Some(ref fu) = lifted.flag_update {
                let evaluated_fu = state.eval_flag_update(fu, &mut arena, image, cfg_opts.simplify_mba);
                state.flags = Some(evaluated_fu);
            }

            match lifted.branch {
                BranchKind::Fallthrough => {
                    pc = pc.wrapping_add(4);
                }
                BranchKind::Jump(target) => {
                    // Follow direct jump inline inside block unless revisiting a previously materialized block.
                    let h = state.ctx_hash(&arena, cfg_opts.vpc_reg);
                    if let Some(&existing) = visited.get(&(target, h)) {
                        block.term = Terminator::Jump(existing);
                        break;
                    }
                    let visits = pc_visits.get(&target).copied().unwrap_or(0);
                    if visits >= cfg_opts.max_unroll {
                        let next_id = resolve_or_enqueue(
                            target,
                            state,
                            &arena,
                            &mut visited,
                            &mut first_block_for_pc,
                            &mut pc_visits,
                            &mut next_block_id,
                            &mut queue,
                        );
                        block.term = Terminator::Jump(next_id);
                        break;
                    }
                    *pc_visits.entry(target).or_insert(0) += 1;
                    pc = target;
                }
                BranchKind::Cond { cond_code, target } => {
                    let cond_raw = if let Some(ref fl) = state.flags {
                        eval_cond_expr(&mut arena, cond_code, fl)
                    } else {
                        arena.unknown(format!("cc_{cond_code}"))
                    };
                    let cond_simp = if cfg_opts.simplify_mba {
                        simplify_expr(&mut arena, cond_raw)
                    } else {
                        cond_raw
                    };
                    if let Expr::Const(c) = arena.get(cond_simp) {
                        opaque_folded += 1;
                        let next_pc = if *c != 0 { target } else { pc.wrapping_add(4) };
                        let h = state.ctx_hash(&arena, cfg_opts.vpc_reg);
                        if let Some(&existing) = visited.get(&(next_pc, h)) {
                            block.term = Terminator::Jump(existing);
                            break;
                        }
                        *pc_visits.entry(next_pc).or_insert(0) += 1;
                        pc = next_pc;
                        continue;
                    }
                    let mut true_state = state.clone();
                    let mut false_state = state;
                    apply_branch_constraint(&mut true_state, &mut arena, cond_simp, true);
                    apply_branch_constraint(&mut false_state, &mut arena, cond_simp, false);
                    let t_id = resolve_or_enqueue(
                        target,
                        true_state,
                        &arena,
                        &mut visited,
                        &mut first_block_for_pc,
                        &mut pc_visits,
                        &mut next_block_id,
                        &mut queue,
                    );
                    let f_id = resolve_or_enqueue(
                        pc.wrapping_add(4),
                        false_state,
                        &arena,
                        &mut visited,
                        &mut first_block_for_pc,
                        &mut pc_visits,
                        &mut next_block_id,
                        &mut queue,
                    );
                    block.term = Terminator::CondBranch {
                        cond: cond_simp,
                        true_target: t_id,
                        false_target: f_id,
                    };
                    break;
                }
                BranchKind::ExprCond { cond_expr, target } => {
                    let eval_cond = state.eval_expr(cond_expr, &mut arena, image, cfg_opts.simplify_mba);
                    if let Expr::Const(c) = arena.get(eval_cond) {
                        opaque_folded += 1;
                        let next_pc = if *c != 0 { target } else { pc.wrapping_add(4) };
                        let h = state.ctx_hash(&arena, cfg_opts.vpc_reg);
                        if let Some(&existing) = visited.get(&(next_pc, h)) {
                            block.term = Terminator::Jump(existing);
                            break;
                        }
                        *pc_visits.entry(next_pc).or_insert(0) += 1;
                        pc = next_pc;
                        continue;
                    }

                    let mut true_state = state.clone();
                    let mut false_state = state;
                    apply_branch_constraint(&mut true_state, &mut arena, eval_cond, true);
                    apply_branch_constraint(&mut false_state, &mut arena, eval_cond, false);
                    let t_id = resolve_or_enqueue(
                        target,
                        true_state,
                        &arena,
                        &mut visited,
                        &mut first_block_for_pc,
                        &mut pc_visits,
                        &mut next_block_id,
                        &mut queue,
                    );
                    let f_id = resolve_or_enqueue(
                        pc.wrapping_add(4),
                        false_state,
                        &arena,
                        &mut visited,
                        &mut first_block_for_pc,
                        &mut pc_visits,
                        &mut next_block_id,
                        &mut queue,
                    );
                    block.term = Terminator::CondBranch {
                        cond: eval_cond,
                        true_target: t_id,
                        false_target: f_id,
                    };
                    break;
                }
                BranchKind::Indirect(tgt_expr) => {
                    let tgt = state.eval_expr(tgt_expr, &mut arena, image, cfg_opts.simplify_mba);
                    match arena.get(tgt).clone() {
                        Expr::Const(target_va) => {
                            br_resolved += 1;
                            let h = state.ctx_hash(&arena, cfg_opts.vpc_reg);
                            if let Some(&existing) = visited.get(&(target_va, h)) {
                                block.term = Terminator::Jump(existing);
                                break;
                            }
                            let visits = pc_visits.get(&target_va).copied().unwrap_or(0);
                            if visits >= cfg_opts.max_unroll {
                                let next_id = resolve_or_enqueue(
                                    target_va,
                                    state,
                                    &arena,
                                    &mut visited,
                                    &mut first_block_for_pc,
                                    &mut pc_visits,
                                    &mut next_block_id,
                                    &mut queue,
                                );
                                block.term = Terminator::Jump(next_id);
                                break;
                            }
                            *pc_visits.entry(target_va).or_insert(0) += 1;
                            pc = target_va;
                        }
                        Expr::Select(cond, t_expr, f_expr) => {
                            if let (Expr::Const(t1), Expr::Const(t2)) =
                                (arena.get(t_expr).clone(), arena.get(f_expr).clone())
                            {
                                br_resolved += 1;
                                let s_t = state.clone();
                                let t_id = resolve_or_enqueue(
                                    t1,
                                    s_t,
                                    &arena,
                                    &mut visited,
                                    &mut first_block_for_pc,
                                    &mut pc_visits,
                                    &mut next_block_id,
                                    &mut queue,
                                );
                                let f_id = resolve_or_enqueue(
                                    t2,
                                    state,
                                    &arena,
                                    &mut visited,
                                    &mut first_block_for_pc,
                                    &mut pc_visits,
                                    &mut next_block_id,
                                    &mut queue,
                                );
                                block.term = Terminator::CondBranch {
                                    cond,
                                    true_target: t_id,
                                    false_target: f_id,
                                };
                                break;
                            }
                            br_unresolved += 1;
                            block.term = Terminator::IndirectBranch {
                                target: tgt,
                                resolved_targets: Vec::new(),
                            };
                            break;
                        }
                        _ => {
                            br_unresolved += 1;
                            block.term = Terminator::IndirectBranch {
                                target: tgt,
                                resolved_targets: Vec::new(),
                            };
                            break;
                        }
                    }
                }
                BranchKind::Call { target } => {
                    for arg_idx in 0..8u8 {
                        let r = Reg::X(arg_idx);
                        let cur = state.get_reg(r, &mut arena);
                        let entry_reg = arena.reg(r);
                        if cur != entry_reg {
                            block.stmts.push(Stmt::AssignReg {
                                reg: r,
                                val: cur,
                                width: 64,
                            });
                        }
                    }
                    let sym = image.symbol_at(target).map(str::to_string);
                    let tgt_const = arena.const_u64(target);
                    block.stmts.push(Stmt::Call {
                        target: tgt_const,
                        symbol: sym,
                        ins_addr: pc,
                    });
                    let ret_val = arena.unknown(format!("call_ret_{pc:#x}"));
                    state.set_reg(Reg::X(0), ret_val);
                    let lr_val = arena.const_u64(pc.wrapping_add(4));
                    state.set_reg(Reg::X(30), lr_val);
                    pc = pc.wrapping_add(4);
                }
                BranchKind::IndirectCall(tgt_expr) => {
                    for arg_idx in 0..8u8 {
                        let r = Reg::X(arg_idx);
                        let cur = state.get_reg(r, &mut arena);
                        let entry_reg = arena.reg(r);
                        if cur != entry_reg {
                            block.stmts.push(Stmt::AssignReg {
                                reg: r,
                                val: cur,
                                width: 64,
                            });
                        }
                    }
                    let tgt = state.eval_expr(tgt_expr, &mut arena, image, cfg_opts.simplify_mba);
                    let sym = if let Expr::Const(va) = arena.get(tgt) {
                        image.symbol_at(*va).map(str::to_string)
                    } else {
                        None
                    };
                    block.stmts.push(Stmt::Call {
                        target: tgt,
                        symbol: sym,
                        ins_addr: pc,
                    });
                    let ret_val = arena.unknown(format!("icall_ret_{pc:#x}"));
                    state.set_reg(Reg::X(0), ret_val);
                    let lr_val = arena.const_u64(pc.wrapping_add(4));
                    state.set_reg(Reg::X(30), lr_val);
                    pc = pc.wrapping_add(4);
                }
                BranchKind::Ret => {
                    let x0_expr = state.get_reg(Reg::X(0), &mut arena);
                    if x0_expr != arena.reg(Reg::X(0)) {
                        block.stmts.push(Stmt::AssignReg {
                            reg: Reg::X(0),
                            val: x0_expr,
                            width: 64,
                        });
                    }
                    block.term = Terminator::Ret;
                    break;
                }
            }
        }

        cfg.blocks.insert(block.id, block);
    }

    let opt = optimize_cfg(&mut cfg, &mut arena, &[Reg::X(0)], cfg_opts.simplify_mba, false);
    let pseudocode = to_pseudocode(&cfg, &arena, &func_name);
    let graph = match export_format {
        Some("mermaid") => Some(to_mermaid(&cfg, &arena)),
        Some("dot") => Some(to_dot(&cfg, &arena)),
        Some(other) => return Err(format!("Unsupported export format {other:?}")),
        None => None,
    };

    let report = DeobfReport {
        start_addr: format!("{:#x}", cfg_opts.start_addr),
        func_name,
        platform: image.platform.as_str().to_string(),
        total_steps_executed: total_steps,
        blocks_recovered: cfg.blocks.len(),
        edges_recovered: cfg.edge_count(),
        indirect_branches_resolved: br_resolved,
        indirect_branches_unresolved: br_unresolved,
        opaque_predicates_folded: opaque_folded,
        optimization: opt,
        elapsed_ms: t0.elapsed().as_millis(),
        pseudocode,
        graph,
    };

    let _ = is_internal_stack(0);
    Ok(DeobfOutcome { cfg, arena, report })
}
