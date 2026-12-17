use std::borrow::Cow;
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;

use serde::Serialize;
use yaxpeax_arm::armv8::a64::{Opcode, Operand};

use crate::arm64::decode::decode_at;
use crate::arm64::lift::{eval_cond_expr, lift_instruction, BranchKind};
use crate::ir::export::{to_dot, to_idapython, to_mermaid, to_pseudocode};
use crate::ir::mba::simplify_expr;
use crate::ir::passes::{optimize_cfg_full, OptStats};
use crate::ir::smt::{prove_predicate, PredicateVerdict};
use crate::ir::structurer::to_structured_c;
use crate::ir::{BasicBlock, BinOp, CfgGraph, Expr, ExprArena, ExprId, Reg, Stmt, Terminator, UnOp};
use crate::loader::BinaryImage;

use super::state::{is_internal_stack, AbstractState, CallFrame};

#[derive(Debug, Clone)]
pub struct DeobfConfig {
    pub start_addr: u64,
    pub stop_addrs: HashSet<u64>,
    pub init_regs: Vec<(Reg, u64)>,
    pub vpc_reg: Option<Reg>,
    pub vsp_reg: Option<Reg>,
    pub vpc_mem_loc: Option<(Reg, i64)>,
    pub auto_vpc_finder: bool,
    pub unroll_same_vpc_loop: bool,
    pub remove_semantically_same_branch: bool,
    pub split_select_vpc: bool,
    pub bytecode_regions: Vec<(u64, u64)>,
    pub min_entropy: f64,
    pub structured_c: bool,
    pub max_steps: usize,
    pub max_unroll: usize,
    pub max_blocks: usize,
    pub simplify_mba: bool,
    pub inline_depth: usize,
    pub max_inline_insns: usize,
    pub use_smt: bool,
    pub func_name: Option<String>,
}

impl Default for DeobfConfig {
    fn default() -> Self {
        Self {
            start_addr: 0,
            stop_addrs: HashSet::new(),
            init_regs: Vec::new(),
            vpc_reg: None,
            vsp_reg: None,
            vpc_mem_loc: None,
            auto_vpc_finder: true,
            unroll_same_vpc_loop: false,
            remove_semantically_same_branch: true,
            split_select_vpc: true,
            bytecode_regions: Vec::new(),
            min_entropy: 5.0,
            structured_c: true,
            max_steps: 4000,
            max_unroll: 64,
            max_blocks: 512,
            simplify_mba: true,
            inline_depth: 2,
            max_inline_insns: 64,
            use_smt: true,
            func_name: None,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ResolvedBranch {
    pub ins_addr: String,
    pub targets: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct FoldedPredicate {
    pub ins_addr: String,
    pub always_taken: bool,
    pub target_taken: String,
    pub tier: String,
    pub predicate: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct DeobfReport {
    pub start_addr: String,
    pub func_name: String,
    pub platform: String,
    pub detected_vpc: Option<String>,
    pub total_steps_executed: usize,
    pub blocks_recovered: usize,
    pub edges_recovered: usize,
    pub indirect_branches_resolved: usize,
    pub indirect_branches_unresolved: usize,
    pub switch_tables_recovered: usize,
    pub opaque_predicates_folded: usize,
    pub inlined_calls: usize,
    pub resolved_branches: Vec<ResolvedBranch>,
    pub folded_predicates: Vec<FoldedPredicate>,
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

fn unwrap_zext_reg(arena: &ExprArena, id: ExprId) -> Option<Reg> {
    match arena.get(id) {
        Expr::Reg(r) => Some(*r),
        Expr::UnOp(UnOp::ZExt32 | UnOp::ZExt16 | UnOp::ZExt8, inner) => {
            if let Expr::Reg(r) = arena.get(*inner) {
                Some(*r)
            } else {
                None
            }
        }
        Expr::BinOp(BinOp::And, a, b) => match (arena.get(*a), arena.get(*b)) {
            (Expr::Reg(r), Expr::Const(_)) | (Expr::Const(_), Expr::Reg(r)) => Some(*r),
            _ => None,
        },
        _ => None,
    }
}

fn record_ubound_from_cmp(
    state: &mut AbstractState,
    arena: &ExprArena,
    cond: ExprId,
    taken: bool,
) {
    let mut inner = cond;
    let mut eff_taken = taken;
    if let Expr::BinOp(BinOp::Xor, a, b) = arena.get(cond) {
        if matches!(arena.get(*b), Expr::Const(1)) {
            inner = *a;
            eff_taken = !taken;
        } else if matches!(arena.get(*a), Expr::Const(1)) {
            inner = *b;
            eff_taken = !taken;
        }
    }
    match (arena.get(inner), eff_taken) {
        (Expr::BinOp(BinOp::Ule, a, b), true) => {
            if let (Some(r), Expr::Const(c)) = (unwrap_zext_reg(arena, *a), arena.get(*b)) {
                if *c <= 4096 {
                    state.reg_ubounds.insert(r, *c);
                }
            }
        }
        (Expr::BinOp(BinOp::Ult, a, b), true) => {
            if let (Some(r), Expr::Const(c)) = (unwrap_zext_reg(arena, *a), arena.get(*b)) {
                if *c > 0 && *c <= 4096 {
                    state.reg_ubounds.insert(r, c - 1);
                }
            }
        }
        _ => {}
    }
}

fn apply_branch_constraint(
    state: &mut AbstractState,
    arena: &mut ExprArena,
    cond: ExprId,
    taken: bool,
) {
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
    record_ubound_from_cmp(state, arena, cond, taken);
}

fn can_inline_call(
    image: &BinaryImage,
    target_va: u64,
    state: &AbstractState,
    cfg_opts: &DeobfConfig,
) -> bool {
    if cfg_opts.inline_depth == 0 || state.call_stack.len() >= cfg_opts.inline_depth {
        return false;
    }
    if state.call_stack.iter().any(|f| f.callee_addr == target_va) {
        return false;
    }
    if !image.is_executable(target_va) || image.read_u32(target_va).is_none() {
        return false;
    }
    if image
        .symbols
        .iter()
        .any(|s| s.vaddr == target_va && s.is_import)
    {
        return false;
    }
    if image.sections.iter().any(|sec| {
        (sec.name == ".plt" || sec.name.contains("stubs"))
            && target_va >= sec.vaddr
            && target_va < sec.vaddr.saturating_add(sec.size)
    }) {
        return false;
    }
    true
}

fn detect_vpc(
    image: &BinaryImage,
    start_addr: u64,
    explicit_vsp: Option<Reg>,
) -> (Option<Reg>, Option<(Reg, i64)>) {
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    queue.push_back(start_addr);

    let mut has_br = false;
    let mut reg_scores: HashMap<u16, usize> = HashMap::new();
    let mut mem_loads: HashMap<(u16, i32), usize> = HashMap::new();
    let mut mem_stores: HashMap<(u16, i32), usize> = HashMap::new();
    let mut steps = 0usize;

    while let Some(pc) = queue.pop_front() {
        if steps >= 512 || !visited.insert(pc) {
            continue;
        }
        let Some(inst) = decode_at(image, pc) else {
            continue;
        };
        steps += 1;
        let ops = &inst.operands;
        match inst.opcode {
            Opcode::BR => {
                has_br = true;
            }
            Opcode::LDRB | Opcode::LDRH | Opcode::LDR | Opcode::LDRSW => {
                match ops[1] {
                    Operand::RegPostIndex(rn, imm) if imm > 0 && rn < 31 => {
                        if Some(Reg::X(rn as u8)) != explicit_vsp && rn != 0 && rn != 30 {
                            *reg_scores.entry(rn).or_insert(0) += 4;
                        }
                    }
                    Operand::RegPreIndex(rn, off, false) if rn < 31 => {
                        if Some(Reg::X(rn as u8)) != explicit_vsp {
                            *mem_loads.entry((rn, off)).or_insert(0) += 1;
                        }
                    }
                    _ => {}
                }
            }
            Opcode::STR | Opcode::STUR => {
                if let Operand::RegPreIndex(rn, off, false) = ops[1] {
                    if rn < 31 && Some(Reg::X(rn as u8)) != explicit_vsp {
                        *mem_stores.entry((rn, off)).or_insert(0) += 1;
                    }
                }
            }
            Opcode::ADD => {
                if let (
                    Operand::Register(_, rd),
                    Operand::Register(_, rn),
                    Operand::Immediate(imm),
                ) = (ops[0], ops[1], ops[2])
                {
                    if rd == rn && rd < 31 && rd != 0 && rd != 30 && (1..=16).contains(&imm) {
                        if Some(Reg::X(rd as u8)) != explicit_vsp {
                            *reg_scores.entry(rd).or_insert(0) += 2;
                        }
                    }
                }
            }
            Opcode::B => {
                if let Operand::PCOffset(off) = ops[0] {
                    queue.push_back(pc.wrapping_add_signed(off));
                }
                continue;
            }
            Opcode::Bcc(_) | Opcode::BCcc(_) => {
                if let Operand::PCOffset(off) = ops[0] {
                    queue.push_back(pc.wrapping_add_signed(off));
                }
            }
            Opcode::CBZ | Opcode::CBNZ => {
                if let Operand::PCOffset(off) = ops[1] {
                    queue.push_back(pc.wrapping_add_signed(off));
                }
            }
            Opcode::TBZ | Opcode::TBNZ => {
                if let Operand::PCOffset(off) = ops[2] {
                    queue.push_back(pc.wrapping_add_signed(off));
                }
            }
            Opcode::RET => continue,
            _ => {}
        }
        queue.push_back(pc.wrapping_add(4));
    }

    if !has_br {
        return (None, None);
    }

    let best_reg = reg_scores
        .into_iter()
        .filter(|&(_, sc)| sc >= 4)
        .max_by_key(|&(_, sc)| sc)
        .map(|(rn, _)| Reg::X(rn as u8));
    if best_reg.is_some() {
        return (best_reg, None);
    }

    let mut best_mem: Option<((u16, i32), usize)> = None;
    for (slot, sc_l) in mem_loads {
        if let Some(&sc_s) = mem_stores.get(&slot) {
            let total = sc_l + sc_s;
            if best_mem.map_or(true, |(_, bs)| total > bs) {
                best_mem = Some((slot, total));
            }
        }
    }
    if let Some(((rn, off), _)) = best_mem {
        return (None, Some((Reg::X(rn as u8), i64::from(off))));
    }
    (None, None)
}

fn try_recover_switch_table(
    tgt: ExprId,
    state: &AbstractState,
    arena: &mut ExprArena,
    image: &BinaryImage,
    simplify_mba: bool,
) -> Option<(ExprId, Reg, Vec<(u64, u64)>)> {
    let gpr_mask = arena.collect_regs(tgt) & ((1u128 << 31) - 1);
    if gpr_mask.count_ones() != 1 {
        return None;
    }
    let r_idx = gpr_mask.trailing_zeros() as u8;
    let idx_reg = Reg::X(r_idx);
    let idx_expr = state.get_reg(idx_reg, arena);
    if !matches!(arena.get(idx_expr), Expr::Reg(_)) {
        return None;
    }

    let explicit_ub = state.reg_ubounds.get(&idx_reg).copied();
    let max_probe = explicit_ub.unwrap_or(127).min(255);
    let mut cases = Vec::new();
    for k in 0..=max_probe {
        let mut probe_state = state.clone();
        let kc = arena.const_u64(k);
        probe_state.set_reg(idx_reg, kc);
        let eval_t = probe_state.eval_expr(tgt, arena, image, simplify_mba);
        if let Expr::Const(target_va) = arena.get(eval_t) {
            if image.is_executable(*target_va) && image.read_u32(*target_va).is_some() {
                cases.push((k, *target_va));
                continue;
            }
        }
        break;
    }

    let min_needed = if explicit_ub.is_some() { 1 } else { 2 };
    if cases.len() >= min_needed {
        Some((idx_expr, idx_reg, cases))
    } else {
        None
    }
}

pub fn deobfuscate_function(
    image: &BinaryImage,
    cfg_opts: &DeobfConfig,
    export_format: Option<&str>,
) -> Result<DeobfOutcome, String> {
    let t0 = Instant::now();

    let needs_ro_mark = !cfg_opts.bytecode_regions.is_empty()
        || image
            .sections
            .iter()
            .any(|s| !s.executable && s.size > 0 && s.entropy >= cfg_opts.min_entropy);
    let cow_img: Cow<'_, BinaryImage> = if needs_ro_mark {
        let mut cloned = image.clone();
        cloned.mark_bytecode_regions(cfg_opts.min_entropy, &cfg_opts.bytecode_regions);
        Cow::Owned(cloned)
    } else {
        Cow::Borrowed(image)
    };
    let eff_image: &BinaryImage = cow_img.as_ref();

    let (eff_vpc_reg, eff_vpc_mem, detected_vpc) =
        if cfg_opts.vpc_reg.is_some() || cfg_opts.vpc_mem_loc.is_some() {
            let desc = cfg_opts
                .vpc_reg
                .map(|r| r.to_string())
                .or_else(|| cfg_opts.vpc_mem_loc.map(|(r, off)| format!("[{r}{off:+}]")));
            (cfg_opts.vpc_reg, cfg_opts.vpc_mem_loc, desc)
        } else if cfg_opts.auto_vpc_finder {
            let (auto_r, auto_m) = detect_vpc(eff_image, cfg_opts.start_addr, cfg_opts.vsp_reg);
            let desc = auto_r
                .map(|r| format!("auto:{r}"))
                .or_else(|| auto_m.map(|(r, off)| format!("auto:[{r}{off:+}]")));
            (auto_r, auto_m, desc)
        } else {
            (None, None, None)
        };

    let mut arena = ExprArena::new();
    let init_state = AbstractState::new_with_vm(&mut arena, &cfg_opts.init_regs, cfg_opts.vsp_reg, eff_vpc_mem);

    let func_name = cfg_opts
        .func_name
        .clone()
        .or_else(|| eff_image.symbol_at(cfg_opts.start_addr).map(str::to_string))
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

    let init_hash = init_state.ctx_hash(&arena, eff_vpc_reg);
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
    let mut switch_tables_recovered = 0usize;
    let mut opaque_folded = 0usize;
    let mut inlined_calls = 0usize;
    let mut resolved_branches: Vec<ResolvedBranch> = Vec::new();
    let mut folded_predicates: Vec<FoldedPredicate> = Vec::new();

    let resolve_or_enqueue = |target_pc: u64,
                                  state: AbstractState,
                                  arena: &ExprArena,
                                  visited: &mut HashMap<(u64, u64), u64>,
                                  first_block_for_pc: &mut HashMap<u64, u64>,
                                  pc_visits: &mut HashMap<u64, usize>,
                                  next_block_id: &mut u64,
                                  queue: &mut VecDeque<WorkItem>|
     -> u64 {
        let h = state.ctx_hash(arena, eff_vpc_reg);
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
        let mut in_block_vpc_states: HashMap<(u64, u64), AbstractState> = HashMap::new();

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

            if (eff_vpc_reg.is_some() || eff_vpc_mem.is_some()) && !cfg_opts.unroll_same_vpc_loop {
                if let Some(vpc_val) = state.current_vpc_value(&arena, eff_vpc_reg) {
                    in_block_vpc_states
                        .entry((pc, vpc_val))
                        .or_insert_with(|| state.clone());
                }
            }

            let Some(inst) = decode_at(eff_image, pc) else {
                block.stmts.push(Stmt::Comment(format!("decode failed @ {pc:#x}")));
                block.term = Terminator::Unreachable;
                break;
            };
            block.ins_addrs.push(pc);
            total_steps += 1;
            block_steps += 1;
            if let Some(top) = state.call_stack.last_mut() {
                top.insns_executed += 1;
                if top.insns_executed > cfg_opts.max_inline_insns {
                    let frame = state.call_stack.pop().unwrap();
                    let sym = eff_image.symbol_at(frame.callee_addr).map(str::to_string);
                    let tgt_const = arena.const_u64(frame.callee_addr);
                    block.stmts.push(Stmt::Comment(format!(
                        "inline budget reached ({}) for {:#x}, resuming @ {:#x}",
                        cfg_opts.max_inline_insns, frame.callee_addr, frame.ret_addr
                    )));
                    block.stmts.push(Stmt::Call {
                        target: tgt_const,
                        symbol: sym,
                        ins_addr: pc,
                    });
                    let ret_val = arena.unknown(format!("inline_limit_ret_{:#x}", frame.callee_addr));
                    state.set_reg(Reg::X(0), ret_val);
                    pc = frame.ret_addr;
                    continue;
                }
            }

            let lifted = lift_instruction(pc, &inst, &mut arena);
            for stmt in &lifted.stmts {
                match stmt {
                    Stmt::AssignReg { reg, val, .. } => {
                        let ev = state.eval_expr(*val, &mut arena, eff_image, cfg_opts.simplify_mba);
                        state.set_reg(*reg, ev);
                    }
                    Stmt::AssignTemp { temp, val } => {
                        let ev = state.eval_expr(*val, &mut arena, eff_image, cfg_opts.simplify_mba);
                        block.stmts.push(Stmt::AssignTemp { temp: *temp, val: ev });
                    }
                    Stmt::Store { addr, val, bytes } => {
                        let ea = state.eval_expr(*addr, &mut arena, eff_image, cfg_opts.simplify_mba);
                        let ev = state.eval_expr(*val, &mut arena, eff_image, cfg_opts.simplify_mba);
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
                let evaluated_fu = state.eval_flag_update(fu, &mut arena, eff_image, cfg_opts.simplify_mba);
                state.flags = Some(evaluated_fu);
            }

            // Split Select-on-VPC early when a conditional select modifies the tracked VPC register.
            if cfg_opts.split_select_vpc {
                if let (Some(vpc_r), BranchKind::Fallthrough) = (eff_vpc_reg, &lifted.branch) {
                    let cur_vpc = state.get_reg(vpc_r, &mut arena);
                    if let Expr::Select(cond, t_val, f_val) = arena.get(cur_vpc).clone() {
                        if matches!(arena.get(t_val), Expr::Const(_))
                            && matches!(arena.get(f_val), Expr::Const(_))
                        {
                            let fall_pc = pc.wrapping_add(4);
                            let mut t_state = state.clone();
                            t_state.set_reg(vpc_r, t_val);
                            apply_branch_constraint(&mut t_state, &mut arena, cond, true);
                            let mut f_state = state;
                            f_state.set_reg(vpc_r, f_val);
                            apply_branch_constraint(&mut f_state, &mut arena, cond, false);
                            let t_id = resolve_or_enqueue(
                                fall_pc,
                                t_state,
                                &arena,
                                &mut visited,
                                &mut first_block_for_pc,
                                &mut pc_visits,
                                &mut next_block_id,
                                &mut queue,
                            );
                            let f_id = resolve_or_enqueue(
                                fall_pc,
                                f_state,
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
                    }
                }
            }

            match lifted.branch {
                BranchKind::Fallthrough => {
                    pc = pc.wrapping_add(4);
                }
                BranchKind::Jump(target) => {
                    let h = state.ctx_hash(&arena, eff_vpc_reg);
                    if let Some(&existing) = visited.get(&(target, h)) {
                        block.term = Terminator::Jump(existing);
                        break;
                    }
                    // VPC-sensitive loop widening: split backwards jumps at identical (pc, vpc_val).
                    if target <= pc && !cfg_opts.unroll_same_vpc_loop && (eff_vpc_reg.is_some() || eff_vpc_mem.is_some()) {
                        if let Some(vpc_val) = state.current_vpc_value(&arena, eff_vpc_reg) {
                            if let Some(first_s) = in_block_vpc_states.get(&(target, vpc_val)).cloned() {
                                let mut widened = state;
                                for r_idx in 0..31u8 {
                                    let reg = Reg::X(r_idx);
                                    if Some(reg) == eff_vpc_reg || Some(reg) == cfg_opts.vsp_reg {
                                        continue;
                                    }
                                    if widened.regs[r_idx as usize] != first_s.regs[r_idx as usize] {
                                        let init_val = first_s.regs[r_idx as usize];
                                        let sym_r = arena.reg(reg);
                                        if init_val != sym_r {
                                            block.stmts.push(Stmt::AssignReg {
                                                reg,
                                                val: init_val,
                                                width: 64,
                                            });
                                        }
                                        widened.regs[r_idx as usize] = sym_r;
                                    }
                                }
                                let next_id = resolve_or_enqueue(
                                    target,
                                    widened,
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
                        }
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
                    let folded_decision = if let Expr::Const(c) = arena.get(cond_simp) {
                        Some((*c != 0, "const_fold".to_string(), arena.format_expr(cond_simp)))
                    } else if cfg_opts.use_smt {
                        let res = prove_predicate(&arena, cond_simp);
                        match res.verdict {
                            PredicateVerdict::AlwaysTrue => {
                                Some((true, format!("smt:{}", res.tier), res.predicate))
                            }
                            PredicateVerdict::AlwaysFalse => {
                                Some((false, format!("smt:{}", res.tier), res.predicate))
                            }
                            PredicateVerdict::Unknown => None,
                        }
                    } else {
                        None
                    };
                    if let Some((always_taken, tier, pred)) = folded_decision {
                        opaque_folded += 1;
                        let next_pc = if always_taken { target } else { pc.wrapping_add(4) };
                        folded_predicates.push(FoldedPredicate {
                            ins_addr: format!("{pc:#x}"),
                            always_taken,
                            target_taken: format!("{next_pc:#x}"),
                            tier,
                            predicate: pred,
                        });
                        let h = state.ctx_hash(&arena, eff_vpc_reg);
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
                    let eval_cond = state.eval_expr(cond_expr, &mut arena, eff_image, cfg_opts.simplify_mba);
                    let folded_decision = if let Expr::Const(c) = arena.get(eval_cond) {
                        Some((*c != 0, "const_fold".to_string(), arena.format_expr(eval_cond)))
                    } else if cfg_opts.use_smt {
                        let res = prove_predicate(&arena, eval_cond);
                        match res.verdict {
                            PredicateVerdict::AlwaysTrue => {
                                Some((true, format!("smt:{}", res.tier), res.predicate))
                            }
                            PredicateVerdict::AlwaysFalse => {
                                Some((false, format!("smt:{}", res.tier), res.predicate))
                            }
                            PredicateVerdict::Unknown => None,
                        }
                    } else {
                        None
                    };
                    if let Some((always_taken, tier, pred)) = folded_decision {
                        opaque_folded += 1;
                        let next_pc = if always_taken { target } else { pc.wrapping_add(4) };
                        folded_predicates.push(FoldedPredicate {
                            ins_addr: format!("{pc:#x}"),
                            always_taken,
                            target_taken: format!("{next_pc:#x}"),
                            tier,
                            predicate: pred,
                        });
                        let h = state.ctx_hash(&arena, eff_vpc_reg);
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
                    let tgt = state.eval_expr(tgt_expr, &mut arena, eff_image, cfg_opts.simplify_mba);
                    match arena.get(tgt).clone() {
                        Expr::Const(target_va) => {
                            br_resolved += 1;
                            resolved_branches.push(ResolvedBranch {
                                ins_addr: format!("{pc:#x}"),
                                targets: vec![format!("{target_va:#x}")],
                            });
                            let h = state.ctx_hash(&arena, eff_vpc_reg);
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
                                resolved_branches.push(ResolvedBranch {
                                    ins_addr: format!("{pc:#x}"),
                                    targets: vec![format!("{t1:#x}"), format!("{t2:#x}")],
                                });
                                let mut s_t = state.clone();
                                let mut s_f = state;
                                apply_branch_constraint(&mut s_t, &mut arena, cond, true);
                                apply_branch_constraint(&mut s_f, &mut arena, cond, false);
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
                                    s_f,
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
                            if let Some((idx_expr, idx_reg, cases)) = try_recover_switch_table(
                                tgt,
                                &state,
                                &mut arena,
                                eff_image,
                                cfg_opts.simplify_mba,
                            ) {
                                br_resolved += 1;
                                switch_tables_recovered += 1;
                                let mut uniq_hex = Vec::new();
                                let mut seen_hex = HashSet::new();
                                let mut switch_cases = Vec::with_capacity(cases.len());
                                for (case_val, tgt_va) in cases {
                                    if seen_hex.insert(tgt_va) {
                                        uniq_hex.push(format!("{tgt_va:#x}"));
                                    }
                                    let mut cstate = state.clone();
                                    let kc = arena.const_u64(case_val);
                                    cstate.set_reg(idx_reg, kc);
                                    let bid = resolve_or_enqueue(
                                        tgt_va,
                                        cstate,
                                        &arena,
                                        &mut visited,
                                        &mut first_block_for_pc,
                                        &mut pc_visits,
                                        &mut next_block_id,
                                        &mut queue,
                                    );
                                    switch_cases.push((case_val, bid));
                                }
                                resolved_branches.push(ResolvedBranch {
                                    ins_addr: format!("{pc:#x}"),
                                    targets: uniq_hex,
                                });
                                block.term = Terminator::Switch {
                                    index: idx_expr,
                                    cases: switch_cases,
                                    default: None,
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
                    }
                }
                BranchKind::Call { target } => {
                    let ret_addr = pc.wrapping_add(4);
                    let lr_val = arena.const_u64(ret_addr);
                    state.set_reg(Reg::X(30), lr_val);
                    if can_inline_call(eff_image, target, &state, cfg_opts) {
                        inlined_calls += 1;
                        block.stmts.push(Stmt::Comment(format!(
                            "inline BL {:#x} @ {pc:#x} (depth {})",
                            target,
                            state.call_stack.len() + 1
                        )));
                        state.call_stack.push(CallFrame {
                            ret_addr,
                            callee_addr: target,
                            insns_executed: 0,
                        });
                        *pc_visits.entry(target).or_insert(0) += 1;
                        pc = target;
                    } else {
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
                        let sym = eff_image.symbol_at(target).map(str::to_string);
                        let tgt_const = arena.const_u64(target);
                        block.stmts.push(Stmt::Call {
                            target: tgt_const,
                            symbol: sym,
                            ins_addr: pc,
                        });
                        let ret_val = arena.unknown(format!("call_ret_{pc:#x}"));
                        state.set_reg(Reg::X(0), ret_val);
                        pc = ret_addr;
                    }
                }
                BranchKind::IndirectCall(tgt_expr) => {
                    let ret_addr = pc.wrapping_add(4);
                    let lr_val = arena.const_u64(ret_addr);
                    state.set_reg(Reg::X(30), lr_val);
                    let tgt = state.eval_expr(tgt_expr, &mut arena, eff_image, cfg_opts.simplify_mba);
                    if let Expr::Const(target_va) = arena.get(tgt).clone() {
                        if can_inline_call(eff_image, target_va, &state, cfg_opts) {
                            inlined_calls += 1;
                            br_resolved += 1;
                            resolved_branches.push(ResolvedBranch {
                                ins_addr: format!("{pc:#x}"),
                                targets: vec![format!("{target_va:#x}")],
                            });
                            block.stmts.push(Stmt::Comment(format!(
                                "inline BLR {:#x} @ {pc:#x} (depth {})",
                                target_va,
                                state.call_stack.len() + 1
                            )));
                            state.call_stack.push(CallFrame {
                                ret_addr,
                                callee_addr: target_va,
                                insns_executed: 0,
                            });
                            *pc_visits.entry(target_va).or_insert(0) += 1;
                            pc = target_va;
                            continue;
                        }
                    }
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
                    let sym = if let Expr::Const(va) = arena.get(tgt) {
                        eff_image.symbol_at(*va).map(str::to_string)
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
                    pc = ret_addr;
                }
                BranchKind::Ret => {
                    if let Some(frame) = state.call_stack.pop() {
                        let next_pc = frame.ret_addr;
                        let h = state.ctx_hash(&arena, eff_vpc_reg);
                        if let Some(&existing) = visited.get(&(next_pc, h)) {
                            block.term = Terminator::Jump(existing);
                            break;
                        }
                        let visits = pc_visits.get(&next_pc).copied().unwrap_or(0);
                        if visits >= cfg_opts.max_unroll {
                            let next_id = resolve_or_enqueue(
                                next_pc,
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
                        *pc_visits.entry(next_pc).or_insert(0) += 1;
                        pc = next_pc;
                        continue;
                    }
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

    let opt = optimize_cfg_full(
        &mut cfg,
        &mut arena,
        &[Reg::X(0)],
        cfg_opts.simplify_mba,
        false,
        cfg_opts.remove_semantically_same_branch,
    );
    let pseudocode = if cfg_opts.structured_c {
        to_structured_c(&cfg, &arena, &func_name)
    } else {
        to_pseudocode(&cfg, &arena, &func_name)
    };
    let graph = match export_format {
        Some("mermaid") => Some(to_mermaid(&cfg, &arena)),
        Some("dot") => Some(to_dot(&cfg, &arena)),
        Some("idapython") => Some(to_idapython(
            &cfg,
            &arena,
            &func_name,
            cfg_opts.start_addr,
            &resolved_branches,
            &folded_predicates,
        )),
        Some(other) => return Err(format!("Unsupported export format {other:?}")),
        None => None,
    };

    let report = DeobfReport {
        start_addr: format!("{:#x}", cfg_opts.start_addr),
        func_name,
        platform: eff_image.platform.as_str().to_string(),
        detected_vpc,
        total_steps_executed: total_steps,
        blocks_recovered: cfg.blocks.len(),
        edges_recovered: cfg.edge_count(),
        indirect_branches_resolved: br_resolved,
        indirect_branches_unresolved: br_unresolved,
        switch_tables_recovered,
        opaque_predicates_folded: opaque_folded,
        inlined_calls,
        resolved_branches,
        folded_predicates,
        optimization: opt,
        elapsed_ms: t0.elapsed().as_millis(),
        pseudocode,
        graph,
    };

    let _ = is_internal_stack(0);
    Ok(DeobfOutcome { cfg, arena, report })
}
