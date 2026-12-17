use std::collections::{HashMap, HashSet, VecDeque};

use rayon::prelude::*;
use serde::Serialize;

use super::mba::simplify_expr;
use super::{CfgGraph, Expr, ExprArena, ExprId, Reg, Stmt, Terminator};

#[derive(Debug, Default, Clone, Serialize)]
pub struct OptStats {
    pub iterations: usize,
    pub blocks_before: usize,
    pub blocks_after: usize,
    pub stmts_before: usize,
    pub stmts_after: usize,
    pub dead_stmts_eliminated: usize,
    pub dead_stores_eliminated: usize,
    pub same_branches_removed: usize,
    pub stores_forwarded: usize,
    pub mba_exprs_simplified: usize,
}

fn substitute_expr(
    arena: &mut ExprArena,
    id: ExprId,
    reg_env: &HashMap<Reg, ExprId>,
    temp_env: &HashMap<u32, ExprId>,
    memo: &mut HashMap<ExprId, ExprId>,
) -> ExprId {
    if let Some(&res) = memo.get(&id) {
        return res;
    }
    let out = match arena.get(id).clone() {
        Expr::Const(_) | Expr::Unknown(_) => id,
        Expr::Reg(r) => reg_env.get(&r).copied().unwrap_or(id),
        Expr::Temp(t) => temp_env.get(&t).copied().unwrap_or(id),
        Expr::UnOp(op, a) => {
            let sa = substitute_expr(arena, a, reg_env, temp_env, memo);
            arena.unop(op, sa)
        }
        Expr::BinOp(op, a, b) => {
            let sa = substitute_expr(arena, a, reg_env, temp_env, memo);
            let sb = substitute_expr(arena, b, reg_env, temp_env, memo);
            arena.binop(op, sa, sb)
        }
        Expr::Select(c, t, f) => {
            let sc = substitute_expr(arena, c, reg_env, temp_env, memo);
            let st = substitute_expr(arena, t, reg_env, temp_env, memo);
            let sf = substitute_expr(arena, f, reg_env, temp_env, memo);
            arena.select(sc, st, sf)
        }
        Expr::Load { addr, bytes, signed } => {
            let sa = substitute_expr(arena, addr, reg_env, temp_env, memo);
            arena.load(sa, bytes, signed)
        }
        Expr::Intrinsic { op, args } => {
            let new_args: Vec<ExprId> = args
                .into_iter()
                .map(|a| substitute_expr(arena, a, reg_env, temp_env, memo))
                .collect();
            arena.intrinsic(op, new_args)
        }
    };
    memo.insert(id, out);
    out
}

fn local_forward_and_store_pass(
    cfg: &mut CfgGraph,
    arena: &mut ExprArena,
    use_egg_mba: bool,
    propagate_regs: bool,
    stats: &mut OptStats,
) -> bool {
    let mut changed = false;

    for block in cfg.blocks.values_mut() {
        let mut reg_env: HashMap<Reg, ExprId> = HashMap::new();
        let mut temp_env: HashMap<u32, ExprId> = HashMap::new();
        let mut mem_env: HashMap<(ExprId, u8), ExprId> = HashMap::new();
        let mut new_stmts = Vec::with_capacity(block.stmts.len());

        for stmt in &block.stmts {
            let mut memo = HashMap::new();
            match stmt {
                Stmt::AssignReg { reg, val, width } => {
                    let mut sub = if propagate_regs {
                        substitute_expr(arena, *val, &reg_env, &temp_env, &mut memo)
                    } else {
                        *val
                    };
                    if propagate_regs {
                        if let Expr::Load { addr, bytes, signed } = arena.get(sub).clone() {
                            if !signed {
                                if let Some(&forwarded) = mem_env.get(&(addr, bytes)) {
                                    sub = forwarded;
                                    stats.stores_forwarded += 1;
                                    changed = true;
                                }
                            }
                        }
                    }
                    if use_egg_mba {
                        let simp = simplify_expr(arena, sub);
                        if simp != sub {
                            sub = simp;
                            stats.mba_exprs_simplified += 1;
                            changed = true;
                        }
                    }
                    if sub != *val {
                        changed = true;
                    }
                    if propagate_regs {
                        let kill_mask = reg.bit_mask();
                        reg_env.retain(|k, &mut v| *k != *reg && (arena.collect_regs(v) & kill_mask) == 0);
                        reg_env.insert(*reg, sub);
                    }
                    new_stmts.push(Stmt::AssignReg {
                        reg: *reg,
                        val: sub,
                        width: *width,
                    });
                }
                Stmt::AssignTemp { temp, val } => {
                    let mut sub = substitute_expr(arena, *val, &reg_env, &temp_env, &mut memo);
                    if use_egg_mba {
                        let simp = simplify_expr(arena, sub);
                        if simp != sub {
                            sub = simp;
                            stats.mba_exprs_simplified += 1;
                            changed = true;
                        }
                    }
                    temp_env.insert(*temp, sub);
                    if sub != *val {
                        changed = true;
                    }
                    new_stmts.push(Stmt::AssignTemp { temp: *temp, val: sub });
                }
                Stmt::Store { addr, val, bytes } => {
                    let sub_addr = substitute_expr(arena, *addr, &reg_env, &temp_env, &mut memo);
                    let mut sub_val = substitute_expr(arena, *val, &reg_env, &temp_env, &mut memo);
                    if use_egg_mba {
                        let simp = simplify_expr(arena, sub_val);
                        if simp != sub_val {
                            sub_val = simp;
                            stats.mba_exprs_simplified += 1;
                            changed = true;
                        }
                    }
                    if sub_addr != *addr || sub_val != *val {
                        changed = true;
                    }
                    // Conservative alias invalidation: drop all cached stores except exact key overwrite.
                    mem_env.clear();
                    mem_env.insert((sub_addr, *bytes), sub_val);
                    new_stmts.push(Stmt::Store {
                        addr: sub_addr,
                        val: sub_val,
                        bytes: *bytes,
                    });
                }
                Stmt::Call { target, symbol, ins_addr } => {
                    let sub_target = substitute_expr(arena, *target, &reg_env, &temp_env, &mut memo);
                    mem_env.clear();
                    reg_env.clear();
                    new_stmts.push(Stmt::Call {
                        target: sub_target,
                        symbol: symbol.clone(),
                        ins_addr: *ins_addr,
                    });
                }
                Stmt::Comment(c) => new_stmts.push(Stmt::Comment(c.clone())),
            }
        }
        block.stmts = new_stmts;

        let mut term_memo = HashMap::new();
        match &mut block.term {
            Terminator::CondBranch {
                cond,
                true_target,
                false_target,
            } => {
                let mut sc = substitute_expr(arena, *cond, &reg_env, &temp_env, &mut term_memo);
                if use_egg_mba {
                    sc = simplify_expr(arena, sc);
                }
                if sc != *cond {
                    *cond = sc;
                    changed = true;
                }
                if let Expr::Const(c) = arena.get(*cond) {
                    let tgt = if *c != 0 { *true_target } else { *false_target };
                    block.term = Terminator::Jump(tgt);
                    changed = true;
                } else if *true_target == *false_target {
                    block.term = Terminator::Jump(*true_target);
                    changed = true;
                }
            }
            Terminator::IndirectBranch { target, .. } => {
                let st = substitute_expr(arena, *target, &reg_env, &temp_env, &mut term_memo);
                if st != *target {
                    *target = st;
                    changed = true;
                }
            }
            Terminator::Switch { index, .. } => {
                let si = substitute_expr(arena, *index, &reg_env, &temp_env, &mut term_memo);
                if si != *index {
                    *index = si;
                    changed = true;
                }
            }
            Terminator::Jump(_) | Terminator::Ret | Terminator::Unreachable => {}
        }
    }

    changed
}

fn dead_assignment_elimination(
    cfg: &mut CfgGraph,
    arena: &ExprArena,
    live_out_regs: &[Reg],
    stats: &mut OptStats,
) -> bool {
    let mut exit_mask = 0u128;
    for r in live_out_regs {
        exit_mask |= r.bit_mask();
    }

    let block_ids: Vec<u64> = cfg.blocks.keys().copied().collect();
    let mut live_in: HashMap<u64, u128> = block_ids.iter().map(|&id| (id, 0u128)).collect();
    let mut live_out: HashMap<u64, u128> = block_ids.iter().map(|&id| (id, 0u128)).collect();

    // Fixed-point backward bitmask dataflow (u128 bitset per block).
    let mut df_changed = true;
    while df_changed {
        df_changed = false;
        for &bid in block_ids.iter().rev() {
            let block = &cfg.blocks[&bid];
            let out_m = match &block.term {
                Terminator::Ret => exit_mask,
                term => {
                    let mut m = 0u128;
                    for succ in CfgGraph::successors(term) {
                        m |= live_in.get(&succ).copied().unwrap_or(0);
                    }
                    m
                }
            };
            if live_out.get(&bid).copied().unwrap_or(0) != out_m {
                live_out.insert(bid, out_m);
                df_changed = true;
            }

            let mut cur = out_m;
            match &block.term {
                Terminator::CondBranch { cond, .. }
                | Terminator::IndirectBranch { target: cond, .. }
                | Terminator::Switch { index: cond, .. } => {
                    cur |= arena.collect_regs(*cond);
                }
                _ => {}
            }
            for stmt in block.stmts.iter().rev() {
                match stmt {
                    Stmt::AssignReg { reg, val, .. } => {
                        let def_bit = reg.bit_mask();
                        let used = arena.collect_regs(*val);
                        cur = (cur & !def_bit) | used;
                    }
                    Stmt::AssignTemp { val, .. } => {
                        cur |= arena.collect_regs(*val);
                    }
                    Stmt::Store { addr, val, .. } => {
                        cur |= arena.collect_regs(*addr) | arena.collect_regs(*val);
                    }
                    Stmt::Call { target, .. } => {
                        // AAPCS64 call reads x0..x7, v0..v7 + sp.
                        cur |= arena.collect_regs(*target) | Reg::Sp.bit_mask();
                        for r in 0..8 {
                            cur |= Reg::X(r).bit_mask() | Reg::VLo(r).bit_mask() | Reg::VHi(r).bit_mask();
                        }
                    }
                    Stmt::Comment(_) => {}
                }
            }
            if live_in.get(&bid).copied().unwrap_or(0) != cur {
                live_in.insert(bid, cur);
                df_changed = true;
            }
        }
    }

    // Parallel scan + rewrite per block based on converged live_out bitmasks.
    let block_vec: Vec<(u64, super::BasicBlock, u128)> = cfg
        .blocks
        .iter()
        .map(|(&id, b)| (id, b.clone(), live_out[&id]))
        .collect();

    let processed: Vec<(u64, super::BasicBlock, usize)> = block_vec
        .into_par_iter()
        .map(|(bid, mut block, out_mask)| {
            let mut live_regs = out_mask;
            let mut live_temps: HashSet<u32> = HashSet::new();
            match &block.term {
                Terminator::CondBranch { cond, .. }
                | Terminator::IndirectBranch { target: cond, .. }
                | Terminator::Switch { index: cond, .. } => {
                    live_regs |= arena.collect_regs(*cond);
                    arena.collect_temps(*cond, &mut live_temps);
                }
                _ => {}
            }

            let mut kept_rev = Vec::with_capacity(block.stmts.len());
            let mut eliminated = 0usize;
            for stmt in block.stmts.iter().rev() {
                match stmt {
                    Stmt::AssignReg { reg, val, .. } => {
                        let def_bit = reg.bit_mask();
                        if (live_regs & def_bit) == 0 && !matches!(reg, Reg::Sp) {
                            eliminated += 1;
                            continue;
                        }
                        live_regs = (live_regs & !def_bit) | arena.collect_regs(*val);
                        arena.collect_temps(*val, &mut live_temps);
                        kept_rev.push(stmt.clone());
                    }
                    Stmt::AssignTemp { temp, val } => {
                        if !live_temps.contains(temp) {
                            eliminated += 1;
                            continue;
                        }
                        live_temps.remove(temp);
                        live_regs |= arena.collect_regs(*val);
                        arena.collect_temps(*val, &mut live_temps);
                        kept_rev.push(stmt.clone());
                    }
                    Stmt::Store { addr, val, .. } => {
                        live_regs |= arena.collect_regs(*addr) | arena.collect_regs(*val);
                        arena.collect_temps(*addr, &mut live_temps);
                        arena.collect_temps(*val, &mut live_temps);
                        kept_rev.push(stmt.clone());
                    }
                    Stmt::Call { target, .. } => {
                        live_regs |= arena.collect_regs(*target) | Reg::Sp.bit_mask();
                        for r in 0..8 {
                            live_regs |= Reg::X(r).bit_mask() | Reg::VLo(r).bit_mask() | Reg::VHi(r).bit_mask();
                        }
                        arena.collect_temps(*target, &mut live_temps);
                        kept_rev.push(stmt.clone());
                    }
                    Stmt::Comment(_) => kept_rev.push(stmt.clone()),
                }
            }
            kept_rev.reverse();
            block.stmts = kept_rev;
            (bid, block, eliminated)
        })
        .collect();

    let mut total_elim = 0usize;
    for (bid, block, elim) in processed {
        total_elim += elim;
        cfg.blocks.insert(bid, block);
    }
    stats.dead_stmts_eliminated += total_elim;
    total_elim > 0
}

fn prune_and_coalesce(cfg: &mut CfgGraph) -> bool {
    let mut changed = false;

    // 1. Prune unreachable blocks from entry_id.
    let mut reachable = HashSet::new();
    let mut q = VecDeque::new();
    if cfg.blocks.contains_key(&cfg.entry_id) {
        reachable.insert(cfg.entry_id);
        q.push_back(cfg.entry_id);
    }
    while let Some(bid) = q.pop_front() {
        if let Some(block) = cfg.blocks.get(&bid) {
            for succ in CfgGraph::successors(&block.term) {
                if cfg.blocks.contains_key(&succ) && reachable.insert(succ) {
                    q.push_back(succ);
                }
            }
        }
    }
    let before = cfg.blocks.len();
    cfg.blocks.retain(|id, _| reachable.contains(id));
    if cfg.blocks.len() != before {
        changed = true;
    }

    // 2. Coalesce linear chains A -> B where A ends in Jump(B), B != entry, indeg(B) == 1.
    loop {
        let mut indeg: HashMap<u64, usize> = HashMap::new();
        for b in cfg.blocks.values() {
            for succ in CfgGraph::successors(&b.term) {
                *indeg.entry(succ).or_insert(0) += 1;
            }
        }
        let pair = cfg.blocks.iter().find_map(|(&aid, a)| {
            if let Terminator::Jump(bid) = a.term {
                if bid != aid && bid != cfg.entry_id && indeg.get(&bid).copied() == Some(1) && cfg.blocks.contains_key(&bid) {
                    return Some((aid, bid));
                }
            }
            None
        });
        let Some((aid, bid)) = pair else { break };
        if let Some(b) = cfg.blocks.remove(&bid) {
            if let Some(a) = cfg.blocks.get_mut(&aid) {
                a.ins_addrs.extend(b.ins_addrs);
                a.stmts.extend(b.stmts);
                a.term = b.term;
                changed = true;
            }
        }
    }

    changed
}

fn expr_may_read_addr(arena: &ExprArena, id: ExprId, target_va: u64, target_bytes: u8) -> bool {
    let target_end = target_va.saturating_add(u64::from(target_bytes));
    let mut stack = vec![id];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.get(cur) {
            Expr::Load { addr, bytes, .. } => {
                match arena.get(*addr) {
                    Expr::Const(c) => {
                        let lo = *c;
                        let hi = lo.saturating_add(u64::from(*bytes));
                        if lo < target_end && target_va < hi {
                            return true;
                        }
                    }
                    _ => return true, // May alias unknown/symbolic pointer.
                }
                stack.push(*addr);
            }
            Expr::UnOp(_, a) => stack.push(*a),
            Expr::BinOp(_, a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Expr::Select(c, t, f) => {
                stack.push(*c);
                stack.push(*t);
                stack.push(*f);
            }
            Expr::Intrinsic { args, .. } => stack.extend(args.iter().copied()),
            Expr::Const(_) | Expr::Reg(_) | Expr::Temp(_) | Expr::Unknown(_) => {}
        }
    }
    false
}

fn stmt_may_read_addr(arena: &ExprArena, stmt: &Stmt, va: u64, bytes: u8) -> bool {
    match stmt {
        Stmt::AssignReg { val, .. } | Stmt::AssignTemp { val, .. } => expr_may_read_addr(arena, *val, va, bytes),
        Stmt::Store { addr, val, .. } => {
            expr_may_read_addr(arena, *addr, va, bytes) || expr_may_read_addr(arena, *val, va, bytes)
        }
        Stmt::Call { .. } => true, // Calls may inspect/clobber memory.
        Stmt::Comment(_) => false,
    }
}

fn term_may_read_addr(arena: &ExprArena, term: &Terminator, va: u64, bytes: u8) -> bool {
    match term {
        Terminator::CondBranch { cond, .. } => expr_may_read_addr(arena, *cond, va, bytes),
        Terminator::IndirectBranch { target, .. } => expr_may_read_addr(arena, *target, va, bytes),
        Terminator::Switch { index, .. } => expr_may_read_addr(arena, *index, va, bytes),
        Terminator::Jump(_) | Terminator::Ret | Terminator::Unreachable => false,
    }
}

fn global_dead_store_elimination(cfg: &mut CfgGraph, arena: &ExprArena, stats: &mut OptStats) -> bool {
    // Collect distinct constant store slots that are written in the CFG.
    let mut slots: Vec<(u64, u8)> = Vec::new();
    let mut slot_seen = HashSet::new();
    for block in cfg.blocks.values() {
        for s in &block.stmts {
            if let Stmt::Store { addr, bytes, .. } = s {
                if let Expr::Const(va) = arena.get(*addr) {
                    if slot_seen.insert((*va, *bytes)) {
                        slots.push((*va, *bytes));
                    }
                }
            }
        }
    }
    if slots.is_empty() {
        return false;
    }

    let block_ids: Vec<u64> = cfg.blocks.keys().copied().collect();
    let mut dead_stores = 0usize;

    for (va, bytes) in slots.into_iter().take(128) {
        let mut dead_in: HashMap<u64, bool> = block_ids.iter().map(|&id| (id, false)).collect();
        let mut dead_out: HashMap<u64, bool> = block_ids.iter().map(|&id| (id, false)).collect();

        // Backward must-overwrite dataflow (fixed point).
        let mut df_changed = true;
        while df_changed {
            df_changed = false;
            for &bid in block_ids.iter().rev() {
                let block = &cfg.blocks[&bid];
                let out_d = match &block.term {
                    Terminator::Ret | Terminator::Unreachable | Terminator::IndirectBranch { .. } => false,
                    term => {
                        let succs = CfgGraph::successors(term);
                        !succs.is_empty() && succs.iter().all(|s| dead_in.get(s).copied().unwrap_or(false))
                    }
                };
                if dead_out[&bid] != out_d {
                    dead_out.insert(bid, out_d);
                    df_changed = true;
                }

                let mut cur_dead = out_d && !term_may_read_addr(arena, &block.term, va, bytes);
                for stmt in block.stmts.iter().rev() {
                    if let Stmt::Store { addr, bytes: sb, val } = stmt {
                        if let Expr::Const(sva) = arena.get(*addr) {
                            if *sva == va && *sb >= bytes {
                                // This store kills prior writes ONLY if RHS doesn't read old value first.
                                cur_dead = !expr_may_read_addr(arena, *val, va, bytes);
                                continue;
                            }
                            // Overwriting non-const or different address might preserve or alias.
                        }
                    }
                    if stmt_may_read_addr(arena, stmt, va, bytes) {
                        cur_dead = false;
                    } else if matches!(stmt, Stmt::Store { addr, .. } if !matches!(arena.get(*addr), Expr::Const(_))) {
                        cur_dead = false;
                    }
                }
                if dead_in[&bid] != cur_dead {
                    dead_in.insert(bid, cur_dead);
                    df_changed = true;
                }
            }
        }

        // Rewrite blocks using converged dead_out flags.
        for &bid in &block_ids {
            let block = cfg.blocks.get_mut(&bid).unwrap();
            let mut cur_dead = dead_out[&bid] && !term_may_read_addr(arena, &block.term, va, bytes);
            let mut kept_rev = Vec::with_capacity(block.stmts.len());
            for stmt in block.stmts.iter().rev() {
                if let Stmt::Store { addr, bytes: sb, val } = stmt {
                    if let Expr::Const(sva) = arena.get(*addr) {
                        if *sva == va && *sb == bytes && cur_dead && !expr_may_read_addr(arena, *val, va, bytes) {
                            dead_stores += 1;
                            continue;
                        }
                        if *sva == va && *sb >= bytes {
                            cur_dead = !expr_may_read_addr(arena, *val, va, bytes);
                            kept_rev.push(stmt.clone());
                            continue;
                        }
                    }
                }
                if stmt_may_read_addr(arena, stmt, va, bytes) {
                    cur_dead = false;
                }
                kept_rev.push(stmt.clone());
            }
            kept_rev.reverse();
            block.stmts = kept_rev;
        }
    }

    stats.dead_stores_eliminated += dead_stores;
    dead_stores > 0
}

fn stmt_sem_eq(a: &Stmt, b: &Stmt) -> bool {
    match (a, b) {
        (
            Stmt::AssignReg { reg: r1, val: v1, width: w1 },
            Stmt::AssignReg { reg: r2, val: v2, width: w2 },
        ) => r1 == r2 && v1 == v2 && w1 == w2,
        (Stmt::AssignTemp { temp: t1, val: v1 }, Stmt::AssignTemp { temp: t2, val: v2 }) => {
            t1 == t2 && v1 == v2
        }
        (
            Stmt::Store { addr: a1, val: v1, bytes: b1 },
            Stmt::Store { addr: a2, val: v2, bytes: b2 },
        ) => a1 == a2 && v1 == v2 && b1 == b2,
        (
            Stmt::Call { target: t1, symbol: s1, .. },
            Stmt::Call { target: t2, symbol: s2, .. },
        ) => t1 == t2 && s1 == s2,
        _ => false,
    }
}

fn term_sem_eq(a: &Terminator, b: &Terminator) -> bool {
    match (a, b) {
        (Terminator::Jump(x), Terminator::Jump(y)) => x == y,
        (
            Terminator::CondBranch { cond: c1, true_target: t1, false_target: f1 },
            Terminator::CondBranch { cond: c2, true_target: t2, false_target: f2 },
        ) => c1 == c2 && t1 == t2 && f1 == f2,
        (
            Terminator::Switch { index: i1, cases: c1, default: d1 },
            Terminator::Switch { index: i2, cases: c2, default: d2 },
        ) => i1 == i2 && c1 == c2 && d1 == d2,
        (Terminator::Ret, Terminator::Ret) | (Terminator::Unreachable, Terminator::Unreachable) => true,
        _ => false,
    }
}

fn remove_semantically_same_branch(cfg: &mut CfgGraph, stats: &mut OptStats) -> bool {
    let mut edits = Vec::new();
    for (&bid, block) in &cfg.blocks {
        if let Terminator::CondBranch { true_target, false_target, .. } = block.term {
            if true_target == false_target || true_target == cfg.entry_id || false_target == cfg.entry_id {
                continue;
            }
            if let (Some(bt), Some(bf)) = (cfg.blocks.get(&true_target), cfg.blocks.get(&false_target)) {
                let stmts_t: Vec<&Stmt> = bt.stmts.iter().filter(|s| !matches!(s, Stmt::Comment(_))).collect();
                let stmts_f: Vec<&Stmt> = bf.stmts.iter().filter(|s| !matches!(s, Stmt::Comment(_))).collect();
                if stmts_t.len() == stmts_f.len()
                    && stmts_t.iter().zip(stmts_f.iter()).all(|(a, b)| stmt_sem_eq(a, b))
                    && term_sem_eq(&bt.term, &bf.term)
                {
                    edits.push((bid, true_target));
                }
            }
        }
    }
    let count = edits.len();
    for (bid, tgt) in edits {
        if let Some(b) = cfg.blocks.get_mut(&bid) {
            b.term = Terminator::Jump(tgt);
        }
    }
    stats.same_branches_removed += count;
    count > 0
}

pub fn optimize_cfg(
    cfg: &mut CfgGraph,
    arena: &mut ExprArena,
    live_out_regs: &[Reg],
    use_egg_mba: bool,
    propagate_regs: bool,
) -> OptStats {
    optimize_cfg_full(cfg, arena, live_out_regs, use_egg_mba, propagate_regs, true)
}

pub fn optimize_cfg_full(
    cfg: &mut CfgGraph,
    arena: &mut ExprArena,
    live_out_regs: &[Reg],
    use_egg_mba: bool,
    propagate_regs: bool,
    remove_same_branch: bool,
) -> OptStats {
    let mut stats = OptStats {
        blocks_before: cfg.blocks.len(),
        stmts_before: cfg.stmt_count(),
        ..Default::default()
    };

    for iter in 0..8 {
        stats.iterations = iter + 1;
        let c1 = local_forward_and_store_pass(cfg, arena, use_egg_mba, propagate_regs, &mut stats);
        let c2 = dead_assignment_elimination(cfg, arena, live_out_regs, &mut stats);
        let c3 = global_dead_store_elimination(cfg, arena, &mut stats);
        let c4 = if remove_same_branch {
            remove_semantically_same_branch(cfg, &mut stats)
        } else {
            false
        };
        let c5 = prune_and_coalesce(cfg);
        if !c1 && !c2 && !c3 && !c4 && !c5 {
            break;
        }
    }

    stats.blocks_after = cfg.blocks.len();
    stats.stmts_after = cfg.stmt_count();
    stats
}
