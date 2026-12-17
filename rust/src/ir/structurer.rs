use std::collections::{BTreeMap, HashMap, HashSet};

use super::{CfgGraph, ExprArena, Stmt, Terminator};

fn compute_rpo(cfg: &CfgGraph) -> Vec<u64> {
    fn dfs(cfg: &CfgGraph, node: u64, seen: &mut HashSet<u64>, post: &mut Vec<u64>) {
        if !seen.insert(node) || !cfg.blocks.contains_key(&node) {
            return;
        }
        for succ in CfgGraph::successors(&cfg.blocks[&node].term) {
            dfs(cfg, succ, seen, post);
        }
        post.push(node);
    }
    let mut seen = HashSet::new();
    let mut post = Vec::new();
    dfs(cfg, cfg.entry_id, &mut seen, &mut post);
    post.reverse();
    post
}

fn compute_idom(cfg: &CfgGraph, rpo: &[u64]) -> HashMap<u64, u64> {
    let idx: HashMap<u64, usize> = rpo.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut preds: HashMap<u64, Vec<u64>> = HashMap::new();
    for &u in rpo {
        for v in CfgGraph::successors(&cfg.blocks[&u].term) {
            if idx.contains_key(&v) {
                preds.entry(v).or_default().push(u);
            }
        }
    }

    let mut idom: HashMap<u64, u64> = HashMap::new();
    if let Some(&entry) = rpo.first() {
        idom.insert(entry, entry);
    }

    let intersect = |mut b1: u64, mut b2: u64, idom_map: &HashMap<u64, u64>| -> u64 {
        while b1 != b2 {
            while idx[&b1] > idx[&b2] {
                b1 = idom_map[&b1];
            }
            while idx[&b2] > idx[&b1] {
                b2 = idom_map[&b2];
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let processed_preds: Vec<u64> = preds
                .get(&b)
                .map(|ps| ps.iter().copied().filter(|p| idom.contains_key(p)).collect())
                .unwrap_or_default();
            if processed_preds.is_empty() {
                continue;
            }
            let mut new_idom = processed_preds[0];
            for &p in processed_preds.iter().skip(1) {
                new_idom = intersect(p, new_idom, &idom);
            }
            if idom.get(&b).copied() != Some(new_idom) {
                idom.insert(b, new_idom);
                changed = true;
            }
        }
    }
    idom
}

fn dominates(idom: &HashMap<u64, u64>, entry: u64, a: u64, mut b: u64) -> bool {
    loop {
        if a == b {
            return true;
        }
        if b == entry {
            return false;
        }
        match idom.get(&b).copied() {
            Some(p) if p != b => b = p,
            _ => return false,
        }
    }
}

fn compute_ipdom(cfg: &CfgGraph, rpo: &[u64]) -> HashMap<u64, Option<u64>> {
    // Build reversed graph with synthetic sink EXIT = u64::MAX attached to all exit/sink nodes.
    const EXIT_NODE: u64 = u64::MAX;
    let reachable: HashSet<u64> = rpo.iter().copied().collect();
    let mut rev_succs: HashMap<u64, Vec<u64>> = HashMap::new();
    for &u in rpo {
        let succs: Vec<u64> = CfgGraph::successors(&cfg.blocks[&u].term)
            .into_iter()
            .filter(|v| reachable.contains(v))
            .collect();
        if succs.is_empty() {
            rev_succs.entry(EXIT_NODE).or_default().push(u);
        } else {
            for v in succs {
                rev_succs.entry(v).or_default().push(u);
            }
        }
    }

    fn rev_dfs(
        node: u64,
        rev_succs: &HashMap<u64, Vec<u64>>,
        seen: &mut HashSet<u64>,
        post: &mut Vec<u64>,
    ) {
        if !seen.insert(node) {
            return;
        }
        if let Some(children) = rev_succs.get(&node) {
            for &c in children {
                rev_dfs(c, rev_succs, seen, post);
            }
        }
        post.push(node);
    }

    let mut seen = HashSet::new();
    let mut rev_post = Vec::new();
    rev_dfs(EXIT_NODE, &rev_succs, &mut seen, &mut rev_post);
    rev_post.reverse();

    let ridx: HashMap<u64, usize> = rev_post.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut rev_preds: HashMap<u64, Vec<u64>> = HashMap::new();
    for (&u, children) in &rev_succs {
        if !ridx.contains_key(&u) {
            continue;
        }
        for &v in children {
            if ridx.contains_key(&v) {
                rev_preds.entry(v).or_default().push(u);
            }
        }
    }

    let mut ipdom_raw: HashMap<u64, u64> = HashMap::new();
    ipdom_raw.insert(EXIT_NODE, EXIT_NODE);

    let intersect = |mut b1: u64, mut b2: u64, map: &HashMap<u64, u64>| -> u64 {
        while b1 != b2 {
            while ridx[&b1] > ridx[&b2] {
                b1 = map[&b1];
            }
            while ridx[&b2] > ridx[&b1] {
                b2 = map[&b2];
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in rev_post.iter().skip(1) {
            let processed: Vec<u64> = rev_preds
                .get(&b)
                .map(|ps| ps.iter().copied().filter(|p| ipdom_raw.contains_key(p)).collect())
                .unwrap_or_default();
            if processed.is_empty() {
                continue;
            }
            let mut next = processed[0];
            for &p in processed.iter().skip(1) {
                next = intersect(p, next, &ipdom_raw);
            }
            if ipdom_raw.get(&b).copied() != Some(next) {
                ipdom_raw.insert(b, next);
                changed = true;
            }
        }
    }

    rpo.iter()
        .map(|&n| {
            let p = ipdom_raw.get(&n).copied().and_then(|x| if x == EXIT_NODE || x == n { None } else { Some(x) });
            (n, p)
        })
        .collect()
}

fn find_natural_loops(cfg: &CfgGraph, rpo: &[u64], idom: &HashMap<u64, u64>) -> HashMap<u64, HashSet<u64>> {
    let mut preds: HashMap<u64, Vec<u64>> = HashMap::new();
    for &u in rpo {
        for v in CfgGraph::successors(&cfg.blocks[&u].term) {
            preds.entry(v).or_default().push(u);
        }
    }
    let mut loops: HashMap<u64, HashSet<u64>> = HashMap::new();
    for &u in rpo {
        for h in CfgGraph::successors(&cfg.blocks[&u].term) {
            if dominates(idom, cfg.entry_id, h, u) {
                let body = loops.entry(h).or_default();
                body.insert(h);
                let mut stack = vec![u];
                while let Some(cur) = stack.pop() {
                    if body.insert(cur) {
                        if let Some(ps) = preds.get(&cur) {
                            stack.extend(ps.iter().copied());
                        }
                    }
                }
            }
        }
    }
    loops
}

fn emit_stmt(arena: &ExprArena, stmt: &Stmt, indent: usize, out: &mut Vec<String>) {
    let pad = "    ".repeat(indent);
    match stmt {
        Stmt::AssignReg { reg, val, .. } => {
            out.push(format!("{pad}{reg} = {};", arena.format_expr(*val)));
        }
        Stmt::AssignTemp { temp, val } => {
            out.push(format!("{pad}uint64_t t{temp} = {};", arena.format_expr(*val)));
        }
        Stmt::Store { addr, val, bytes } => {
            out.push(format!(
                "{pad}*(uint{}_t*)({}) = {};",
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
            out.push(format!("{pad}x0 = {callee}(x0, x1, x2, x3); // @ {ins_addr:#x}"));
        }
        Stmt::Comment(c) => {
            out.push(format!("{pad}// {c}"));
        }
    }
}

struct StructCtx<'a> {
    cfg: &'a CfgGraph,
    arena: &'a ExprArena,
    ipdom: &'a HashMap<u64, Option<u64>>,
    loops: &'a HashMap<u64, HashSet<u64>>,
    emitted: HashSet<u64>,
    out: Vec<String>,
}

impl<'a> StructCtx<'a> {
    fn emit_target_edge(
        &mut self,
        target: u64,
        stop_set: &HashSet<u64>,
        loop_header: Option<u64>,
        indent: usize,
    ) {
        let pad = "    ".repeat(indent);
        if loop_header == Some(target) {
            self.out.push(format!("{pad}continue;"));
            return;
        }
        if stop_set.contains(&target) {
            return;
        }
        if self.emitted.contains(&target) || !self.cfg.blocks.contains_key(&target) {
            self.out.push(format!("{pad}goto loc_{target:x};"));
            return;
        }
        self.emit_block(target, stop_set, loop_header, indent);
    }

    fn emit_block(
        &mut self,
        bid: u64,
        stop_set: &HashSet<u64>,
        loop_header: Option<u64>,
        indent: usize,
    ) {
        let pad = "    ".repeat(indent);
        if stop_set.contains(&bid) {
            return;
        }
        if !self.emitted.insert(bid) {
            self.out.push(format!("{pad}goto loc_{bid:x};"));
            return;
        }
        let Some(block) = self.cfg.blocks.get(&bid) else {
            return;
        };

        if let Some(body) = self.loops.get(&bid).filter(|_| loop_header != Some(bid)) {
            self.out.push(format!("{pad}while (1) {{ // loop @ {:#x}", block.orig_addr));
            let inner_pad = "    ".repeat(indent + 1);
            for stmt in &block.stmts {
                emit_stmt(self.arena, stmt, indent + 1, &mut self.out);
            }
            let mut loop_stop = stop_set.clone();
            loop_stop.insert(bid);
            match &block.term {
                Terminator::CondBranch {
                    cond,
                    true_target,
                    false_target,
                } => {
                    let t_in = body.contains(true_target);
                    let f_in = body.contains(false_target);
                    let c_str = self.arena.format_expr(*cond);
                    if t_in && !f_in {
                        self.out.push(format!("{inner_pad}if (!({c_str})) break;"));
                        if *true_target != bid {
                            let mut s2 = loop_stop.clone();
                            s2.insert(*false_target);
                            self.emit_target_edge(*true_target, &s2, Some(bid), indent + 1);
                        }
                        self.out.push(format!("{pad}}}"));
                        self.emit_target_edge(*false_target, stop_set, loop_header, indent);
                        return;
                    } else if f_in && !t_in {
                        self.out.push(format!("{inner_pad}if ({c_str}) break;"));
                        if *false_target != bid {
                            let mut s2 = loop_stop.clone();
                            s2.insert(*true_target);
                            self.emit_target_edge(*false_target, &s2, Some(bid), indent + 1);
                        }
                        self.out.push(format!("{pad}}}"));
                        self.emit_target_edge(*true_target, stop_set, loop_header, indent);
                        return;
                    } else {
                        self.emit_terminator(&block.term, bid, &loop_stop, Some(bid), indent + 1);
                    }
                }
                _ => {
                    self.emit_terminator(&block.term, bid, &loop_stop, Some(bid), indent + 1);
                }
            }
            self.out.push(format!("{pad}}}"));
            return;
        }

        for stmt in &block.stmts {
            emit_stmt(self.arena, stmt, indent, &mut self.out);
        }
        self.emit_terminator(&block.term, bid, stop_set, loop_header, indent);
    }

    fn emit_terminator(
        &mut self,
        term: &Terminator,
        bid: u64,
        stop_set: &HashSet<u64>,
        loop_header: Option<u64>,
        indent: usize,
    ) {
        let pad = "    ".repeat(indent);
        match term {
            Terminator::Jump(t) => {
                self.emit_target_edge(*t, stop_set, loop_header, indent);
            }
            Terminator::CondBranch {
                cond,
                true_target,
                false_target,
            } => {
                let c_str = self.arena.format_expr(*cond);
                let join = self.ipdom.get(&bid).copied().flatten().filter(|j| !stop_set.contains(j));
                if join == Some(*false_target) && *true_target != *false_target {
                    self.out.push(format!("{pad}if ({c_str}) {{"));
                    let mut inner_stop = stop_set.clone();
                    inner_stop.insert(*false_target);
                    self.emit_target_edge(*true_target, &inner_stop, loop_header, indent + 1);
                    self.out.push(format!("{pad}}}"));
                    self.emit_target_edge(*false_target, stop_set, loop_header, indent);
                } else if join == Some(*true_target) && *true_target != *false_target {
                    self.out.push(format!("{pad}if (!({c_str})) {{"));
                    let mut inner_stop = stop_set.clone();
                    inner_stop.insert(*true_target);
                    self.emit_target_edge(*false_target, &inner_stop, loop_header, indent + 1);
                    self.out.push(format!("{pad}}}"));
                    self.emit_target_edge(*true_target, stop_set, loop_header, indent);
                } else {
                    let mut branch_stop = stop_set.clone();
                    if let Some(j) = join {
                        branch_stop.insert(j);
                    }
                    self.out.push(format!("{pad}if ({c_str}) {{"));
                    self.emit_target_edge(*true_target, &branch_stop, loop_header, indent + 1);
                    self.out.push(format!("{pad}}} else {{"));
                    self.emit_target_edge(*false_target, &branch_stop, loop_header, indent + 1);
                    self.out.push(format!("{pad}}}"));
                    if let Some(j) = join {
                        self.emit_target_edge(j, stop_set, loop_header, indent);
                    }
                }
            }
            Terminator::Switch {
                index,
                cases,
                default,
            } => {
                let idx_str = self.arena.format_expr(*index);
                let join = self.ipdom.get(&bid).copied().flatten().filter(|j| !stop_set.contains(j));
                let mut branch_stop = stop_set.clone();
                if let Some(j) = join {
                    branch_stop.insert(j);
                }
                self.out.push(format!("{pad}switch ({idx_str}) {{"));
                let mut grouped: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
                for &(val, tgt) in cases {
                    grouped.entry(tgt).or_default().push(val);
                }
                for (tgt, vals) in grouped {
                    for v in vals {
                        self.out.push(format!("{pad}case {v}:"));
                    }
                    self.emit_target_edge(tgt, &branch_stop, loop_header, indent + 1);
                    if !matches!(
                        self.cfg.blocks.get(&tgt).map(|b| &b.term),
                        Some(Terminator::Ret | Terminator::Unreachable)
                    ) {
                        self.out.push(format!("{pad}    break;"));
                    }
                }
                if let Some(d) = default {
                    self.out.push(format!("{pad}default:"));
                    self.emit_target_edge(*d, &branch_stop, loop_header, indent + 1);
                    self.out.push(format!("{pad}    break;"));
                }
                self.out.push(format!("{pad}}}"));
                if let Some(j) = join {
                    self.emit_target_edge(j, stop_set, loop_header, indent);
                }
            }
            Terminator::IndirectBranch {
                target,
                resolved_targets,
            } => {
                if resolved_targets.is_empty() {
                    self.out
                        .push(format!("{pad}// indirect jump to {}", self.arena.format_expr(*target)));
                } else {
                    let targets: Vec<String> =
                        resolved_targets.iter().map(|t| format!("loc_{t:x}")).collect();
                    self.out.push(format!(
                        "{pad}switch ({}) {{ /* {} */ }}",
                        self.arena.format_expr(*target),
                        targets.join(", ")
                    ));
                }
            }
            Terminator::Ret => self.out.push(format!("{pad}return x0;")),
            Terminator::Unreachable => self.out.push(format!("{pad}__builtin_unreachable();")),
        }
    }
}

pub fn to_structured_c(cfg: &CfgGraph, arena: &ExprArena, func_name: &str) -> String {
    let rpo = compute_rpo(cfg);
    let idom = compute_idom(cfg, &rpo);
    let ipdom = compute_ipdom(cfg, &rpo);
    let loops = find_natural_loops(cfg, &rpo, &idom);

    let mut ctx = StructCtx {
        cfg,
        arena,
        ipdom: &ipdom,
        loops: &loops,
        emitted: HashSet::new(),
        out: vec![
            format!(
                "// Recovered & structured by aegis-arm64 ({} blocks, {} edges)",
                cfg.blocks.len(),
                cfg.edge_count()
            ),
            format!("uint64_t {func_name}(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3) {{"),
        ],
    };

    let empty_stop = HashSet::new();
    ctx.emit_block(cfg.entry_id, &empty_stop, None, 1);

    // Emit any remaining reachable blocks (e.g. irreducible regions reached via goto).
    for &bid in &rpo {
        if !ctx.emitted.contains(&bid) {
            ctx.out.push(format!("loc_{bid:x}:"));
            ctx.emit_block(bid, &empty_stop, None, 1);
        }
    }

    ctx.out.push("}".to_string());
    ctx.out.join("\n") + "\n"
}
