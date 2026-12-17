use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;

pub mod export;
pub mod mba;
pub mod passes;
pub mod smt;
pub mod structurer;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Reg {
    X(u8),
    VLo(u8),
    VHi(u8),
    Sp,
    Pc,
    Flags,
}

impl Reg {
    pub fn bit_mask(self) -> u128 {
        match self {
            Reg::X(n) if n < 31 => 1u128 << n,
            Reg::Sp => 1u128 << 31,
            Reg::Pc => 1u128 << 32,
            Reg::Flags => 1u128 << 33,
            Reg::VLo(n) if n < 32 => 1u128 << (34 + n),
            Reg::VHi(n) if n < 32 => 1u128 << (66 + n),
            _ => 0,
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        let lower = name.trim().to_ascii_lowercase();
        match lower.as_str() {
            "sp" | "wsp" | "xsp" => Some(Reg::Sp),
            "pc" => Some(Reg::Pc),
            "lr" | "x30" | "w30" => Some(Reg::X(30)),
            "fp" | "x29" | "w29" => Some(Reg::X(29)),
            "flags" | "nzcv" => Some(Reg::Flags),
            _ if (lower.starts_with('x') || lower.starts_with('w')) && lower.len() <= 3 => {
                let idx: u8 = lower[1..].parse().ok()?;
                if idx < 31 {
                    Some(Reg::X(idx))
                } else {
                    None
                }
            }
            _ => {
                if let Some(rest) = lower.strip_prefix('v') {
                    if let Some(num_s) = rest.strip_suffix("_lo") {
                        let idx: u8 = num_s.parse().ok()?;
                        return (idx < 32).then_some(Reg::VLo(idx));
                    }
                    if let Some(num_s) = rest.strip_suffix("_hi") {
                        let idx: u8 = num_s.parse().ok()?;
                        return (idx < 32).then_some(Reg::VHi(idx));
                    }
                    if let Ok(idx) = rest.parse::<u8>() {
                        return (idx < 32).then_some(Reg::VLo(idx));
                    }
                }
                if let Some(rest) = lower.strip_prefix(['q', 'd', 's', 'h', 'b']) {
                    if let Ok(idx) = rest.parse::<u8>() {
                        return (idx < 32).then_some(Reg::VLo(idx));
                    }
                }
                None
            }
        }
    }
}

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reg::X(n) => write!(f, "x{n}"),
            Reg::VLo(n) => write!(f, "v{n}_lo"),
            Reg::VHi(n) => write!(f, "v{n}_hi"),
            Reg::Sp => write!(f, "sp"),
            Reg::Pc => write!(f, "pc"),
            Reg::Flags => write!(f, "nzcv"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    Not,
    Neg,
    ZExt32,
    SExt32,
    ZExt16,
    SExt16,
    ZExt8,
    SExt8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    UDiv,
    SDiv,
    And,
    Or,
    Xor,
    Shl,
    Lsr,
    Asr,
    Ror,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Const(u64),
    Reg(Reg),
    Temp(u32),
    UnOp(UnOp, ExprId),
    BinOp(BinOp, ExprId, ExprId),
    Select(ExprId, ExprId, ExprId),
    Load { addr: ExprId, bytes: u8, signed: bool },
    Intrinsic { op: String, args: Vec<ExprId> },
    Unknown(String),
}

#[derive(Debug, Default, Clone)]
pub struct ExprArena {
    nodes: Vec<Expr>,
    intern: HashMap<Expr, ExprId>,
}

impl ExprArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, id: ExprId) -> &Expr {
        &self.nodes[id.0 as usize]
    }

    pub fn intern_raw(&mut self, expr: Expr) -> ExprId {
        if let Some(&id) = self.intern.get(&expr) {
            return id;
        }
        let id = ExprId(self.nodes.len() as u32);
        self.nodes.push(expr.clone());
        self.intern.insert(expr, id);
        id
    }

    pub fn const_u64(&mut self, val: u64) -> ExprId {
        self.intern_raw(Expr::Const(val))
    }

    pub fn reg(&mut self, r: Reg) -> ExprId {
        self.intern_raw(Expr::Reg(r))
    }

    pub fn temp(&mut self, idx: u32) -> ExprId {
        self.intern_raw(Expr::Temp(idx))
    }

    pub fn unknown(&mut self, msg: impl Into<String>) -> ExprId {
        self.intern_raw(Expr::Unknown(msg.into()))
    }

    pub fn load(&mut self, addr: ExprId, bytes: u8, signed: bool) -> ExprId {
        self.intern_raw(Expr::Load { addr, bytes, signed })
    }

    pub fn intrinsic(&mut self, op: impl Into<String>, args: Vec<ExprId>) -> ExprId {
        self.intern_raw(Expr::Intrinsic { op: op.into(), args })
    }

    pub fn unop(&mut self, op: UnOp, x: ExprId) -> ExprId {
        if let Expr::Select(c, t, f) = self.get(x).clone() {
            let ut = self.unop(op, t);
            let uf = self.unop(op, f);
            return self.select(c, ut, uf);
        }
        if let Expr::Const(v) = self.get(x).clone() {
            let folded = match op {
                UnOp::Not => !v,
                UnOp::Neg => (-(v as i64)) as u64,
                UnOp::ZExt32 => v as u32 as u64,
                UnOp::SExt32 => (v as u32 as i32) as i64 as u64,
                UnOp::ZExt16 => v as u16 as u64,
                UnOp::SExt16 => (v as u16 as i16) as i64 as u64,
                UnOp::ZExt8 => v as u8 as u64,
                UnOp::SExt8 => (v as u8 as i8) as i64 as u64,
            };
            return self.const_u64(folded);
        }
        if let Expr::UnOp(inner_op, inner_x) = self.get(x).clone() {
            if (op == UnOp::Not && inner_op == UnOp::Not)
                || (op == UnOp::Neg && inner_op == UnOp::Neg)
                || (op == UnOp::ZExt32 && inner_op == UnOp::ZExt32)
            {
                return inner_x;
            }
        }
        self.intern_raw(Expr::UnOp(op, x))
    }

    pub fn binop(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId) -> ExprId {
        if let (Expr::Const(a), Expr::Const(b)) = (self.get(lhs).clone(), self.get(rhs).clone()) {
            if let Some(folded) = eval_const_binop(op, a, b) {
                return self.const_u64(folded);
            }
        }

        // Fast algebraic identities at intern time.
        let r_const = match self.get(rhs) {
            Expr::Const(c) => Some(*c),
            _ => None,
        };
        let l_const = match self.get(lhs) {
            Expr::Const(c) => Some(*c),
            _ => None,
        };

        match (op, l_const, r_const) {
            (BinOp::Add | BinOp::Or | BinOp::Xor, Some(0), _) => return rhs,
            (BinOp::Add | BinOp::Sub | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Lsr | BinOp::Asr | BinOp::Ror, _, Some(0)) => {
                return lhs
            }
            (BinOp::Mul | BinOp::And, Some(0), _) | (BinOp::Mul | BinOp::And, _, Some(0)) => {
                return self.const_u64(0)
            }
            (BinOp::Mul, Some(1), _) => return rhs,
            (BinOp::Mul, _, Some(1)) => return lhs,
            (BinOp::And, Some(u64::MAX), _) => return rhs,
            (BinOp::And, _, Some(u64::MAX)) => return lhs,
            (BinOp::Or, Some(u64::MAX), _) | (BinOp::Or, _, Some(u64::MAX)) => {
                return self.const_u64(u64::MAX)
            }
            (BinOp::UDiv | BinOp::SDiv, _, Some(1)) => return lhs,
            _ => {}
        }

        if lhs == rhs {
            match op {
                BinOp::Xor | BinOp::Sub | BinOp::Ne | BinOp::Ult | BinOp::Slt => {
                    return self.const_u64(0)
                }
                BinOp::Eq | BinOp::Ule | BinOp::Sle => return self.const_u64(1),
                BinOp::And | BinOp::Or => return lhs,
                _ => {}
            }
        }

        // Push comparisons through Select(c, a, b) when both sides are comparable to collapse CFF CSEL dispatchers.
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Ult | BinOp::Ule | BinOp::Slt | BinOp::Sle) {
            if let Expr::Select(c, t, f) = self.get(lhs).clone() {
                let lt = self.binop(op, t, rhs);
                let lf = self.binop(op, f, rhs);
                return self.select(c, lt, lf);
            }
            if let Expr::Select(c, t, f) = self.get(rhs).clone() {
                let lt = self.binop(op, lhs, t);
                let lf = self.binop(op, lhs, f);
                return self.select(c, lt, lf);
            }
        }

        // Push linear/bitwise ops through Select(c, t, f) when the peer is Const so `base + (cond ? a : b)` collapses cleanly.
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Xor | BinOp::And | BinOp::Or) {
            if r_const.is_some() {
                if let Expr::Select(c, t, f) = self.get(lhs).clone() {
                    let lt = self.binop(op, t, rhs);
                    let lf = self.binop(op, f, rhs);
                    return self.select(c, lt, lf);
                }
            }
            if l_const.is_some() {
                if let Expr::Select(c, t, f) = self.get(rhs).clone() {
                    let lt = self.binop(op, lhs, t);
                    let lf = self.binop(op, lhs, f);
                    return self.select(c, lt, lf);
                }
            }
        }

        // Canonicalize simple (x + c1) + c2 -> x + (c1 + c2).
        if matches!(op, BinOp::Add | BinOp::Xor | BinOp::And | BinOp::Or) {
            if let (Some(c2), Expr::BinOp(inner_op, inner_x, inner_c)) = (r_const, self.get(lhs).clone()) {
                if inner_op == op {
                    if let Expr::Const(c1) = self.get(inner_c).clone() {
                        if let Some(combined) = eval_const_binop(op, c1, c2) {
                            let combined_id = self.const_u64(combined);
                            return self.binop(op, inner_x, combined_id);
                        }
                    }
                }
            }
        }

        self.intern_raw(Expr::BinOp(op, lhs, rhs))
    }

    pub fn select(&mut self, cond: ExprId, t_val: ExprId, f_val: ExprId) -> ExprId {
        if let Expr::Const(c) = self.get(cond) {
            return if *c != 0 { t_val } else { f_val };
        }
        if t_val == f_val {
            return t_val;
        }
        let is_bool_cond = matches!(
            self.get(cond),
            Expr::BinOp(BinOp::Eq | BinOp::Ne | BinOp::Ult | BinOp::Ule | BinOp::Slt | BinOp::Sle, _, _)
        );
        if is_bool_cond {
            if matches!((self.get(t_val), self.get(f_val)), (Expr::Const(1), Expr::Const(0))) {
                return cond;
            }
            if matches!((self.get(t_val), self.get(f_val)), (Expr::Const(0), Expr::Const(1))) {
                match self.get(cond).clone() {
                    Expr::BinOp(BinOp::Eq, a, b) => return self.binop(BinOp::Ne, a, b),
                    Expr::BinOp(BinOp::Ne, a, b) => return self.binop(BinOp::Eq, a, b),
                    _ => {
                        let one = self.const_u64(1);
                        return self.binop(BinOp::Xor, cond, one);
                    }
                }
            }
        }
        self.intern_raw(Expr::Select(cond, t_val, f_val))
    }

    pub fn collect_regs(&self, id: ExprId) -> u128 {
        fn rec(arena: &ExprArena, id: ExprId, memo: &mut HashMap<ExprId, u128>) -> u128 {
            if let Some(&m) = memo.get(&id) {
                return m;
            }
            let mask = match arena.get(id) {
                Expr::Const(_) | Expr::Temp(_) | Expr::Unknown(_) => 0,
                Expr::Reg(r) => r.bit_mask(),
                Expr::UnOp(_, a) | Expr::Load { addr: a, .. } => rec(arena, *a, memo),
                Expr::BinOp(_, a, b) => rec(arena, *a, memo) | rec(arena, *b, memo),
                Expr::Select(c, t, f) => rec(arena, *c, memo) | rec(arena, *t, memo) | rec(arena, *f, memo),
                Expr::Intrinsic { args, .. } => {
                    let mut m = 0u128;
                    for &arg in args {
                        m |= rec(arena, arg, memo);
                    }
                    m
                }
            };
            memo.insert(id, mask);
            mask
        }
        let mut memo = HashMap::new();
        rec(self, id, &mut memo)
    }

    pub fn collect_temps(&self, id: ExprId, out: &mut HashSet<u32>) {
        fn rec(arena: &ExprArena, id: ExprId, seen: &mut HashSet<ExprId>, out: &mut HashSet<u32>) {
            if !seen.insert(id) {
                return;
            }
            match arena.get(id) {
                Expr::Temp(t) => {
                    out.insert(*t);
                }
                Expr::UnOp(_, a) | Expr::Load { addr: a, .. } => rec(arena, *a, seen, out),
                Expr::BinOp(_, a, b) => {
                    rec(arena, *a, seen, out);
                    rec(arena, *b, seen, out);
                }
                Expr::Select(c, t, f) => {
                    rec(arena, *c, seen, out);
                    rec(arena, *t, seen, out);
                    rec(arena, *f, seen, out);
                }
                Expr::Intrinsic { args, .. } => {
                    for &arg in args {
                        rec(arena, arg, seen, out);
                    }
                }
                Expr::Const(_) | Expr::Reg(_) | Expr::Unknown(_) => {}
            }
        }
        let mut seen = HashSet::new();
        rec(self, id, &mut seen, out);
    }

    pub fn format_expr(&self, id: ExprId) -> String {
        fn fmt_rec(arena: &ExprArena, id: ExprId, depth: usize) -> String {
            if depth > 48 {
                return "...".to_string();
            }
            match arena.get(id) {
                Expr::Const(v) => {
                    if *v >= 16 {
                        format!("{v:#x}")
                    } else {
                        format!("{v}")
                    }
                }
                Expr::Reg(r) => r.to_string(),
                Expr::Temp(t) => format!("t{t}"),
                Expr::Unknown(s) => format!("unk({s})"),
                Expr::Load { addr, bytes, signed } => {
                    let ty = match (*bytes, *signed) {
                        (1, false) => "uint8_t",
                        (1, true) => "int8_t",
                        (2, false) => "uint16_t",
                        (2, true) => "int16_t",
                        (4, false) => "uint32_t",
                        (4, true) => "int32_t",
                        (8, true) => "int64_t",
                        _ => "uint64_t",
                    };
                    format!("*({ty}*)({})", fmt_rec(arena, *addr, depth + 1))
                }
                Expr::UnOp(op, a) => {
                    let inner = fmt_rec(arena, *a, depth + 1);
                    match op {
                        UnOp::Not => format!("~({inner})"),
                        UnOp::Neg => format!("-({inner})"),
                        UnOp::ZExt32 => format!("(uint32_t)({inner})"),
                        UnOp::SExt32 => format!("(int64_t)(int32_t)({inner})"),
                        UnOp::ZExt16 => format!("(uint16_t)({inner})"),
                        UnOp::SExt16 => format!("(int64_t)(int16_t)({inner})"),
                        UnOp::ZExt8 => format!("(uint8_t)({inner})"),
                        UnOp::SExt8 => format!("(int64_t)(int8_t)({inner})"),
                    }
                }
                Expr::BinOp(op, a, b) => {
                    let l = fmt_rec(arena, *a, depth + 1);
                    let r = fmt_rec(arena, *b, depth + 1);
                    let sym = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        BinOp::UDiv => "/u",
                        BinOp::SDiv => "/",
                        BinOp::And => "&",
                        BinOp::Or => "|",
                        BinOp::Xor => "^",
                        BinOp::Shl => "<<",
                        BinOp::Lsr => ">>",
                        BinOp::Asr => ">>s",
                        BinOp::Ror => "ror",
                        BinOp::Eq => "==",
                        BinOp::Ne => "!=",
                        BinOp::Ult => "<u",
                        BinOp::Ule => "<=u",
                        BinOp::Slt => "<s",
                        BinOp::Sle => "<=s",
                    };
                    format!("({l} {sym} {r})")
                }
                Expr::Select(c, t, f) => {
                    format!(
                        "({} ? {} : {})",
                        fmt_rec(arena, *c, depth + 1),
                        fmt_rec(arena, *t, depth + 1),
                        fmt_rec(arena, *f, depth + 1)
                    )
                }
                Expr::Intrinsic { op, args } => {
                    let rendered: Vec<String> = args
                        .iter()
                        .map(|&a| fmt_rec(arena, a, depth + 1))
                        .collect();
                    format!("{op}({})", rendered.join(", "))
                }
            }
        }
        fmt_rec(self, id, 0)
    }
}

pub fn eval_const_binop(op: BinOp, a: u64, b: u64) -> Option<u64> {
    let res = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::UDiv => {
            if b == 0 {
                return None;
            }
            a / b
        }
        BinOp::SDiv => {
            if b == 0 || (a as i64 == i64::MIN && b as i64 == -1) {
                return None;
            }
            ((a as i64) / (b as i64)) as u64
        }
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => a.wrapping_shl((b & 63) as u32),
        BinOp::Lsr => a.wrapping_shr((b & 63) as u32),
        BinOp::Asr => ((a as i64).wrapping_shr((b & 63) as u32)) as u64,
        BinOp::Ror => a.rotate_right((b & 63) as u32),
        BinOp::Eq => u64::from(a == b),
        BinOp::Ne => u64::from(a != b),
        BinOp::Ult => u64::from(a < b),
        BinOp::Ule => u64::from(a <= b),
        BinOp::Slt => u64::from((a as i64) < (b as i64)),
        BinOp::Sle => u64::from((a as i64) <= (b as i64)),
    };
    Some(res)
}

#[derive(Debug, Clone)]
pub enum Stmt {
    AssignReg { reg: Reg, val: ExprId, width: u8 },
    AssignTemp { temp: u32, val: ExprId },
    Store { addr: ExprId, val: ExprId, bytes: u8 },
    Call { target: ExprId, symbol: Option<String>, ins_addr: u64 },
    Comment(String),
}

#[derive(Debug, Clone)]
pub enum Terminator {
    Jump(u64),
    CondBranch {
        cond: ExprId,
        true_target: u64,
        false_target: u64,
    },
    IndirectBranch {
        target: ExprId,
        resolved_targets: Vec<u64>,
    },
    Switch {
        index: ExprId,
        cases: Vec<(u64, u64)>,
        default: Option<u64>,
    },
    Ret,
    Unreachable,
}

#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub id: u64,
    pub orig_addr: u64,
    pub ins_addrs: Vec<u64>,
    pub stmts: Vec<Stmt>,
    pub term: Terminator,
}

#[derive(Debug, Clone)]
pub struct CfgGraph {
    pub entry_id: u64,
    pub blocks: BTreeMap<u64, BasicBlock>,
}

impl CfgGraph {
    pub fn successors(term: &Terminator) -> Vec<u64> {
        match term {
            Terminator::Jump(t) => vec![*t],
            Terminator::CondBranch {
                true_target,
                false_target,
                ..
            } => {
                if true_target == false_target {
                    vec![*true_target]
                } else {
                    vec![*true_target, *false_target]
                }
            }
            Terminator::IndirectBranch { resolved_targets, .. } => resolved_targets.clone(),
            Terminator::Switch { cases, default, .. } => {
                let mut seen = HashSet::new();
                let mut out = Vec::with_capacity(cases.len() + 1);
                for &(_, tgt) in cases {
                    if seen.insert(tgt) {
                        out.push(tgt);
                    }
                }
                if let Some(d) = default {
                    if seen.insert(*d) {
                        out.push(*d);
                    }
                }
                out
            }
            Terminator::Ret | Terminator::Unreachable => Vec::new(),
        }
    }

    pub fn edge_count(&self) -> usize {
        self.blocks.values().map(|b| Self::successors(&b.term).len()).sum()
    }

    pub fn stmt_count(&self) -> usize {
        self.blocks.values().map(|b| b.stmts.len()).sum()
    }
}
