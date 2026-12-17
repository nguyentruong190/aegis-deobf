use std::collections::HashMap;
use std::time::{Duration, Instant};

use batsat::{lbool, Callbacks, Lit, Solver, SolverInterface, SolverOpts};
use serde::Serialize;

use super::mba::parse_expr_str;
use super::{BinOp, Expr, ExprArena, ExprId, UnOp};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PredicateVerdict {
    AlwaysTrue,
    AlwaysFalse,
    Unknown,
}

#[derive(Debug, Clone, Serialize)]
pub struct PredicateProveResult {
    pub predicate: String,
    pub verdict: PredicateVerdict,
    pub tier: &'static str,
    pub width_bits: u8,
    pub vars_count: usize,
    pub clauses_count: u64,
    pub elapsed_us: u128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KnownBits {
    pub zeros: u64,
    pub ones: u64,
}

fn width_mask(width_bits: u8) -> u64 {
    if width_bits >= 64 {
        u64::MAX
    } else if width_bits == 0 {
        0
    } else {
        (1u64 << width_bits) - 1
    }
}

impl KnownBits {
    fn unknown(mask: u64) -> Self {
        Self {
            zeros: !mask,
            ones: 0,
        }
    }

    fn const_val(v: u64, mask: u64) -> Self {
        let vm = v & mask;
        Self {
            zeros: (!vm) & mask | (!mask),
            ones: vm,
        }
    }

    fn truncate(self, mask: u64) -> Self {
        Self {
            zeros: (self.zeros & mask) | (!mask),
            ones: self.ones & mask,
        }
    }

    fn is_const(self) -> Option<u64> {
        if (self.zeros | self.ones) == u64::MAX {
            Some(self.ones)
        } else {
            None
        }
    }

    fn min_u(self, mask: u64) -> u64 {
        self.ones & mask
    }

    fn max_u(self, mask: u64) -> u64 {
        (!self.zeros) & mask
    }

    fn min_s(self, width_bits: u8) -> i64 {
        let w = width_bits.clamp(1, 64);
        let mask = width_mask(w);
        let sign = 1u64 << (w - 1);
        let mut v = self.ones & mask;
        if (self.zeros & sign) == 0 {
            v |= sign;
        }
        sign_extend_u64(v, w) as i64
    }

    fn max_s(self, width_bits: u8) -> i64 {
        let w = width_bits.clamp(1, 64);
        let mask = width_mask(w);
        let sign = 1u64 << (w - 1);
        let mut v = (!self.zeros) & mask;
        if (self.ones & sign) == 0 {
            v &= !sign;
        }
        sign_extend_u64(v, w) as i64
    }
}

fn sign_extend_u64(val: u64, width_bits: u8) -> u64 {
    if width_bits >= 64 {
        val
    } else {
        let shift = 64 - width_bits;
        (((val << shift) as i64) >> shift) as u64
    }
}

fn known_bits_add(a: KnownBits, b: KnownBits, mask: u64) -> KnownBits {
    let mut sum_z = 0u64;
    let mut sum_o = 0u64;
    let mut c_z = 1u8;
    let mut c_o = 0u8;
    for i in 0..64u32 {
        let bit = 1u64 << i;
        if (mask & bit) == 0 {
            sum_z |= bit;
            continue;
        }
        let az = u8::from((a.zeros & bit) != 0);
        let ao = u8::from((a.ones & bit) != 0);
        let bz = u8::from((b.zeros & bit) != 0);
        let bo = u8::from((b.ones & bit) != 0);
        let a_min = ao;
        let a_max = 1 - az;
        let b_min = bo;
        let b_max = 1 - bz;
        let c_min = c_o;
        let c_max = 1 - c_z;
        let s_min = a_min + b_min + c_min;
        let s_max = a_max + b_max + c_max;
        if a_min == a_max && b_min == b_max && c_min == c_max {
            if (s_min & 1) == 1 {
                sum_o |= bit;
            } else {
                sum_z |= bit;
            }
        }
        c_z = u8::from(s_max <= 1);
        c_o = u8::from(s_min >= 2);
    }
    KnownBits {
        zeros: sum_z,
        ones: sum_o,
    }
}

fn known_bits_mul(a: KnownBits, b: KnownBits, mask: u64) -> KnownBits {
    let tz_a = a.zeros.trailing_ones().min(64);
    let tz_b = b.zeros.trailing_ones().min(64);
    let tz = (tz_a + tz_b).min(64);
    let mut zeros = if tz == 64 { u64::MAX } else { (1u64 << tz) - 1 };
    let mut ones = 0u64;
    if tz < 64 && tz_a < 64 && tz_b < 64 {
        let a_one = (a.ones & (1u64 << tz_a)) != 0;
        let b_one = (b.ones & (1u64 << tz_b)) != 0;
        if a_one && b_one {
            ones |= 1u64 << tz;
        }
    }
    if let (Some(va), Some(vb)) = (a.is_const(), b.is_const()) {
        return KnownBits::const_val(va.wrapping_mul(vb), mask);
    }
    zeros |= !mask;
    ones &= mask;
    KnownBits { zeros, ones }
}

pub fn eval_known_bits(
    arena: &ExprArena,
    id: ExprId,
    width_bits: u8,
    memo: &mut HashMap<ExprId, KnownBits>,
) -> KnownBits {
    if let Some(&cached) = memo.get(&id) {
        return cached;
    }
    let w = width_bits.clamp(1, 64);
    let mask = width_mask(w);
    let res = match arena.get(id).clone() {
        Expr::Const(v) => KnownBits::const_val(v, mask),
        Expr::Reg(_)
        | Expr::Temp(_)
        | Expr::Unknown(_)
        | Expr::Load { .. }
        | Expr::Intrinsic { .. } => {
            KnownBits::unknown(mask)
        }
        Expr::UnOp(op, a) => {
            let ka = eval_known_bits(arena, a, w, memo);
            match op {
                UnOp::Not => KnownBits {
                    zeros: ka.ones,
                    ones: ka.zeros,
                }
                .truncate(mask),
                UnOp::Neg => {
                    let inverted = KnownBits {
                        zeros: ka.ones,
                        ones: ka.zeros,
                    }
                    .truncate(mask);
                    known_bits_add(inverted, KnownBits::const_val(1, mask), mask)
                }
                UnOp::ZExt32 => ka.truncate(mask & 0xFFFF_FFFF),
                UnOp::ZExt16 => ka.truncate(mask & 0xFFFF),
                UnOp::ZExt8 => ka.truncate(mask & 0xFF),
                UnOp::SExt32 | UnOp::SExt16 | UnOp::SExt8 => {
                    let src_bits: u8 = match op {
                        UnOp::SExt32 => 32,
                        UnOp::SExt16 => 16,
                        _ => 8,
                    };
                    if src_bits >= w {
                        ka.truncate(mask)
                    } else {
                        let lo_mask = width_mask(src_bits);
                        let hi_mask = mask & !lo_mask;
                        let sign_bit = 1u64 << (src_bits - 1);
                        let mut zeros = (ka.zeros & lo_mask) | !mask;
                        let mut ones = ka.ones & lo_mask;
                        if (ka.zeros & sign_bit) != 0 {
                            zeros |= hi_mask;
                        } else if (ka.ones & sign_bit) != 0 {
                            ones |= hi_mask;
                        }
                        KnownBits { zeros, ones }
                    }
                }
            }
        }
        Expr::BinOp(op, a, b) => {
            let ka = eval_known_bits(arena, a, w, memo);
            let kb = eval_known_bits(arena, b, w, memo);
            match op {
                BinOp::Add => known_bits_add(ka, kb, mask),
                BinOp::Sub => {
                    let neg_b = known_bits_add(
                        KnownBits {
                            zeros: kb.ones,
                            ones: kb.zeros,
                        }
                        .truncate(mask),
                        KnownBits::const_val(1, mask),
                        mask,
                    );
                    known_bits_add(ka, neg_b, mask)
                }
                BinOp::Mul => known_bits_mul(ka, kb, mask),
                BinOp::And => KnownBits {
                    zeros: ka.zeros | kb.zeros,
                    ones: ka.ones & kb.ones,
                }
                .truncate(mask),
                BinOp::Or => KnownBits {
                    zeros: ka.zeros & kb.zeros,
                    ones: ka.ones | kb.ones,
                }
                .truncate(mask),
                BinOp::Xor => KnownBits {
                    zeros: (ka.zeros & kb.zeros) | (ka.ones & kb.ones),
                    ones: (ka.zeros & kb.ones) | (ka.ones & kb.zeros),
                }
                .truncate(mask),
                BinOp::Shl => {
                    if let Some(sh) = kb.is_const() {
                        let s_eff = if w == 32 { (sh & 31) as u32 } else { (sh & 63) as u32 };
                        if s_eff >= 64 {
                            KnownBits::const_val(0, mask)
                        } else {
                            let low_zeros = if s_eff == 0 { 0 } else { (1u64 << s_eff) - 1 };
                            KnownBits {
                                zeros: (ka.zeros.wrapping_shl(s_eff)) | low_zeros,
                                ones: ka.ones.wrapping_shl(s_eff),
                            }
                            .truncate(mask)
                        }
                    } else {
                        KnownBits::unknown(mask)
                    }
                }
                BinOp::Lsr => {
                    if let Some(sh) = kb.is_const() {
                        let s_eff = if w == 32 { (sh & 31) as u32 } else { (sh & 63) as u32 };
                        let ka_m = ka.truncate(mask);
                        let top_zeros = !mask.wrapping_shr(s_eff);
                        KnownBits {
                            zeros: (ka_m.zeros & mask).wrapping_shr(s_eff) | top_zeros,
                            ones: ka_m.ones.wrapping_shr(s_eff),
                        }
                        .truncate(mask)
                    } else {
                        KnownBits::unknown(mask)
                    }
                }
                BinOp::Asr => {
                    if let (Some(va), Some(vb)) = (ka.is_const(), kb.is_const()) {
                        let sa = sign_extend_u64(va & mask, w) as i64;
                        let s_eff = if w == 32 { (vb & 31) as u32 } else { (vb & 63) as u32 };
                        KnownBits::const_val(sa.wrapping_shr(s_eff) as u64, mask)
                    } else {
                        KnownBits::unknown(mask)
                    }
                }
                BinOp::Ror => {
                    if let Some(sh) = kb.is_const() {
                        if w == 64 {
                            let s = (sh & 63) as u32;
                            KnownBits {
                                zeros: ka.zeros.rotate_right(s),
                                ones: ka.ones.rotate_right(s),
                            }
                        } else if w == 32 {
                            let s = (sh & 31) as u32;
                            KnownBits {
                                zeros: ((ka.zeros as u32).rotate_right(s)) as u64 | !mask,
                                ones: ((ka.ones as u32).rotate_right(s)) as u64,
                            }
                        } else {
                            KnownBits::unknown(mask)
                        }
                    } else {
                        KnownBits::unknown(mask)
                    }
                }
                BinOp::Eq => {
                    if (ka.ones & kb.zeros) != 0 || (ka.zeros & kb.ones) != 0 {
                        KnownBits::const_val(0, mask)
                    } else if a == b
                        || (ka.is_const().is_some() && ka.is_const() == kb.is_const())
                    {
                        KnownBits::const_val(1, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::Ne => {
                    if (ka.ones & kb.zeros) != 0 || (ka.zeros & kb.ones) != 0 {
                        KnownBits::const_val(1, mask)
                    } else if a == b
                        || (ka.is_const().is_some() && ka.is_const() == kb.is_const())
                    {
                        KnownBits::const_val(0, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::Ult => {
                    if ka.max_u(mask) < kb.min_u(mask) {
                        KnownBits::const_val(1, mask)
                    } else if ka.min_u(mask) >= kb.max_u(mask) {
                        KnownBits::const_val(0, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::Ule => {
                    if ka.max_u(mask) <= kb.min_u(mask) {
                        KnownBits::const_val(1, mask)
                    } else if ka.min_u(mask) > kb.max_u(mask) {
                        KnownBits::const_val(0, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::Slt => {
                    if ka.max_s(w) < kb.min_s(w) {
                        KnownBits::const_val(1, mask)
                    } else if ka.min_s(w) >= kb.max_s(w) {
                        KnownBits::const_val(0, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::Sle => {
                    if ka.max_s(w) <= kb.min_s(w) {
                        KnownBits::const_val(1, mask)
                    } else if ka.min_s(w) > kb.max_s(w) {
                        KnownBits::const_val(0, mask)
                    } else {
                        KnownBits {
                            zeros: !1u64,
                            ones: 0,
                        }
                    }
                }
                BinOp::UDiv | BinOp::SDiv => {
                    if let (Some(va), Some(vb)) = (ka.is_const(), kb.is_const()) {
                        if let Some(v) = super::eval_const_binop(op, va, vb) {
                            KnownBits::const_val(v, mask)
                        } else {
                            KnownBits::unknown(mask)
                        }
                    } else {
                        KnownBits::unknown(mask)
                    }
                }
            }
        }
        Expr::Select(c, t, f) => {
            let kc = eval_known_bits(arena, c, w, memo);
            if kc.ones != 0 {
                eval_known_bits(arena, t, w, memo)
            } else if kc.zeros == u64::MAX {
                eval_known_bits(arena, f, w, memo)
            } else {
                let kt = eval_known_bits(arena, t, w, memo);
                let kf = eval_known_bits(arena, f, w, memo);
                KnownBits {
                    zeros: kt.zeros & kf.zeros,
                    ones: kt.ones & kf.ones,
                }
                .truncate(mask)
            }
        }
    };
    memo.insert(id, res);
    res
}

fn collect_pure_bitwise_leaves(
    arena: &ExprArena,
    id: ExprId,
    leaves: &mut Vec<ExprId>,
) -> bool {
    match arena.get(id) {
        Expr::Const(_) => true,
        Expr::Reg(_)
        | Expr::Temp(_)
        | Expr::Unknown(_)
        | Expr::Load { .. }
        | Expr::Intrinsic { .. } => {
            if !leaves.contains(&id) {
                if leaves.len() >= 4 {
                    return false;
                }
                leaves.push(id);
            }
            true
        }
        Expr::UnOp(UnOp::Not | UnOp::ZExt32 | UnOp::ZExt16 | UnOp::ZExt8, a) => {
            collect_pure_bitwise_leaves(arena, *a, leaves)
        }
        Expr::BinOp(BinOp::And | BinOp::Or | BinOp::Xor, a, b) => {
            collect_pure_bitwise_leaves(arena, *a, leaves)
                && collect_pure_bitwise_leaves(arena, *b, leaves)
        }
        _ => false,
    }
}

fn eval_bitwise_tt_at_bit(
    arena: &ExprArena,
    id: ExprId,
    bit_idx: u8,
    leaves: &[ExprId],
) -> u16 {
    const LEAF_MASKS: [u16; 4] = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00];
    match arena.get(id) {
        Expr::Const(c) => {
            if ((c >> bit_idx) & 1) != 0 {
                0xFFFF
            } else {
                0x0000
            }
        }
        Expr::Reg(_)
        | Expr::Temp(_)
        | Expr::Unknown(_)
        | Expr::Load { .. }
        | Expr::Intrinsic { .. } => {
            let pos = leaves.iter().position(|&x| x == id).unwrap_or(0);
            LEAF_MASKS[pos]
        }
        Expr::UnOp(UnOp::Not, a) => !eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves),
        Expr::UnOp(UnOp::ZExt32, a) => {
            if bit_idx >= 32 {
                0
            } else {
                eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
            }
        }
        Expr::UnOp(UnOp::ZExt16, a) => {
            if bit_idx >= 16 {
                0
            } else {
                eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
            }
        }
        Expr::UnOp(UnOp::ZExt8, a) => {
            if bit_idx >= 8 {
                0
            } else {
                eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
            }
        }
        Expr::BinOp(BinOp::And, a, b) => {
            eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
                & eval_bitwise_tt_at_bit(arena, *b, bit_idx, leaves)
        }
        Expr::BinOp(BinOp::Or, a, b) => {
            eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
                | eval_bitwise_tt_at_bit(arena, *b, bit_idx, leaves)
        }
        Expr::BinOp(BinOp::Xor, a, b) => {
            eval_bitwise_tt_at_bit(arena, *a, bit_idx, leaves)
                ^ eval_bitwise_tt_at_bit(arena, *b, bit_idx, leaves)
        }
        _ => 0,
    }
}

fn try_truth_table_tier2(
    arena: &ExprArena,
    expr: ExprId,
    width_bits: u8,
) -> Option<(PredicateVerdict, usize)> {
    enum Mode {
        WantEqual(ExprId, ExprId),
        WantNotEqual(ExprId, ExprId),
        NonZero(ExprId),
    }

    let mode = match arena.get(expr) {
        Expr::BinOp(BinOp::Eq, a, b) => Mode::WantEqual(*a, *b),
        Expr::BinOp(BinOp::Ne, a, b) => Mode::WantNotEqual(*a, *b),
        _ => Mode::NonZero(expr),
    };

    let mut leaves = Vec::new();
    let (lhs, rhs_opt, invert) = match mode {
        Mode::WantEqual(a, b) => {
            if !collect_pure_bitwise_leaves(arena, a, &mut leaves)
                || !collect_pure_bitwise_leaves(arena, b, &mut leaves)
            {
                return None;
            }
            (a, Some(b), true)
        }
        Mode::WantNotEqual(a, b) => {
            if !collect_pure_bitwise_leaves(arena, a, &mut leaves)
                || !collect_pure_bitwise_leaves(arena, b, &mut leaves)
            {
                return None;
            }
            (a, Some(b), false)
        }
        Mode::NonZero(e) => {
            if !collect_pure_bitwise_leaves(arena, e, &mut leaves) {
                return None;
            }
            (e, None, false)
        }
    };

    let mut all_zero = true;
    let mut any_always_one = false;
    for bit_idx in 0..width_bits {
        let tt = match rhs_opt {
            Some(rhs) => {
                eval_bitwise_tt_at_bit(arena, lhs, bit_idx, &leaves)
                    ^ eval_bitwise_tt_at_bit(arena, rhs, bit_idx, &leaves)
            }
            None => eval_bitwise_tt_at_bit(arena, lhs, bit_idx, &leaves),
        };
        if tt != 0 {
            all_zero = false;
        }
        if tt == 0xFFFF {
            any_always_one = true;
        }
    }

    let verdict = if all_zero {
        if invert {
            PredicateVerdict::AlwaysTrue
        } else {
            PredicateVerdict::AlwaysFalse
        }
    } else if any_always_one {
        if invert {
            PredicateVerdict::AlwaysFalse
        } else {
            PredicateVerdict::AlwaysTrue
        }
    } else {
        PredicateVerdict::Unknown
    };
    Some((verdict, leaves.len()))
}

struct TimeoutCallbacks {
    deadline: Instant,
}

impl Callbacks for TimeoutCallbacks {
    fn stop(&self) -> bool {
        Instant::now() >= self.deadline
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Bit {
    Const(bool),
    Lit(Lit),
}

struct BitBlaster {
    solver: Solver<TimeoutCallbacks>,
    bv_cache: HashMap<(ExprId, usize), Vec<Bit>>,
    leaf_vars: HashMap<ExprId, Vec<Bit>>,
    width_bits: usize,
}

impl BitBlaster {
    fn new(width_bits: usize, timeout: Duration) -> Self {
        let cb = TimeoutCallbacks {
            deadline: Instant::now() + timeout,
        };
        Self {
            solver: Solver::new(SolverOpts::default(), cb),
            bv_cache: HashMap::new(),
            leaf_vars: HashMap::new(),
            width_bits,
        }
    }

    fn fresh_bit(&mut self) -> Lit {
        Lit::new(self.solver.new_var_default(), true)
    }

    fn fresh_bv(&mut self, bits: usize) -> Vec<Bit> {
        (0..bits).map(|_| Bit::Lit(self.fresh_bit())).collect()
    }

    fn bit_not(b: Bit) -> Bit {
        match b {
            Bit::Const(v) => Bit::Const(!v),
            Bit::Lit(l) => Bit::Lit(!l),
        }
    }

    fn bit_and(&mut self, a: Bit, b: Bit) -> Bit {
        match (a, b) {
            (Bit::Const(false), _) | (_, Bit::Const(false)) => Bit::Const(false),
            (Bit::Const(true), x) | (x, Bit::Const(true)) => x,
            (Bit::Lit(la), Bit::Lit(lb)) if la == lb => a,
            (Bit::Lit(la), Bit::Lit(lb)) if la == !lb => Bit::Const(false),
            (Bit::Lit(la), Bit::Lit(lb)) => {
                let z = self.fresh_bit();
                self.solver.add_clause_reuse(&mut vec![!z, la]);
                self.solver.add_clause_reuse(&mut vec![!z, lb]);
                self.solver.add_clause_reuse(&mut vec![z, !la, !lb]);
                Bit::Lit(z)
            }
        }
    }

    fn bit_or(&mut self, a: Bit, b: Bit) -> Bit {
        match (a, b) {
            (Bit::Const(true), _) | (_, Bit::Const(true)) => Bit::Const(true),
            (Bit::Const(false), x) | (x, Bit::Const(false)) => x,
            (Bit::Lit(la), Bit::Lit(lb)) if la == lb => a,
            (Bit::Lit(la), Bit::Lit(lb)) if la == !lb => Bit::Const(true),
            (Bit::Lit(la), Bit::Lit(lb)) => {
                let z = self.fresh_bit();
                self.solver.add_clause_reuse(&mut vec![z, !la]);
                self.solver.add_clause_reuse(&mut vec![z, !lb]);
                self.solver.add_clause_reuse(&mut vec![!z, la, lb]);
                Bit::Lit(z)
            }
        }
    }

    fn bit_xor(&mut self, a: Bit, b: Bit) -> Bit {
        match (a, b) {
            (Bit::Const(false), x) | (x, Bit::Const(false)) => x,
            (Bit::Const(true), x) | (x, Bit::Const(true)) => Self::bit_not(x),
            (Bit::Lit(la), Bit::Lit(lb)) if la == lb => Bit::Const(false),
            (Bit::Lit(la), Bit::Lit(lb)) if la == !lb => Bit::Const(true),
            (Bit::Lit(la), Bit::Lit(lb)) => {
                let z = self.fresh_bit();
                self.solver.add_clause_reuse(&mut vec![!z, !la, !lb]);
                self.solver.add_clause_reuse(&mut vec![!z, la, lb]);
                self.solver.add_clause_reuse(&mut vec![z, !la, lb]);
                self.solver.add_clause_reuse(&mut vec![z, la, !lb]);
                Bit::Lit(z)
            }
        }
    }

    fn bit_ite(&mut self, sel: Bit, t: Bit, f: Bit) -> Bit {
        if t == f {
            return t;
        }
        match sel {
            Bit::Const(true) => t,
            Bit::Const(false) => f,
            Bit::Lit(s) => match (t, f) {
                (Bit::Const(true), Bit::Const(false)) => sel,
                (Bit::Const(false), Bit::Const(true)) => Bit::Lit(!s),
                _ => {
                    let t_part = self.bit_and(sel, t);
                    let f_part = self.bit_and(Self::bit_not(sel), f);
                    self.bit_or(t_part, f_part)
                }
            },
        }
    }

    fn bv_const(val: u64, w: usize) -> Vec<Bit> {
        (0..w).map(|i| Bit::Const(((val >> i) & 1) != 0)).collect()
    }

    fn bv_add(&mut self, a: &[Bit], b: &[Bit], carry_in: Bit) -> Vec<Bit> {
        let w = a.len().min(b.len());
        let mut out = Vec::with_capacity(w);
        let mut carry = carry_in;
        for i in 0..w {
            let axorb = self.bit_xor(a[i], b[i]);
            let sum = self.bit_xor(axorb, carry);
            out.push(sum);
            if i + 1 < w {
                let ab = self.bit_and(a[i], b[i]);
                let c_ab = self.bit_and(carry, axorb);
                carry = self.bit_or(ab, c_ab);
            }
        }
        out
    }

    fn bv_mul(&mut self, a: &[Bit], b: &[Bit]) -> Vec<Bit> {
        let w = a.len().min(b.len());
        let mut acc = vec![Bit::Const(false); w];
        for (i, &ai) in a.iter().enumerate().take(w) {
            if ai == Bit::Const(false) {
                continue;
            }
            let row_len = w - i;
            let mut row = Vec::with_capacity(row_len);
            for j in 0..row_len {
                row.push(self.bit_and(ai, b[j]));
            }
            let sum = self.bv_add(&acc[i..w], &row, Bit::Const(false));
            for (k, bit) in sum.into_iter().enumerate() {
                acc[i + k] = bit;
            }
        }
        acc
    }

    fn bv_shl_var(&mut self, a: &[Bit], sh: &[Bit]) -> Vec<Bit> {
        let w = a.len();
        let mut cur = a.to_vec();
        let log_w = if w <= 32 { 5 } else { 6 };
        for stage in 0..log_w {
            if stage >= sh.len() {
                break;
            }
            let shift_amt = 1usize << stage;
            let mut shifted = Vec::with_capacity(w);
            for i in 0..w {
                let src = if i >= shift_amt {
                    cur[i - shift_amt]
                } else {
                    Bit::Const(false)
                };
                shifted.push(self.bit_ite(sh[stage], src, cur[i]));
            }
            cur = shifted;
        }
        cur
    }

    fn bv_shr_var(&mut self, a: &[Bit], sh: &[Bit], arithmetic: bool) -> Vec<Bit> {
        let w = a.len();
        let sign = if arithmetic { *a.last().unwrap_or(&Bit::Const(false)) } else { Bit::Const(false) };
        let mut cur = a.to_vec();
        let log_w = if w <= 32 { 5 } else { 6 };
        for stage in 0..log_w {
            if stage >= sh.len() {
                break;
            }
            let shift_amt = 1usize << stage;
            let mut shifted = Vec::with_capacity(w);
            for i in 0..w {
                let src = if i + shift_amt < w { cur[i + shift_amt] } else { sign };
                shifted.push(self.bit_ite(sh[stage], src, cur[i]));
            }
            cur = shifted;
        }
        cur
    }

    fn bv_ror_var(&mut self, a: &[Bit], sh: &[Bit]) -> Vec<Bit> {
        let w = a.len();
        let mut cur = a.to_vec();
        let log_w = if w <= 32 { 5 } else { 6 };
        for stage in 0..log_w {
            if stage >= sh.len() {
                break;
            }
            let shift_amt = (1usize << stage) % w.max(1);
            let mut shifted = Vec::with_capacity(w);
            for i in 0..w {
                let src = cur[(i + shift_amt) % w];
                shifted.push(self.bit_ite(sh[stage], src, cur[i]));
            }
            cur = shifted;
        }
        cur
    }

    fn bv_eq(&mut self, a: &[Bit], b: &[Bit]) -> Bit {
        let mut acc = Bit::Const(true);
        for (&bi_a, &bi_b) in a.iter().zip(b.iter()) {
            let x = self.bit_xor(bi_a, bi_b);
            let same = Self::bit_not(x);
            acc = self.bit_and(acc, same);
        }
        acc
    }

    fn bv_nonzero(&mut self, a: &[Bit]) -> Bit {
        let mut acc = Bit::Const(false);
        for &bit in a {
            acc = self.bit_or(acc, bit);
        }
        acc
    }

    fn bv_ult(&mut self, a: &[Bit], b: &[Bit]) -> Bit {
        // Unsigned a < b iff sub(a, b) borrows (MSB carry-out == 0 with carry_in == 1).
        let w = a.len().min(b.len());
        let mut carry = Bit::Const(true);
        for i in 0..w {
            let nb = Self::bit_not(b[i]);
            let axorb = self.bit_xor(a[i], nb);
            let ab = self.bit_and(a[i], nb);
            let c_ab = self.bit_and(carry, axorb);
            carry = self.bit_or(ab, c_ab);
        }
        Self::bit_not(carry)
    }

    fn bv_slt(&mut self, a: &[Bit], b: &[Bit]) -> Bit {
        if a.is_empty() || b.is_empty() {
            return Bit::Const(false);
        }
        let mut fa = a.to_vec();
        let mut fb = b.to_vec();
        let last = fa.len() - 1;
        fa[last] = Self::bit_not(fa[last]);
        fb[last] = Self::bit_not(fb[last]);
        self.bv_ult(&fa, &fb)
    }

    fn pad_to(mut v: Vec<Bit>, target_w: usize) -> Vec<Bit> {
        v.truncate(target_w);
        while v.len() < target_w {
            v.push(Bit::Const(false));
        }
        v
    }

    fn blast_bv(&mut self, arena: &ExprArena, id: ExprId, demand_w: usize) -> Vec<Bit> {
        let w = demand_w.max(1).min(self.width_bits);
        if let Some(cached) = self.bv_cache.get(&(id, w)) {
            return cached.clone();
        }
        let out = match arena.get(id).clone() {
            Expr::Const(v) => Self::bv_const(v, w),
            Expr::Reg(_)
            | Expr::Temp(_)
            | Expr::Unknown(_)
            | Expr::Load { .. }
            | Expr::Intrinsic { .. } => {
                let full_w = self.width_bits;
                let full = if let Some(existing) = self.leaf_vars.get(&id) {
                    existing.clone()
                } else {
                    let v = self.fresh_bv(full_w);
                    self.leaf_vars.insert(id, v.clone());
                    v
                };
                full[..w].to_vec()
            }
            Expr::UnOp(op, a) => match op {
                UnOp::Not => self
                    .blast_bv(arena, a, w)
                    .into_iter()
                    .map(Self::bit_not)
                    .collect(),
                UnOp::Neg => {
                    let ba: Vec<Bit> = self
                        .blast_bv(arena, a, w)
                        .into_iter()
                        .map(Self::bit_not)
                        .collect();
                    let zero = vec![Bit::Const(false); w];
                    self.bv_add(&ba, &zero, Bit::Const(true))
                }
                UnOp::ZExt32 | UnOp::ZExt16 | UnOp::ZExt8 => {
                    let src_w = match op {
                        UnOp::ZExt32 => 32,
                        UnOp::ZExt16 => 16,
                        _ => 8,
                    }
                    .min(w);
                    let lo = self.blast_bv(arena, a, src_w);
                    Self::pad_to(lo, w)
                }
                UnOp::SExt32 | UnOp::SExt16 | UnOp::SExt8 => {
                    let src_w = match op {
                        UnOp::SExt32 => 32,
                        UnOp::SExt16 => 16,
                        _ => 8,
                    }
                    .min(self.width_bits);
                    let mut lo = self.blast_bv(arena, a, src_w);
                    let sign = *lo.last().unwrap_or(&Bit::Const(false));
                    lo.truncate(w);
                    while lo.len() < w {
                        lo.push(sign);
                    }
                    lo
                }
            },
            Expr::BinOp(op, a, b) => match op {
                BinOp::Add => {
                    let ba = self.blast_bv(arena, a, w);
                    let bb = self.blast_bv(arena, b, w);
                    self.bv_add(&ba, &bb, Bit::Const(false))
                }
                BinOp::Sub => {
                    let ba = self.blast_bv(arena, a, w);
                    let bb: Vec<Bit> = self
                        .blast_bv(arena, b, w)
                        .into_iter()
                        .map(Self::bit_not)
                        .collect();
                    self.bv_add(&ba, &bb, Bit::Const(true))
                }
                BinOp::Mul => {
                    let ba = self.blast_bv(arena, a, w);
                    let bb = self.blast_bv(arena, b, w);
                    self.bv_mul(&ba, &bb)
                }
                BinOp::And => {
                    let eff_w = match (arena.get(a), arena.get(b)) {
                        (_, Expr::Const(m)) | (Expr::Const(m), _) => {
                            let used = (64 - m.leading_zeros() as usize).clamp(1, w);
                            used
                        }
                        _ => w,
                    };
                    let ba = self.blast_bv(arena, a, eff_w);
                    let bb = self.blast_bv(arena, b, eff_w);
                    let mut combined = Vec::with_capacity(w);
                    for i in 0..eff_w {
                        combined.push(self.bit_and(ba[i], bb[i]));
                    }
                    Self::pad_to(combined, w)
                }
                BinOp::Or => {
                    let ba = self.blast_bv(arena, a, w);
                    let bb = self.blast_bv(arena, b, w);
                    ba.into_iter()
                        .zip(bb)
                        .map(|(x, y)| self.bit_or(x, y))
                        .collect()
                }
                BinOp::Xor => {
                    let ba = self.blast_bv(arena, a, w);
                    let bb = self.blast_bv(arena, b, w);
                    ba.into_iter()
                        .zip(bb)
                        .map(|(x, y)| self.bit_xor(x, y))
                        .collect()
                }
                BinOp::Shl => {
                    if let Expr::Const(sh) = arena.get(b) {
                        let s = if self.width_bits <= 32 {
                            (*sh & 31) as usize
                        } else {
                            (*sh & 63) as usize
                        };
                        if s >= w {
                            vec![Bit::Const(false); w]
                        } else {
                            let need = w - s;
                            let ba = self.blast_bv(arena, a, need);
                            let mut out = vec![Bit::Const(false); s];
                            out.extend(ba);
                            out
                        }
                    } else {
                        let ba = self.blast_bv(arena, a, w);
                        let bb = self.blast_bv(arena, b, 6.min(self.width_bits));
                        self.bv_shl_var(&ba, &bb)
                    }
                }
                BinOp::Lsr => {
                    let fw = self.width_bits;
                    let ba = self.blast_bv(arena, a, fw);
                    let bb = self.blast_bv(arena, b, 6.min(fw));
                    let shifted = self.bv_shr_var(&ba, &bb, false);
                    shifted[..w].to_vec()
                }
                BinOp::Asr => {
                    let fw = self.width_bits;
                    let ba = self.blast_bv(arena, a, fw);
                    let bb = self.blast_bv(arena, b, 6.min(fw));
                    let shifted = self.bv_shr_var(&ba, &bb, true);
                    shifted[..w].to_vec()
                }
                BinOp::Ror => {
                    let fw = self.width_bits;
                    let ba = self.blast_bv(arena, a, fw);
                    let bb = self.blast_bv(arena, b, 6.min(fw));
                    let rot = self.bv_ror_var(&ba, &bb);
                    rot[..w].to_vec()
                }
                BinOp::Eq | BinOp::Ne | BinOp::Ult | BinOp::Ule | BinOp::Slt | BinOp::Sle => {
                    let bit = self.blast_cond(arena, id);
                    Self::pad_to(vec![bit], w)
                }
                BinOp::UDiv | BinOp::SDiv => {
                    if let (Expr::Const(va), Expr::Const(vb)) = (arena.get(a), arena.get(b)) {
                        if let Some(res) = super::eval_const_binop(op, *va, *vb) {
                            Self::bv_const(res, w)
                        } else {
                            self.fresh_bv(w)
                        }
                    } else {
                        // Uninterpreted over-approximation for symbolic division.
                        let full = if let Some(existing) = self.leaf_vars.get(&id) {
                            existing.clone()
                        } else {
                            let fv = self.fresh_bv(self.width_bits);
                            self.leaf_vars.insert(id, fv.clone());
                            fv
                        };
                        full[..w].to_vec()
                    }
                }
            },
            Expr::Select(c, t, f) => {
                let cond_bit = self.blast_cond(arena, c);
                let bt = self.blast_bv(arena, t, w);
                let bf = self.blast_bv(arena, f, w);
                bt.into_iter()
                    .zip(bf)
                    .map(|(tv, fv)| self.bit_ite(cond_bit, tv, fv))
                    .collect()
            }
        };
        self.bv_cache.insert((id, w), out.clone());
        out
    }

    fn blast_cond(&mut self, arena: &ExprArena, id: ExprId) -> Bit {
        let fw = self.width_bits;
        match arena.get(id).clone() {
            Expr::Const(v) => Bit::Const((v & width_mask(fw as u8)) != 0),
            Expr::BinOp(BinOp::Eq, a, b) => {
                // Fast check for `(x & M) == 0` where high bits of M are zero.
                if let Expr::Const(0) = arena.get(b) {
                    let bits = self.blast_bv(arena, a, fw);
                    let nz = self.bv_nonzero(&bits);
                    return Self::bit_not(nz);
                }
                if let Expr::Const(0) = arena.get(a) {
                    let bits = self.blast_bv(arena, b, fw);
                    let nz = self.bv_nonzero(&bits);
                    return Self::bit_not(nz);
                }
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                self.bv_eq(&ba, &bb)
            }
            Expr::BinOp(BinOp::Ne, a, b) => {
                if let Expr::Const(0) = arena.get(b) {
                    let bits = self.blast_bv(arena, a, fw);
                    return self.bv_nonzero(&bits);
                }
                if let Expr::Const(0) = arena.get(a) {
                    let bits = self.blast_bv(arena, b, fw);
                    return self.bv_nonzero(&bits);
                }
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                let eq = self.bv_eq(&ba, &bb);
                Self::bit_not(eq)
            }
            Expr::BinOp(BinOp::Ult, a, b) => {
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                self.bv_ult(&ba, &bb)
            }
            Expr::BinOp(BinOp::Ule, a, b) => {
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                let gt = self.bv_ult(&bb, &ba);
                Self::bit_not(gt)
            }
            Expr::BinOp(BinOp::Slt, a, b) => {
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                self.bv_slt(&ba, &bb)
            }
            Expr::BinOp(BinOp::Sle, a, b) => {
                let ba = self.blast_bv(arena, a, fw);
                let bb = self.blast_bv(arena, b, fw);
                let gt = self.bv_slt(&bb, &ba);
                Self::bit_not(gt)
            }
            _ => {
                let bits = self.blast_bv(arena, id, fw);
                self.bv_nonzero(&bits)
            }
        }
    }
}

fn is_ring_homomorphic(arena: &ExprArena, id: ExprId) -> bool {
    match arena.get(id) {
        Expr::Const(_)
        | Expr::Reg(_)
        | Expr::Temp(_)
        | Expr::Unknown(_)
        | Expr::Load { .. }
        | Expr::Intrinsic { .. } => true,
        Expr::UnOp(UnOp::Not | UnOp::Neg | UnOp::ZExt8 | UnOp::SExt8, a) => {
            is_ring_homomorphic(arena, *a)
        }
        Expr::BinOp(
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor,
            a,
            b,
        ) => is_ring_homomorphic(arena, *a) && is_ring_homomorphic(arena, *b),
        Expr::BinOp(BinOp::Shl, a, b) => {
            matches!(arena.get(*b), Expr::Const(_)) && is_ring_homomorphic(arena, *a)
        }
        _ => false,
    }
}

fn prove_eq_unsat_small_ring(arena: &ExprArena, a: ExprId, b: ExprId, ring_w: usize, timeout: Duration) -> Option<u64> {
    if !is_ring_homomorphic(arena, a) || !is_ring_homomorphic(arena, b) {
        return None;
    }
    let mut bb = BitBlaster::new(ring_w, timeout);
    let ba = bb.blast_bv(arena, a, ring_w);
    let bb_rhs = bb.blast_bv(arena, b, ring_w);
    let eq = bb.bv_eq(&ba, &bb_rhs);
    match eq {
        Bit::Const(false) => Some(bb.solver.num_clauses()),
        Bit::Const(true) => None,
        Bit::Lit(l) => {
            let res = bb.solver.solve_limited(&[l]);
            if res == lbool::FALSE {
                Some(bb.solver.num_clauses())
            } else {
                None
            }
        }
    }
}

pub fn prove_predicate_with_timeout(
    arena: &ExprArena,
    expr: ExprId,
    width_bits: u8,
    timeout: Duration,
) -> PredicateProveResult {
    let t0 = Instant::now();
    let w = width_bits.clamp(1, 64);
    let pred_str = arena.format_expr(expr);

    // Tier 1: KnownBits abstract domain
    let mut kb_memo = HashMap::new();
    let kb = eval_known_bits(arena, expr, w, &mut kb_memo);
    if kb.ones != 0 {
        return PredicateProveResult {
            predicate: pred_str,
            verdict: PredicateVerdict::AlwaysTrue,
            tier: "known_bits",
            width_bits: w,
            vars_count: 0,
            clauses_count: 0,
            elapsed_us: t0.elapsed().as_micros(),
        };
    }
    if kb.zeros == u64::MAX {
        return PredicateProveResult {
            predicate: pred_str,
            verdict: PredicateVerdict::AlwaysFalse,
            tier: "known_bits",
            width_bits: w,
            vars_count: 0,
            clauses_count: 0,
            elapsed_us: t0.elapsed().as_micros(),
        };
    }

    // Tier 2: Exact <= 4-variable bitwise truth-table synthesis
    if let Some((verdict, vars_count)) = try_truth_table_tier2(arena, expr, w) {
        if verdict != PredicateVerdict::Unknown {
            return PredicateProveResult {
                predicate: pred_str,
                verdict,
                tier: "truth_table",
                width_bits: w,
                vars_count,
                clauses_count: 0,
                elapsed_us: t0.elapsed().as_micros(),
            };
        }
    }

    // Tier 3a: Sound mod-2^k homomorphism UNSAT pre-check for `Eq`/`Ne`
    match arena.get(expr).clone() {
        Expr::BinOp(BinOp::Ne, a, b) => {
            for k in [4usize, 8] {
                if k <= w as usize {
                    if let Some(clauses) = prove_eq_unsat_small_ring(arena, a, b, k, Duration::from_millis(10)) {
                        return PredicateProveResult {
                            predicate: pred_str,
                            verdict: PredicateVerdict::AlwaysTrue,
                            tier: if k == 4 { "sat_mod16" } else { "sat_mod256" },
                            width_bits: w,
                            vars_count: 0,
                            clauses_count: clauses,
                            elapsed_us: t0.elapsed().as_micros(),
                        };
                    }
                }
            }
        }
        Expr::BinOp(BinOp::Eq, a, b) => {
            for k in [4usize, 8] {
                if k <= w as usize {
                    if let Some(clauses) = prove_eq_unsat_small_ring(arena, a, b, k, Duration::from_millis(10)) {
                        return PredicateProveResult {
                            predicate: pred_str,
                            verdict: PredicateVerdict::AlwaysFalse,
                            tier: if k == 4 { "sat_mod16" } else { "sat_mod256" },
                            width_bits: w,
                            vars_count: 0,
                            clauses_count: clauses,
                            elapsed_us: t0.elapsed().as_micros(),
                        };
                    }
                }
            }
        }
        _ => {}
    }

    // Tier 3b: Full-width batsat CDCL bit-blaster
    let mut bb = BitBlaster::new(w as usize, timeout);
    let cond = bb.blast_cond(arena, expr);
    let vars_count = bb.leaf_vars.len();
    let clauses_count = bb.solver.num_clauses();

    let verdict = match cond {
        Bit::Const(true) => PredicateVerdict::AlwaysTrue,
        Bit::Const(false) => PredicateVerdict::AlwaysFalse,
        Bit::Lit(l) => {
            if bb.solver.solve_limited(&[!l]) == lbool::FALSE {
                PredicateVerdict::AlwaysTrue
            } else if bb.solver.solve_limited(&[l]) == lbool::FALSE {
                PredicateVerdict::AlwaysFalse
            } else {
                PredicateVerdict::Unknown
            }
        }
    };

    PredicateProveResult {
        predicate: pred_str,
        verdict,
        tier: "batsat",
        width_bits: w,
        vars_count,
        clauses_count,
        elapsed_us: t0.elapsed().as_micros(),
    }
}

pub fn prove_predicate(arena: &ExprArena, expr: ExprId) -> PredicateProveResult {
    prove_predicate_with_timeout(arena, expr, 64, Duration::from_millis(80))
}

pub fn prove_predicate_str(input: &str, width_bits: u8) -> Result<PredicateProveResult, String> {
    let mut arena = ExprArena::new();
    let parsed = parse_expr_str(&mut arena, input)?;
    let simplified = super::mba::simplify_expr(&mut arena, parsed);
    Ok(prove_predicate_with_timeout(
        &arena,
        simplified,
        width_bits.clamp(1, 64),
        Duration::from_millis(250),
    ))
}
