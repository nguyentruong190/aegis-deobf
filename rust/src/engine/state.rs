use std::collections::{BTreeMap, HashMap};

use crate::arm64::lift::{eval_cond_expr, FlagUpdate};
use crate::ir::mba::simplify_expr;
use crate::ir::{eval_const_binop, Expr, ExprArena, ExprId, Reg};
use crate::loader::BinaryImage;

pub const DEFAULT_STACK_BASE: u64 = 0x7FFF_0000_0000;
pub const STACK_WINDOW_LO: u64 = 0x7FFE_F000_0000;
pub const STACK_WINDOW_HI: u64 = 0x7FFF_1000_0000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallFrame {
    pub ret_addr: u64,
    pub callee_addr: u64,
    pub insns_executed: usize,
}

#[derive(Debug, Clone)]
pub struct AbstractState {
    pub regs: [ExprId; 32],
    pub v_lo: [ExprId; 32],
    pub v_hi: [ExprId; 32],
    pub flags: Option<FlagUpdate>,
    pub mem: BTreeMap<u64, u8>,
    pub sym_mem: HashMap<ExprId, (u8, ExprId)>,
    pub call_stack: Vec<CallFrame>,
}

impl AbstractState {
    pub fn new(arena: &mut ExprArena, init_regs: &[(Reg, u64)]) -> Self {
        let mut regs = [arena.const_u64(0); 32];
        for i in 0..31u8 {
            regs[i as usize] = arena.reg(Reg::X(i));
        }
        regs[31] = arena.const_u64(DEFAULT_STACK_BASE);

        let mut v_lo = [arena.const_u64(0); 32];
        let mut v_hi = [arena.const_u64(0); 32];
        for i in 0..32u8 {
            v_lo[i as usize] = arena.reg(Reg::VLo(i));
            v_hi[i as usize] = arena.reg(Reg::VHi(i));
        }

        for &(reg, val) in init_regs {
            match reg {
                Reg::X(n) if n < 31 => regs[n as usize] = arena.const_u64(val),
                Reg::Sp => regs[31] = arena.const_u64(val),
                Reg::VLo(n) if n < 32 => v_lo[n as usize] = arena.const_u64(val),
                Reg::VHi(n) if n < 32 => v_hi[n as usize] = arena.const_u64(val),
                _ => {}
            }
        }

        Self {
            regs,
            v_lo,
            v_hi,
            flags: None,
            mem: BTreeMap::new(),
            sym_mem: HashMap::new(),
            call_stack: Vec::new(),
        }
    }

    pub fn get_reg(&self, reg: Reg, arena: &mut ExprArena) -> ExprId {
        match reg {
            Reg::X(n) if n < 31 => self.regs[n as usize],
            Reg::Sp => self.regs[31],
            Reg::VLo(n) if n < 32 => self.v_lo[n as usize],
            Reg::VHi(n) if n < 32 => self.v_hi[n as usize],
            _ => arena.reg(reg),
        }
    }

    pub fn set_reg(&mut self, reg: Reg, val: ExprId) {
        match reg {
            Reg::X(n) if n < 31 => self.regs[n as usize] = val,
            Reg::Sp => self.regs[31] = val,
            Reg::VLo(n) if n < 32 => self.v_lo[n as usize] = val,
            Reg::VHi(n) if n < 32 => self.v_hi[n as usize] = val,
            _ => {}
        }
    }

    pub fn eval_expr(
        &self,
        id: ExprId,
        arena: &mut ExprArena,
        image: &BinaryImage,
        use_mba: bool,
    ) -> ExprId {
        fn rec(
            state: &AbstractState,
            id: ExprId,
            arena: &mut ExprArena,
            image: &BinaryImage,
            memo: &mut HashMap<ExprId, ExprId>,
        ) -> ExprId {
            if let Some(&res) = memo.get(&id) {
                return res;
            }
            let out = match arena.get(id).clone() {
                Expr::Const(_) | Expr::Temp(_) => id,
                Expr::Reg(r) => state.get_reg(r, arena),
                Expr::Unknown(ref tag) => {
                    if let Some(rest) = tag.strip_prefix("cc_") {
                        if let (Ok(code), Some(ref fl)) = (rest.parse::<u8>(), &state.flags) {
                            eval_cond_expr(arena, code, fl)
                        } else {
                            id
                        }
                    } else {
                        id
                    }
                }
                Expr::UnOp(op, a) => {
                    let ea = rec(state, a, arena, image, memo);
                    arena.unop(op, ea)
                }
                Expr::BinOp(op, a, b) => {
                    let ea = rec(state, a, arena, image, memo);
                    let eb = rec(state, b, arena, image, memo);
                    arena.binop(op, ea, eb)
                }
                Expr::Select(c, t, f) => {
                    let ec = rec(state, c, arena, image, memo);
                    let et = rec(state, t, arena, image, memo);
                    let ef = rec(state, f, arena, image, memo);
                    arena.select(ec, et, ef)
                }
                Expr::Load { addr, bytes, signed } => {
                    let ea = rec(state, addr, arena, image, memo);
                    state.read_mem(ea, bytes, signed, arena, image)
                }
                Expr::Intrinsic { op, args } => {
                    let eval_args: Vec<ExprId> = args
                        .into_iter()
                        .map(|a| rec(state, a, arena, image, memo))
                        .collect();
                    let const_vals: Option<Vec<u64>> = eval_args
                        .iter()
                        .map(|&a| match arena.get(a) {
                            Expr::Const(c) => Some(*c),
                            _ => None,
                        })
                        .collect();
                    if let Some(vals) = const_vals {
                        if let Some(folded) = eval_crypto_intrinsic(&op, &vals) {
                            arena.const_u64(folded)
                        } else {
                            arena.intrinsic(op, eval_args)
                        }
                    } else {
                        arena.intrinsic(op, eval_args)
                    }
                }
            };
            memo.insert(id, out);
            out
        }

        let mut memo = HashMap::new();
        let evaluated = rec(self, id, arena, image, &mut memo);
        if use_mba {
            simplify_expr(arena, evaluated)
        } else {
            evaluated
        }
    }

    pub fn eval_flag_update(
        &self,
        fl: &FlagUpdate,
        arena: &mut ExprArena,
        image: &BinaryImage,
        use_mba: bool,
    ) -> FlagUpdate {
        match *fl {
            FlagUpdate::Sub { lhs, rhs, bits } => FlagUpdate::Sub {
                lhs: self.eval_expr(lhs, arena, image, use_mba),
                rhs: self.eval_expr(rhs, arena, image, use_mba),
                bits,
            },
            FlagUpdate::Add { lhs, rhs, bits } => FlagUpdate::Add {
                lhs: self.eval_expr(lhs, arena, image, use_mba),
                rhs: self.eval_expr(rhs, arena, image, use_mba),
                bits,
            },
            FlagUpdate::Tst { lhs, rhs, bits } => FlagUpdate::Tst {
                lhs: self.eval_expr(lhs, arena, image, use_mba),
                rhs: self.eval_expr(rhs, arena, image, use_mba),
                bits,
            },
        }
    }

    pub fn write_mem(&mut self, addr: ExprId, val: ExprId, bytes: u8, arena: &ExprArena) -> bool {
        if let Expr::Const(va) = arena.get(addr) {
            let va = *va;
            if let Expr::Const(cv) = arena.get(val) {
                let raw = cv.to_le_bytes();
                for i in 0..usize::from(bytes) {
                    self.mem.insert(va.wrapping_add(i as u64), raw[i]);
                }
                self.sym_mem.remove(&addr);
            } else {
                for i in 0..usize::from(bytes) {
                    self.mem.remove(&va.wrapping_add(i as u64));
                }
                self.sym_mem.insert(addr, (bytes, val));
            }
            return is_internal_stack(va);
        }
        self.sym_mem.insert(addr, (bytes, val));
        false
    }

    pub fn read_mem(
        &self,
        addr: ExprId,
        bytes: u8,
        signed: bool,
        arena: &mut ExprArena,
        image: &BinaryImage,
    ) -> ExprId {
        if let Expr::Select(c, t, f) = arena.get(addr).clone() {
            let lt = self.read_mem(t, bytes, signed, arena, image);
            let lf = self.read_mem(f, bytes, signed, arena, image);
            if matches!(arena.get(lt), Expr::Const(_)) && matches!(arena.get(lf), Expr::Const(_)) {
                return arena.select(c, lt, lf);
            }
        }

        if let Some(&(sb, sval)) = self.sym_mem.get(&addr) {
            if sb == bytes {
                return sval;
            }
        }

        if let Expr::Const(va) = arena.get(addr).clone() {
            let mut buf = [0u8; 8];
            let n = usize::from(bytes).min(8);
            let mut all_overlay = true;
            for (idx, slot) in buf.iter_mut().take(n).enumerate() {
                if let Some(&b) = self.mem.get(&va.wrapping_add(idx as u64)) {
                    *slot = b;
                } else {
                    all_overlay = false;
                    break;
                }
            }
            if all_overlay {
                return arena.const_u64(decode_le(&buf[..n], signed));
            }
            if image.is_readonly(va) {
                if let Some(slice) = image.read_bytes(va, n) {
                    return arena.const_u64(decode_le(slice, signed));
                }
            }
        }

        arena.load(addr, bytes, signed)
    }

    pub fn ctx_hash(&self, arena: &ExprArena, vpc_reg: Option<Reg>) -> u64 {
        // FNV-1a over concrete GPR/SIMD values (+ explicit vpc_reg and call stack).
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        };
        for frame in &self.call_stack {
            mix(frame.callee_addr);
            mix(frame.ret_addr);
        }
        if let Some(vpc) = vpc_reg {
            let eid = match vpc {
                Reg::X(n) if n < 31 => self.regs[n as usize],
                Reg::Sp => self.regs[31],
                Reg::VLo(n) if n < 32 => self.v_lo[n as usize],
                Reg::VHi(n) if n < 32 => self.v_hi[n as usize],
                _ => self.regs[0],
            };
            if let Expr::Const(c) = arena.get(eid) {
                mix(c ^ (vpc.bit_mask() as u64));
                return h;
            }
        }
        for (idx, &eid) in self.regs.iter().enumerate() {
            if idx == 31 {
                continue;
            }
            if let Expr::Const(c) = arena.get(eid) {
                mix(((idx as u64) << 56) ^ (c & 0x00FF_FFFF_FFFF_FFFF));
            }
        }
        h
    }
}

pub fn is_internal_stack(addr: u64) -> bool {
    (STACK_WINDOW_LO..=STACK_WINDOW_HI).contains(&addr)
}

fn decode_le(slice: &[u8], signed: bool) -> u64 {
    match slice.len() {
        1 => {
            if signed {
                (slice[0] as i8) as i64 as u64
            } else {
                u64::from(slice[0])
            }
        }
        2 => {
            let v = u16::from_le_bytes([slice[0], slice[1]]);
            if signed {
                (v as i16) as i64 as u64
            } else {
                u64::from(v)
            }
        }
        4 => {
            let v = u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);
            if signed {
                (v as i32) as i64 as u64
            } else {
                u64::from(v)
            }
        }
        8 => u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]),
        _ => 0,
    }
}

const fn gf_mul_const(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    let mut i = 0;
    while i < 8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= 0x1b;
        }
        b >>= 1;
        i += 1;
    }
    p
}

const fn gf_inv_const(a: u8) -> u8 {
    if a == 0 {
        return 0;
    }
    // a^254 in GF(2^8)
    let mut acc = 1u8;
    let mut base = a;
    let mut exp = 254u8;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = gf_mul_const(acc, base);
        }
        base = gf_mul_const(base, base);
        exp >>= 1;
    }
    acc
}

const fn make_sbox() -> [u8; 256] {
    let mut box_arr = [0u8; 256];
    let mut i = 0usize;
    while i < 256 {
        let b = gf_inv_const(i as u8);
        let s = b
            ^ b.rotate_left(1)
            ^ b.rotate_left(2)
            ^ b.rotate_left(3)
            ^ b.rotate_left(4)
            ^ 0x63;
        box_arr[i] = s;
        i += 1;
    }
    box_arr
}

const fn make_inv_sbox(sbox: &[u8; 256]) -> [u8; 256] {
    let mut inv = [0u8; 256];
    let mut i = 0usize;
    while i < 256 {
        inv[sbox[i] as usize] = i as u8;
        i += 1;
    }
    inv
}

const AES_SBOX: [u8; 256] = make_sbox();
const AES_INV_SBOX: [u8; 256] = make_inv_sbox(&AES_SBOX);

fn bytes_from_pair(lo: u64, hi: u64) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&lo.to_le_bytes());
    out[8..16].copy_from_slice(&hi.to_le_bytes());
    out
}

fn pair_from_bytes(b: &[u8; 16]) -> (u64, u64) {
    let lo = u64::from_le_bytes(b[0..8].try_into().unwrap());
    let hi = u64::from_le_bytes(b[8..16].try_into().unwrap());
    (lo, hi)
}

fn aes_aese_pair(d_lo: u64, d_hi: u64, n_lo: u64, n_hi: u64) -> (u64, u64) {
    let state = bytes_from_pair(d_lo ^ n_lo, d_hi ^ n_hi);
    let mut out = [0u8; 16];
    for c in 0..4usize {
        for r in 0..4usize {
            let src = state[r + 4 * ((c + r) % 4)];
            out[r + 4 * c] = AES_SBOX[src as usize];
        }
    }
    pair_from_bytes(&out)
}

fn aes_aesd_pair(d_lo: u64, d_hi: u64, n_lo: u64, n_hi: u64) -> (u64, u64) {
    let state = bytes_from_pair(d_lo ^ n_lo, d_hi ^ n_hi);
    let mut out = [0u8; 16];
    for c in 0..4usize {
        for r in 0..4usize {
            let src = state[r + 4 * ((c + 4 - r) % 4)];
            out[r + 4 * c] = AES_INV_SBOX[src as usize];
        }
    }
    pair_from_bytes(&out)
}

fn aes_mix_columns_pair(n_lo: u64, n_hi: u64, inverse: bool) -> (u64, u64) {
    let state = bytes_from_pair(n_lo, n_hi);
    let mut out = [0u8; 16];
    for c in 0..4usize {
        let base = 4 * c;
        let (s0, s1, s2, s3) = (state[base], state[base + 1], state[base + 2], state[base + 3]);
        if !inverse {
            out[base] = gf_mul_const(2, s0) ^ gf_mul_const(3, s1) ^ s2 ^ s3;
            out[base + 1] = s0 ^ gf_mul_const(2, s1) ^ gf_mul_const(3, s2) ^ s3;
            out[base + 2] = s0 ^ s1 ^ gf_mul_const(2, s2) ^ gf_mul_const(3, s3);
            out[base + 3] = gf_mul_const(3, s0) ^ s1 ^ s2 ^ gf_mul_const(2, s3);
        } else {
            out[base] = gf_mul_const(14, s0) ^ gf_mul_const(11, s1) ^ gf_mul_const(13, s2) ^ gf_mul_const(9, s3);
            out[base + 1] = gf_mul_const(9, s0) ^ gf_mul_const(14, s1) ^ gf_mul_const(11, s2) ^ gf_mul_const(13, s3);
            out[base + 2] = gf_mul_const(13, s0) ^ gf_mul_const(9, s1) ^ gf_mul_const(14, s2) ^ gf_mul_const(11, s3);
            out[base + 3] = gf_mul_const(11, s0) ^ gf_mul_const(13, s1) ^ gf_mul_const(9, s2) ^ gf_mul_const(14, s3);
        }
    }
    pair_from_bytes(&out)
}

fn pmull_64(a: u64, b: u64) -> (u64, u64) {
    let mut lo = 0u64;
    let mut hi = 0u64;
    for i in 0..64u32 {
        if ((a >> i) & 1) != 0 {
            lo ^= b.wrapping_shl(i);
            if i > 0 {
                hi ^= b.wrapping_shr(64 - i);
            }
        }
    }
    (lo, hi)
}

fn eval_crypto_intrinsic(op: &str, args: &[u64]) -> Option<u64> {
    match (op, args) {
        ("aese_lo", [d_lo, d_hi, n_lo, n_hi]) => Some(aes_aese_pair(*d_lo, *d_hi, *n_lo, *n_hi).0),
        ("aese_hi", [d_lo, d_hi, n_lo, n_hi]) => Some(aes_aese_pair(*d_lo, *d_hi, *n_lo, *n_hi).1),
        ("aesd_lo", [d_lo, d_hi, n_lo, n_hi]) => Some(aes_aesd_pair(*d_lo, *d_hi, *n_lo, *n_hi).0),
        ("aesd_hi", [d_lo, d_hi, n_lo, n_hi]) => Some(aes_aesd_pair(*d_lo, *d_hi, *n_lo, *n_hi).1),
        ("aesmc_lo", [n_lo, n_hi]) => Some(aes_mix_columns_pair(*n_lo, *n_hi, false).0),
        ("aesmc_hi", [n_lo, n_hi]) => Some(aes_mix_columns_pair(*n_lo, *n_hi, false).1),
        ("aesimc_lo", [n_lo, n_hi]) => Some(aes_mix_columns_pair(*n_lo, *n_hi, true).0),
        ("aesimc_hi", [n_lo, n_hi]) => Some(aes_mix_columns_pair(*n_lo, *n_hi, true).1),
        ("pmull_lo", [a, b]) => Some(pmull_64(*a, *b).0),
        ("pmull_hi", [a, b]) => Some(pmull_64(*a, *b).1),
        _ => None,
    }
}

#[allow(dead_code)]
fn _keep_eval() {
    let _ = eval_const_binop;
}
