use std::collections::{BTreeMap, HashMap};

use crate::arm64::lift::{eval_cond_expr, FlagUpdate};
use crate::ir::mba::simplify_expr;
use crate::ir::{eval_const_binop, Expr, ExprArena, ExprId, Reg};
use crate::loader::BinaryImage;

pub const DEFAULT_STACK_BASE: u64 = 0x7FFF_0000_0000;
pub const STACK_WINDOW_LO: u64 = 0x7FFE_F000_0000;
pub const STACK_WINDOW_HI: u64 = 0x7FFF_1000_0000;

#[derive(Debug, Clone)]
pub struct AbstractState {
    pub regs: [ExprId; 32],
    pub flags: Option<FlagUpdate>,
    pub mem: BTreeMap<u64, u8>,
    pub sym_mem: HashMap<ExprId, (u8, ExprId)>,
}

impl AbstractState {
    pub fn new(arena: &mut ExprArena, init_regs: &[(Reg, u64)]) -> Self {
        let mut regs = [arena.const_u64(0); 32];
        for i in 0..31u8 {
            regs[i as usize] = arena.reg(Reg::X(i));
        }
        regs[31] = arena.const_u64(DEFAULT_STACK_BASE);

        for &(reg, val) in init_regs {
            match reg {
                Reg::X(n) if n < 31 => regs[n as usize] = arena.const_u64(val),
                Reg::Sp => regs[31] = arena.const_u64(val),
                _ => {}
            }
        }

        Self {
            regs,
            flags: None,
            mem: BTreeMap::new(),
            sym_mem: HashMap::new(),
        }
    }

    pub fn get_reg(&self, reg: Reg, arena: &mut ExprArena) -> ExprId {
        match reg {
            Reg::X(n) if n < 31 => self.regs[n as usize],
            Reg::Sp => self.regs[31],
            _ => arena.reg(reg),
        }
    }

    pub fn set_reg(&mut self, reg: Reg, val: ExprId) {
        match reg {
            Reg::X(n) if n < 31 => self.regs[n as usize] = val,
            Reg::Sp => self.regs[31] = val,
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
        // FNV-1a over concrete GPR values (+ explicit vpc_reg if provided).
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        };
        if let Some(vpc) = vpc_reg {
            let idx = match vpc {
                Reg::X(n) if n < 31 => n as usize,
                Reg::Sp => 31,
                _ => 0,
            };
            if let Expr::Const(c) = arena.get(self.regs[idx]) {
                mix(c ^ (idx as u64));
                return h;
            }
        }
        for (idx, &eid) in self.regs.iter().enumerate() {
            if idx == 31 {
                continue;
            }
            if let Expr::Const(c) = arena.get(eid) {
                mix((idx as u64) << 56 | (c & 0x00FF_FFFF_FFFF_FFFF));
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

#[allow(dead_code)]
fn _keep_eval() {
    let _ = eval_const_binop;
}
