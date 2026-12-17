use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand, SIMDSizeCode, ShiftStyle, SizeCode};

use crate::ir::{BinOp, ExprArena, ExprId, Reg, Stmt, UnOp};

#[derive(Debug, Clone)]
pub enum FlagUpdate {
    Sub { lhs: ExprId, rhs: ExprId, bits: u8 },
    Add { lhs: ExprId, rhs: ExprId, bits: u8 },
    Tst { lhs: ExprId, rhs: ExprId, bits: u8 },
    ConstNzcv(u8),
    CondCmp {
        cond_code: u8,
        fallback_nzcv: u8,
        lhs: ExprId,
        rhs: ExprId,
        bits: u8,
        is_add: bool,
    },
    CondCmpResolved {
        prior_cond: ExprId,
        inner: Box<FlagUpdate>,
        fallback_nzcv: u8,
    },
}

#[derive(Debug, Clone)]
pub enum BranchKind {
    Fallthrough,
    Jump(u64),
    Cond { cond_code: u8, target: u64 },
    ExprCond { cond_expr: ExprId, target: u64 },
    Indirect(ExprId),
    Call { target: u64 },
    IndirectCall(ExprId),
    Ret,
}

#[derive(Debug, Clone)]
pub struct LiftedInsn {
    pub stmts: Vec<Stmt>,
    pub flag_update: Option<FlagUpdate>,
    pub branch: BranchKind,
}

fn reg_from_gpr(num: u16, sp_is_31: bool) -> Option<Reg> {
    if num == 31 {
        if sp_is_31 { Some(Reg::Sp) } else { None }
    } else if num < 31 {
        Some(Reg::X(num as u8))
    } else {
        None
    }
}

fn read_gpr(arena: &mut ExprArena, sz: SizeCode, num: u16, sp_is_31: bool) -> ExprId {
    match reg_from_gpr(num, sp_is_31) {
        None => arena.const_u64(0),
        Some(r) => {
            let e = arena.reg(r);
            if sz == SizeCode::W {
                arena.unop(UnOp::ZExt32, e)
            } else {
                e
            }
        }
    }
}

fn write_gpr(arena: &mut ExprArena, sz: SizeCode, num: u16, sp_is_31: bool, val: ExprId, stmts: &mut Vec<Stmt>) {
    if let Some(r) = reg_from_gpr(num, sp_is_31) {
        let (final_val, width) = if sz == SizeCode::W {
            (arena.unop(UnOp::ZExt32, val), 32)
        } else {
            (val, 64)
        };
        stmts.push(Stmt::AssignReg {
            reg: r,
            val: final_val,
            width,
        });
    }
}

fn apply_shift(arena: &mut ExprArena, base: ExprId, sz: SizeCode, style: ShiftStyle, amt: u8) -> ExprId {
    let masked = if sz == SizeCode::W {
        arena.unop(UnOp::ZExt32, base)
    } else {
        base
    };
    let extended = match style {
        ShiftStyle::UXTB => arena.unop(UnOp::ZExt8, masked),
        ShiftStyle::UXTH => arena.unop(UnOp::ZExt16, masked),
        ShiftStyle::UXTW => arena.unop(UnOp::ZExt32, masked),
        ShiftStyle::SXTB => arena.unop(UnOp::SExt8, masked),
        ShiftStyle::SXTH => arena.unop(UnOp::SExt16, masked),
        ShiftStyle::SXTW => arena.unop(UnOp::SExt32, masked),
        _ => masked,
    };
    if amt == 0 {
        return extended;
    }
    let sh_amt = arena.const_u64(u64::from(amt));
    let shifted = match style {
        ShiftStyle::LSL
        | ShiftStyle::UXTB
        | ShiftStyle::UXTH
        | ShiftStyle::UXTW
        | ShiftStyle::UXTX
        | ShiftStyle::SXTB
        | ShiftStyle::SXTH
        | ShiftStyle::SXTW
        | ShiftStyle::SXTX => arena.binop(BinOp::Shl, extended, sh_amt),
        ShiftStyle::LSR => arena.binop(BinOp::Lsr, extended, sh_amt),
        ShiftStyle::ASR => {
            let s = if sz == SizeCode::W {
                arena.unop(UnOp::SExt32, extended)
            } else {
                extended
            };
            arena.binop(BinOp::Asr, s, sh_amt)
        }
        ShiftStyle::ROR => arena.binop(BinOp::Ror, extended, sh_amt),
    };
    if sz == SizeCode::W && matches!(style, ShiftStyle::LSL | ShiftStyle::LSR | ShiftStyle::ASR | ShiftStyle::ROR) {
        arena.unop(UnOp::ZExt32, shifted)
    } else {
        shifted
    }
}

fn eval_operand(arena: &mut ExprArena, op: &Operand, pc: u64, sp_for_reg: bool) -> ExprId {
    match *op {
        Operand::Register(sz, r) => read_gpr(arena, sz, r, sp_for_reg),
        Operand::RegisterOrSP(sz, r) => read_gpr(arena, sz, r, true),
        Operand::Immediate(v) => arena.const_u64(u64::from(v)),
        Operand::Imm16(v) => arena.const_u64(u64::from(v)),
        Operand::Imm64(v) => arena.const_u64(v),
        Operand::ImmShift(imm, shift) => {
            let shifted = (u64::from(imm)).wrapping_shl(u32::from(shift));
            arena.const_u64(shifted)
        }
        Operand::ImmShiftMSL(imm, shift) => {
            let lo_ones = if shift == 0 { 0 } else { (1u64 << shift) - 1 };
            arena.const_u64((u64::from(imm) << shift) | lo_ones)
        }
        Operand::PCOffset(off) => arena.const_u64(pc.wrapping_add_signed(off)),
        Operand::RegShift(style, amt, sz, r) => {
            let base = read_gpr(arena, sz, r, false);
            apply_shift(arena, base, sz, style, amt)
        }
        _ => arena.unknown(format!("operand:{op}")),
    }
}

fn resolve_mem_addr(
    arena: &mut ExprArena,
    op: &Operand,
    pc: u64,
    stmts: &mut Vec<Stmt>,
) -> (ExprId, Option<Stmt>) {
    match *op {
        Operand::RegPreIndex(base, off, writeback) => {
            let base_expr = read_gpr(arena, SizeCode::X, base, true);
            let off_expr = arena.const_u64(off as i64 as u64);
            let eff = arena.binop(BinOp::Add, base_expr, off_expr);
            if writeback {
                write_gpr(arena, SizeCode::X, base, true, eff, stmts);
            }
            (eff, None)
        }
        Operand::RegPostIndex(base, off) => {
            let base_expr = read_gpr(arena, SizeCode::X, base, true);
            let off_expr = arena.const_u64(off as i64 as u64);
            let updated = arena.binop(BinOp::Add, base_expr, off_expr);
            let mut wb = Vec::new();
            write_gpr(arena, SizeCode::X, base, true, updated, &mut wb);
            (base_expr, wb.into_iter().next())
        }
        Operand::RegPostIndexReg(base, idx) => {
            let base_expr = read_gpr(arena, SizeCode::X, base, true);
            let idx_expr = read_gpr(arena, SizeCode::X, idx, false);
            let updated = arena.binop(BinOp::Add, base_expr, idx_expr);
            let mut wb = Vec::new();
            write_gpr(arena, SizeCode::X, base, true, updated, &mut wb);
            (base_expr, wb.into_iter().next())
        }
        Operand::RegRegOffset(base, idx, idx_sz, style, amt) => {
            let base_expr = read_gpr(arena, SizeCode::X, base, true);
            let idx_val = read_gpr(arena, idx_sz, idx, false);
            let scaled = apply_shift(arena, idx_val, idx_sz, style, amt);
            (arena.binop(BinOp::Add, base_expr, scaled), None)
        }
        Operand::PCOffset(off) => (arena.const_u64(pc.wrapping_add_signed(off)), None),
        other => (eval_operand(arena, &other, pc, true), None),
    }
}

fn dest_size(op: &Operand) -> SizeCode {
    match op {
        Operand::Register(sz, _) | Operand::RegisterOrSP(sz, _) => *sz,
        _ => SizeCode::X,
    }
}

fn write_dest(arena: &mut ExprArena, dest: &Operand, val: ExprId, stmts: &mut Vec<Stmt>) {
    match *dest {
        Operand::Register(sz, r) => write_gpr(arena, sz, r, false, val, stmts),
        Operand::RegisterOrSP(sz, r) => write_gpr(arena, sz, r, true, val, stmts),
        _ => {}
    }
}

fn is_simd_op(op: &Operand) -> bool {
    matches!(
        op,
        Operand::SIMDRegister(..)
            | Operand::SIMDRegisterElements(..)
            | Operand::SIMDRegisterElementsLane(..)
    )
}

fn simd_size_bytes(sz: SIMDSizeCode) -> u8 {
    match sz {
        SIMDSizeCode::B => 1,
        SIMDSizeCode::H => 2,
        SIMDSizeCode::S => 4,
        SIMDSizeCode::D => 8,
        SIMDSizeCode::Q => 16,
    }
}

fn simd_reg_info(op: &Operand) -> Option<(u8, SIMDSizeCode, Option<(SIMDSizeCode, u8)>)> {
    match *op {
        Operand::SIMDRegister(vsz, r) => Some((r as u8, vsz, None)),
        Operand::SIMDRegisterElements(vsz, r, esz) => Some((r as u8, vsz, Some((esz, 0)))),
        Operand::SIMDRegisterElementsLane(vsz, r, esz, lane) => {
            Some((r as u8, vsz, Some((esz, lane))))
        }
        _ => None,
    }
}

fn read_simd_pair(arena: &mut ExprArena, op: &Operand) -> (ExprId, ExprId, SIMDSizeCode) {
    let Some((r, vsz, _)) = simd_reg_info(op) else {
        let u = arena.unknown(format!("simd_src:{op}"));
        let z = arena.const_u64(0);
        return (u, z, SIMDSizeCode::D);
    };
    let lo_raw = arena.reg(Reg::VLo(r));
    let lo = match vsz {
        SIMDSizeCode::B => arena.unop(UnOp::ZExt8, lo_raw),
        SIMDSizeCode::H => arena.unop(UnOp::ZExt16, lo_raw),
        SIMDSizeCode::S => arena.unop(UnOp::ZExt32, lo_raw),
        _ => lo_raw,
    };
    let hi = if vsz == SIMDSizeCode::Q {
        arena.reg(Reg::VHi(r))
    } else {
        arena.const_u64(0)
    };
    (lo, hi, vsz)
}

fn write_simd_pair(
    arena: &mut ExprArena,
    reg: u8,
    vsz: SIMDSizeCode,
    lo: ExprId,
    hi: ExprId,
    stmts: &mut Vec<Stmt>,
) {
    let masked_lo = match vsz {
        SIMDSizeCode::B => arena.unop(UnOp::ZExt8, lo),
        SIMDSizeCode::H => arena.unop(UnOp::ZExt16, lo),
        SIMDSizeCode::S => arena.unop(UnOp::ZExt32, lo),
        _ => lo,
    };
    let final_hi = if vsz == SIMDSizeCode::Q {
        hi
    } else {
        arena.const_u64(0)
    };
    stmts.push(Stmt::AssignReg {
        reg: Reg::VLo(reg),
        val: masked_lo,
        width: 64,
    });
    stmts.push(Stmt::AssignReg {
        reg: Reg::VHi(reg),
        val: final_hi,
        width: 64,
    });
}

fn read_simd_lane(
    arena: &mut ExprArena,
    reg: u8,
    esz: SIMDSizeCode,
    lane: u8,
    signed: bool,
) -> ExprId {
    let elem_bytes = simd_size_bytes(esz).min(8);
    let byte_off = lane.wrapping_mul(elem_bytes);
    let half = if byte_off < 8 {
        arena.reg(Reg::VLo(reg))
    } else {
        arena.reg(Reg::VHi(reg))
    };
    let bit_shift = u64::from((byte_off & 7) * 8);
    let shifted = if bit_shift == 0 {
        half
    } else {
        let sh = arena.const_u64(bit_shift);
        arena.binop(BinOp::Lsr, half, sh)
    };
    match (elem_bytes, signed) {
        (1, false) => arena.unop(UnOp::ZExt8, shifted),
        (1, true) => arena.unop(UnOp::SExt8, shifted),
        (2, false) => arena.unop(UnOp::ZExt16, shifted),
        (2, true) => arena.unop(UnOp::SExt16, shifted),
        (4, false) => arena.unop(UnOp::ZExt32, shifted),
        (4, true) => arena.unop(UnOp::SExt32, shifted),
        _ => shifted,
    }
}

fn insert_simd_lane(
    arena: &mut ExprArena,
    reg: u8,
    esz: SIMDSizeCode,
    lane: u8,
    val: ExprId,
    stmts: &mut Vec<Stmt>,
) {
    let elem_bytes = simd_size_bytes(esz).min(8);
    let byte_off = lane.wrapping_mul(elem_bytes);
    let target_reg = if byte_off < 8 {
        Reg::VLo(reg)
    } else {
        Reg::VHi(reg)
    };
    let bit_shift = u32::from((byte_off & 7) * 8);
    let elem_mask = if elem_bytes >= 8 {
        u64::MAX
    } else {
        (1u64 << (elem_bytes * 8)) - 1
    };
    let masked_val = if elem_bytes >= 8 {
        val
    } else {
        let m = arena.const_u64(elem_mask);
        arena.binop(BinOp::And, val, m)
    };
    let placed = if bit_shift == 0 {
        masked_val
    } else {
        let sh = arena.const_u64(u64::from(bit_shift));
        arena.binop(BinOp::Shl, masked_val, sh)
    };
    let new_half = if elem_bytes >= 8 {
        placed
    } else {
        let cur = arena.reg(target_reg);
        let clear = arena.const_u64(!(elem_mask.wrapping_shl(bit_shift)));
        let cleared = arena.binop(BinOp::And, cur, clear);
        arena.binop(BinOp::Or, cleared, placed)
    };
    stmts.push(Stmt::AssignReg {
        reg: target_reg,
        val: new_half,
        width: 64,
    });
}

fn replicate_elem_u64(val: u64, elem_bytes: u8) -> u64 {
    match elem_bytes {
        1 => {
            let b = val & 0xFF;
            let mut out = 0u64;
            for i in 0..8 {
                out |= b << (i * 8);
            }
            out
        }
        2 => {
            let h = val & 0xFFFF;
            h | (h << 16) | (h << 32) | (h << 48)
        }
        4 => {
            let w = val & 0xFFFF_FFFF;
            w | (w << 32)
        }
        _ => val,
    }
}

fn eval_simd_imm_pattern(op: &Operand, elem_sz: SIMDSizeCode, invert: bool) -> u64 {
    let raw_elem = match *op {
        Operand::Imm64(v) => v,
        Operand::ImmShift(imm, shift) => u64::from(imm).wrapping_shl(u32::from(shift)),
        Operand::ImmShiftMSL(imm, shift) => {
            let lo_ones = if shift == 0 { 0 } else { (1u64 << shift) - 1 };
            (u64::from(imm) << shift) | lo_ones
        }
        Operand::ImmediateDouble(d) => match elem_sz {
            SIMDSizeCode::S => u64::from((d as f32).to_bits()),
            SIMDSizeCode::H => {
                let bits = d.to_bits();
                let sign = (bits >> 48) & 0x8000;
                let exp = ((bits >> 52) & 0x7FF) as i32;
                let frac = (bits >> 42) & 0x3FF;
                if exp == 0 {
                    sign
                } else {
                    let h_exp = ((exp - 1023 + 15).clamp(0, 31) as u64) << 10;
                    sign | h_exp | frac
                }
            }
            _ => d.to_bits(),
        },
        _ => 0,
    };
    let elem = if invert { !raw_elem } else { raw_elem };
    replicate_elem_u64(elem, simd_size_bytes(elem_sz))
}

fn eval_nzcv_cond(cond_code: u8, nzcv: u8) -> u64 {
    let n = ((nzcv >> 3) & 1) != 0;
    let z = ((nzcv >> 2) & 1) != 0;
    let c = ((nzcv >> 1) & 1) != 0;
    let v = (nzcv & 1) != 0;
    let base = match cond_code >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        6 => !z && (n == v),
        _ => true,
    };
    let final_b = if (cond_code & 1) != 0 && (cond_code >> 1) != 7 {
        !base
    } else {
        base
    };
    u64::from(final_b)
}

pub fn eval_carry_expr(arena: &mut ExprArena, flag_update: &FlagUpdate) -> ExprId {
    match flag_update {
        FlagUpdate::Sub { lhs, rhs, bits } => {
            let (l, r) = if *bits == 32 {
                (arena.unop(UnOp::ZExt32, *lhs), arena.unop(UnOp::ZExt32, *rhs))
            } else {
                (*lhs, *rhs)
            };
            // Sub carry (C = !borrow) holds iff lhs >=u rhs.
            let lt = arena.binop(BinOp::Ult, l, r);
            let one = arena.const_u64(1);
            arena.binop(BinOp::Xor, lt, one)
        }
        FlagUpdate::Add { lhs, rhs, bits } => {
            let (l, r) = if *bits == 32 {
                (arena.unop(UnOp::ZExt32, *lhs), arena.unop(UnOp::ZExt32, *rhs))
            } else {
                (*lhs, *rhs)
            };
            let sum_raw = arena.binop(BinOp::Add, l, r);
            let sum = if *bits == 32 {
                arena.unop(UnOp::ZExt32, sum_raw)
            } else {
                sum_raw
            };
            arena.binop(BinOp::Ult, sum, l)
        }
        FlagUpdate::ConstNzcv(nzcv) => arena.const_u64(u64::from((*nzcv >> 1) & 1)),
        FlagUpdate::CondCmpResolved {
            prior_cond,
            inner,
            fallback_nzcv,
        } => {
            let tc = eval_carry_expr(arena, inner);
            let fc = arena.const_u64(u64::from((*fallback_nzcv >> 1) & 1));
            arena.select(*prior_cond, tc, fc)
        }
        FlagUpdate::Tst { .. } | FlagUpdate::CondCmp { .. } => arena.const_u64(0),
    }
}

pub fn eval_cond_expr(arena: &mut ExprArena, cond_code: u8, flag_update: &FlagUpdate) -> ExprId {
    let base = cond_code & 0xE;
    let invert = (cond_code & 1) != 0;
    let (lhs, rhs, bits, is_tst, is_add) = match flag_update {
        FlagUpdate::Sub { lhs, rhs, bits } => (*lhs, *rhs, *bits, false, false),
        FlagUpdate::Add { lhs, rhs, bits } => (*lhs, *rhs, *bits, false, true),
        FlagUpdate::Tst { lhs, rhs, bits } => (*lhs, *rhs, *bits, true, false),
        FlagUpdate::ConstNzcv(nzcv) => return arena.const_u64(eval_nzcv_cond(cond_code, *nzcv)),
        FlagUpdate::CondCmpResolved {
            prior_cond,
            inner,
            fallback_nzcv,
        } => {
            let t_cond = eval_cond_expr(arena, cond_code, inner);
            let f_cond = arena.const_u64(eval_nzcv_cond(cond_code, *fallback_nzcv));
            return arena.select(*prior_cond, t_cond, f_cond);
        }
        FlagUpdate::CondCmp { .. } => return arena.unknown(format!("cc_{cond_code}")),
    };

    if is_tst {
        let and_v = arena.binop(BinOp::And, lhs, rhs);
        let zero = arena.const_u64(0);
        let res = match cond_code {
            0 => arena.binop(BinOp::Eq, and_v, zero),  // EQ
            1 => arena.binop(BinOp::Ne, and_v, zero),  // NE
            14 | 15 => arena.const_u64(1),             // AL / NV
            _ => arena.unknown(format!("tst_cond_{cond_code}")),
        };
        return res;
    }

    let cmp_rhs = if is_add { arena.unop(UnOp::Neg, rhs) } else { rhs };
    let (l, r) = if bits == 32 {
        (arena.unop(UnOp::ZExt32, lhs), arena.unop(UnOp::ZExt32, cmp_rhs))
    } else {
        (lhs, cmp_rhs)
    };

    let raw = match base {
        0b0000 => return arena.binop(if invert { BinOp::Ne } else { BinOp::Eq }, l, r), // EQ / NE
        0b0010 => {
            // HS (unsigned >=) / LO (unsigned <)
            if invert {
                return arena.binop(BinOp::Ult, l, r);
            }
            let lt = arena.binop(BinOp::Ult, l, r);
            let one = arena.const_u64(1);
            return arena.binop(BinOp::Xor, lt, one);
        }
        0b1000 => {
            // HI (unsigned >) / LS (unsigned <=)
            if invert {
                return arena.binop(BinOp::Ule, l, r);
            }
            let le = arena.binop(BinOp::Ule, l, r);
            let one = arena.const_u64(1);
            return arena.binop(BinOp::Xor, le, one);
        }
        0b1010 => {
            // GE (signed >=) / LT (signed <)
            if invert {
                return arena.binop(BinOp::Slt, l, r);
            }
            let slt = arena.binop(BinOp::Slt, l, r);
            let one = arena.const_u64(1);
            return arena.binop(BinOp::Xor, slt, one);
        }
        0b1100 => {
            // GT (signed >) / LE (signed <=)
            if invert {
                return arena.binop(BinOp::Sle, l, r);
            }
            let sle = arena.binop(BinOp::Sle, l, r);
            let one = arena.const_u64(1);
            return arena.binop(BinOp::Xor, sle, one);
        }
        0b0100 => {
            // MI (negative) / PL (non-negative)
            let diff = arena.binop(BinOp::Sub, l, r);
            let sign_shift = arena.const_u64(u64::from(bits - 1));
            let bit = arena.binop(BinOp::Lsr, diff, sign_shift);
            let one = arena.const_u64(1);
            arena.binop(BinOp::And, bit, one)
        }
        0b1110 => return arena.const_u64(1), // AL / NV
        _ => return arena.unknown(format!("cond_{cond_code}")),
    };

    if invert {
        let one = arena.const_u64(1);
        arena.binop(BinOp::Xor, raw, one)
    } else {
        raw
    }
}

pub fn lift_instruction(pc: u64, inst: &Instruction, arena: &mut ExprArena) -> LiftedInsn {
    let mut stmts = Vec::new();
    let mut flag_update = None;
    let mut branch = BranchKind::Fallthrough;
    let ops = &inst.operands;

    match inst.opcode {
        Opcode::HINT
        | Opcode::ISB
        | Opcode::DSB(_)
        | Opcode::DMB(_)
        | Opcode::PRFM
        | Opcode::PRFUM
        | Opcode::PACIA
        | Opcode::PACIB
        | Opcode::PACDA
        | Opcode::PACDB
        | Opcode::AUTIA
        | Opcode::AUTIB
        | Opcode::AUTDA
        | Opcode::AUTDB
        | Opcode::PACIZA
        | Opcode::PACIZB
        | Opcode::PACDZA
        | Opcode::PACDZB
        | Opcode::AUTIZA
        | Opcode::AUTIZB
        | Opcode::AUTDZA
        | Opcode::AUTDZB
        | Opcode::XPACI
        | Opcode::XPACD
        | Opcode::XPACLRI
        | Opcode::PACGA
        | Opcode::PACIASP
        | Opcode::PACIAZ
        | Opcode::PACIA1716
        | Opcode::PACIA171615
        | Opcode::PACIASPPC
        | Opcode::PACNBIASPPC
        | Opcode::PACIBSP
        | Opcode::PACIBZ
        | Opcode::PACIB1716
        | Opcode::PACIB171615
        | Opcode::PACIBSPPC
        | Opcode::PACNBIBSPPC
        | Opcode::AUTIASP
        | Opcode::AUTIAZ
        | Opcode::AUTIA1716
        | Opcode::AUTIA171615
        | Opcode::AUTIASPPC
        | Opcode::AUTIASPPCR
        | Opcode::AUTIBSP
        | Opcode::AUTIBZ
        | Opcode::AUTIB1716
        | Opcode::AUTIB171615
        | Opcode::AUTIBSPPC
        | Opcode::AUTIBSPPCR
        | Opcode::PACM => {}

        Opcode::MOVZ => {
            let imm = eval_operand(arena, &ops[1], pc, false);
            write_dest(arena, &ops[0], imm, &mut stmts);
        }
        Opcode::MOVN => {
            let raw = match ops[1] {
                Operand::ImmShift(imm, shift) => !((u64::from(imm)).wrapping_shl(u32::from(shift))),
                _ => 0,
            };
            let v = arena.const_u64(raw);
            write_dest(arena, &ops[0], v, &mut stmts);
        }
        Opcode::MOVK => {
            let cur = eval_operand(arena, &ops[0], pc, false);
            if let Operand::ImmShift(imm, shift) = ops[1] {
                let clear_mask = arena.const_u64(!(0xFFFFu64.wrapping_shl(u32::from(shift))));
                let kept = arena.binop(BinOp::And, cur, clear_mask);
                let inserted = arena.const_u64((u64::from(imm)).wrapping_shl(u32::from(shift)));
                let combined = arena.binop(BinOp::Or, kept, inserted);
                write_dest(arena, &ops[0], combined, &mut stmts);
            }
        }
        Opcode::ADR => {
            let val = eval_operand(arena, &ops[1], pc, false);
            write_dest(arena, &ops[0], val, &mut stmts);
        }
        Opcode::ADRP => {
            let val = match ops[1] {
                Operand::PCOffset(off) => arena.const_u64((pc & !0xFFFu64).wrapping_add_signed(off)),
                _ => eval_operand(arena, &ops[1], pc, false),
            };
            write_dest(arena, &ops[0], val, &mut stmts);
        }

        Opcode::ADD | Opcode::ADDS => {
            let a = eval_operand(arena, &ops[1], pc, true);
            let b = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Add, a, b);
            write_dest(arena, &ops[0], res, &mut stmts);
            if inst.opcode == Opcode::ADDS {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                flag_update = Some(FlagUpdate::Add { lhs: a, rhs: b, bits });
            }
        }
        Opcode::SUB | Opcode::SUBS => {
            let a = eval_operand(arena, &ops[1], pc, true);
            let b = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Sub, a, b);
            write_dest(arena, &ops[0], res, &mut stmts);
            if inst.opcode == Opcode::SUBS {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                flag_update = Some(FlagUpdate::Sub { lhs: a, rhs: b, bits });
            }
        }
        Opcode::AND | Opcode::ANDS => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                    let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                    let (b_lo, b_hi, _) = read_simd_pair(arena, &ops[2]);
                    let r_lo = arena.binop(BinOp::And, a_lo, b_lo);
                    let r_hi = arena.binop(BinOp::And, a_hi, b_hi);
                    write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let b = eval_operand(arena, &ops[2], pc, false);
                let res = arena.binop(BinOp::And, a, b);
                write_dest(arena, &ops[0], res, &mut stmts);
                if inst.opcode == Opcode::ANDS {
                    let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                    flag_update = Some(FlagUpdate::Tst { lhs: a, rhs: b, bits });
                }
            }
        }
        Opcode::ORR => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, elem)) = simd_reg_info(&ops[0]) {
                    if matches!(ops[2], Operand::Nothing) {
                        let esz = elem.map_or(vsz, |(e, _)| e);
                        let pat = eval_simd_imm_pattern(&ops[1], esz, false);
                        let imm = arena.const_u64(pat);
                        let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[0]);
                        let r_lo = arena.binop(BinOp::Or, a_lo, imm);
                        let r_hi = arena.binop(BinOp::Or, a_hi, imm);
                        write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                    } else {
                        let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                        let (b_lo, b_hi, _) = read_simd_pair(arena, &ops[2]);
                        let r_lo = arena.binop(BinOp::Or, a_lo, b_lo);
                        let r_hi = arena.binop(BinOp::Or, a_hi, b_hi);
                        write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                    }
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let b = eval_operand(arena, &ops[2], pc, false);
                let res = arena.binop(BinOp::Or, a, b);
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::ORN => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                    let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                    let (b_lo, b_hi, _) = read_simd_pair(arena, &ops[2]);
                    let nb_lo = arena.unop(UnOp::Not, b_lo);
                    let nb_hi = arena.unop(UnOp::Not, b_hi);
                    let r_lo = arena.binop(BinOp::Or, a_lo, nb_lo);
                    let r_hi = arena.binop(BinOp::Or, a_hi, nb_hi);
                    write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let b = eval_operand(arena, &ops[2], pc, false);
                let nb = arena.unop(UnOp::Not, b);
                let res = arena.binop(BinOp::Or, a, nb);
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::NOT => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                    let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                    let r_lo = arena.unop(UnOp::Not, a_lo);
                    let r_hi = arena.unop(UnOp::Not, a_hi);
                    write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let res = arena.unop(UnOp::Not, a);
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::EOR => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                    let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                    let (b_lo, b_hi, _) = read_simd_pair(arena, &ops[2]);
                    let r_lo = arena.binop(BinOp::Xor, a_lo, b_lo);
                    let r_hi = arena.binop(BinOp::Xor, a_hi, b_hi);
                    write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let b = eval_operand(arena, &ops[2], pc, false);
                let res = arena.binop(BinOp::Xor, a, b);
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::EON => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let nb = arena.unop(UnOp::Not, b);
            let res = arena.binop(BinOp::Xor, a, nb);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::BIC | Opcode::BICS => {
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, elem)) = simd_reg_info(&ops[0]) {
                    if matches!(ops[2], Operand::Nothing) {
                        let esz = elem.map_or(vsz, |(e, _)| e);
                        let pat = eval_simd_imm_pattern(&ops[1], esz, true);
                        let imm = arena.const_u64(pat);
                        let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[0]);
                        let r_lo = arena.binop(BinOp::And, a_lo, imm);
                        let r_hi = arena.binop(BinOp::And, a_hi, imm);
                        write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                    } else {
                        let (a_lo, a_hi, _) = read_simd_pair(arena, &ops[1]);
                        let (b_lo, b_hi, _) = read_simd_pair(arena, &ops[2]);
                        let nb_lo = arena.unop(UnOp::Not, b_lo);
                        let nb_hi = arena.unop(UnOp::Not, b_hi);
                        let r_lo = arena.binop(BinOp::And, a_lo, nb_lo);
                        let r_hi = arena.binop(BinOp::And, a_hi, nb_hi);
                        write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
                    }
                }
            } else {
                let a = eval_operand(arena, &ops[1], pc, false);
                let b = eval_operand(arena, &ops[2], pc, false);
                let nb = arena.unop(UnOp::Not, b);
                let res = arena.binop(BinOp::And, a, nb);
                write_dest(arena, &ops[0], res, &mut stmts);
                if inst.opcode == Opcode::BICS {
                    let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                    flag_update = Some(FlagUpdate::Tst { lhs: a, rhs: nb, bits });
                }
            }
        }
        Opcode::BSL | Opcode::BIT | Opcode::BIF => {
            if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                let (d_lo, d_hi, _) = read_simd_pair(arena, &ops[0]);
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let (m_lo, m_hi, _) = read_simd_pair(arena, &ops[2]);
                let (sel_lo, sel_hi, t_lo, t_hi, f_lo, f_hi) = match inst.opcode {
                    Opcode::BSL => (d_lo, d_hi, n_lo, n_hi, m_lo, m_hi),
                    Opcode::BIT => (m_lo, m_hi, n_lo, n_hi, d_lo, d_hi),
                    _ => (m_lo, m_hi, d_lo, d_hi, n_lo, n_hi),
                };
                let nsel_lo = arena.unop(UnOp::Not, sel_lo);
                let nsel_hi = arena.unop(UnOp::Not, sel_hi);
                let a_lo = arena.binop(BinOp::And, sel_lo, t_lo);
                let b_lo = arena.binop(BinOp::And, nsel_lo, f_lo);
                let r_lo = arena.binop(BinOp::Or, a_lo, b_lo);
                let a_hi = arena.binop(BinOp::And, sel_hi, t_hi);
                let b_hi = arena.binop(BinOp::And, nsel_hi, f_hi);
                let r_hi = arena.binop(BinOp::Or, a_hi, b_hi);
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::MOVI | Opcode::MVNI => {
            if let Some((rd, vsz, elem)) = simd_reg_info(&ops[0]) {
                let esz = elem.map_or(vsz, |(e, _)| e);
                let pat = eval_simd_imm_pattern(&ops[1], esz, inst.opcode == Opcode::MVNI);
                let c = arena.const_u64(pat);
                write_simd_pair(arena, rd, vsz, c, c, &mut stmts);
            }
        }
        Opcode::FMOV => {
            match (ops[0], ops[1]) {
                (Operand::Register(..), Operand::SIMDRegister(..)) => {
                    let (src_lo, _, _) = read_simd_pair(arena, &ops[1]);
                    write_dest(arena, &ops[0], src_lo, &mut stmts);
                }
                (Operand::Register(..), Operand::SIMDRegisterElementsLane(_, vr, _, lane)) => {
                    let val = if lane == 1 {
                        arena.reg(Reg::VHi(vr as u8))
                    } else {
                        arena.reg(Reg::VLo(vr as u8))
                    };
                    write_dest(arena, &ops[0], val, &mut stmts);
                }
                (Operand::SIMDRegister(vsz, vd), Operand::Register(..)) => {
                    let src = eval_operand(arena, &ops[1], pc, false);
                    let zero = arena.const_u64(0);
                    write_simd_pair(arena, vd as u8, vsz, src, zero, &mut stmts);
                }
                (Operand::SIMDRegisterElementsLane(_, vd, _, lane), Operand::Register(..)) => {
                    let src = eval_operand(arena, &ops[1], pc, false);
                    let target = if lane == 1 { Reg::VHi(vd as u8) } else { Reg::VLo(vd as u8) };
                    stmts.push(Stmt::AssignReg { reg: target, val: src, width: 64 });
                }
                (Operand::SIMDRegister(vsz, vd), Operand::SIMDRegister(..)) => {
                    let (lo, _, _) = read_simd_pair(arena, &ops[1]);
                    let zero = arena.const_u64(0);
                    write_simd_pair(arena, vd as u8, vsz, lo, zero, &mut stmts);
                }
                (dest, Operand::ImmediateDouble(_)) if is_simd_op(&dest) => {
                    if let Some((rd, vsz, elem)) = simd_reg_info(&dest) {
                        let esz = elem.map_or(vsz, |(e, _)| e);
                        let pat = eval_simd_imm_pattern(&ops[1], esz, false);
                        let c = arena.const_u64(pat);
                        write_simd_pair(arena, rd, vsz, c, c, &mut stmts);
                    }
                }
                _ => {}
            }
        }
        Opcode::UMOV | Opcode::SMOV => {
            if let Operand::SIMDRegisterElementsLane(_, rn, esz, lane) = ops[1] {
                let signed = inst.opcode == Opcode::SMOV;
                let val = read_simd_lane(arena, rn as u8, esz, lane, signed);
                write_dest(arena, &ops[0], val, &mut stmts);
            }
        }
        Opcode::INS => {
            if let Operand::SIMDRegisterElementsLane(_, rd, esz, lane) = ops[0] {
                let val = match ops[1] {
                    Operand::Register(..) => eval_operand(arena, &ops[1], pc, false),
                    Operand::SIMDRegisterElementsLane(_, rn, esz2, lane2) => {
                        read_simd_lane(arena, rn as u8, esz2, lane2, false)
                    }
                    _ => arena.unknown(format!("ins_src:{inst}")),
                };
                insert_simd_lane(arena, rd as u8, esz, lane, val, &mut stmts);
            }
        }
        Opcode::DUP => {
            if let Some((rd, vsz, elem)) = simd_reg_info(&ops[0]) {
                let esz = elem.map_or(vsz, |(e, _)| e);
                let elem_bytes = simd_size_bytes(esz).min(8);
                let src = match ops[1] {
                    Operand::Register(..) => eval_operand(arena, &ops[1], pc, false),
                    Operand::SIMDRegisterElementsLane(_, rn, esz2, lane) => {
                        read_simd_lane(arena, rn as u8, esz2, lane, false)
                    }
                    _ => arena.unknown(format!("dup_src:{inst}")),
                };
                let lo = match elem_bytes {
                    1 => {
                        let b = arena.unop(UnOp::ZExt8, src);
                        let mul = arena.const_u64(0x0101_0101_0101_0101);
                        arena.binop(BinOp::Mul, b, mul)
                    }
                    2 => {
                        let h = arena.unop(UnOp::ZExt16, src);
                        let mul = arena.const_u64(0x0001_0001_0001_0001);
                        arena.binop(BinOp::Mul, h, mul)
                    }
                    4 => {
                        let w = arena.unop(UnOp::ZExt32, src);
                        let mul = arena.const_u64(0x0000_0001_0000_0001);
                        arena.binop(BinOp::Mul, w, mul)
                    }
                    _ => src,
                };
                write_simd_pair(arena, rd, vsz, lo, lo, &mut stmts);
            }
        }
        Opcode::AESE | Opcode::AESD => {
            if let (Some((rd, vsz, _)), Some(_)) = (simd_reg_info(&ops[0]), simd_reg_info(&ops[1])) {
                let (d_lo, d_hi, _) = read_simd_pair(arena, &ops[0]);
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let (lo_name, hi_name) = if inst.opcode == Opcode::AESE {
                    ("aese_lo", "aese_hi")
                } else {
                    ("aesd_lo", "aesd_hi")
                };
                let r_lo = arena.intrinsic(lo_name, vec![d_lo, d_hi, n_lo, n_hi]);
                let r_hi = arena.intrinsic(hi_name, vec![d_lo, d_hi, n_lo, n_hi]);
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::AESMC | Opcode::AESIMC => {
            if let (Some((rd, vsz, _)), Some(_)) = (simd_reg_info(&ops[0]), simd_reg_info(&ops[1])) {
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let (lo_name, hi_name) = if inst.opcode == Opcode::AESMC {
                    ("aesmc_lo", "aesmc_hi")
                } else {
                    ("aesimc_lo", "aesimc_hi")
                };
                let r_lo = arena.intrinsic(lo_name, vec![n_lo, n_hi]);
                let r_hi = arena.intrinsic(hi_name, vec![n_lo, n_hi]);
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::PMULL | Opcode::PMULL2 => {
            if let (Some((rd, vsz, _)), Some((rn, _, _)), Some((rm, _, _))) = (
                simd_reg_info(&ops[0]),
                simd_reg_info(&ops[1]),
                simd_reg_info(&ops[2]),
            ) {
                let (a, b) = if inst.opcode == Opcode::PMULL2 {
                    (arena.reg(Reg::VHi(rn)), arena.reg(Reg::VHi(rm)))
                } else {
                    (arena.reg(Reg::VLo(rn)), arena.reg(Reg::VLo(rm)))
                };
                let r_lo = arena.intrinsic("pmull_lo", vec![a, b]);
                let r_hi = arena.intrinsic("pmull_hi", vec![a, b]);
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::SHA256H | Opcode::SHA256H2 | Opcode::SHA256SU1 | Opcode::SHA1C | Opcode::SHA1P | Opcode::SHA1M | Opcode::SHA1SU0 => {
            if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                let (d_lo, d_hi, _) = read_simd_pair(arena, &ops[0]);
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let (m_lo, m_hi, _) = read_simd_pair(arena, &ops[2]);
                let base = match inst.opcode {
                    Opcode::SHA256H => "sha256h",
                    Opcode::SHA256H2 => "sha256h2",
                    Opcode::SHA256SU1 => "sha256su1",
                    Opcode::SHA1C => "sha1c",
                    Opcode::SHA1P => "sha1p",
                    Opcode::SHA1M => "sha1m",
                    _ => "sha1su0",
                };
                let r_lo = arena.intrinsic(format!("{base}_lo"), vec![d_lo, d_hi, n_lo, n_hi, m_lo, m_hi]);
                let r_hi = arena.intrinsic(format!("{base}_hi"), vec![d_lo, d_hi, n_lo, n_hi, m_lo, m_hi]);
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::SHA256SU0 | Opcode::SHA1SU1 | Opcode::SHA1H => {
            if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                let (d_lo, d_hi, _) = read_simd_pair(arena, &ops[0]);
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let base = match inst.opcode {
                    Opcode::SHA256SU0 => "sha256su0",
                    Opcode::SHA1SU1 => "sha1su1",
                    _ => "sha1h",
                };
                let r_lo = arena.intrinsic(format!("{base}_lo"), vec![d_lo, d_hi, n_lo, n_hi]);
                let r_hi = if inst.opcode == Opcode::SHA1H {
                    arena.const_u64(0)
                } else {
                    arena.intrinsic(format!("{base}_hi"), vec![d_lo, d_hi, n_lo, n_hi])
                };
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::MADD => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let ra = eval_operand(arena, &ops[3], pc, false);
            let prod = arena.binop(BinOp::Mul, rn, rm);
            let res = arena.binop(BinOp::Add, ra, prod);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::MSUB => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let ra = eval_operand(arena, &ops[3], pc, false);
            let prod = arena.binop(BinOp::Mul, rn, rm);
            let res = arena.binop(BinOp::Sub, ra, prod);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::MUL => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Mul, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::UDIV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::UDiv, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::SDIV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::SDiv, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::LSLV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Shl, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::LSRV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Lsr, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::ASRV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Asr, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::RORV => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Ror, rn, rm);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::ADC | Opcode::ADCS => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let c_in = arena.unknown("flag_c");
            let ab = arena.binop(BinOp::Add, a, b);
            let res = arena.binop(BinOp::Add, ab, c_in);
            write_dest(arena, &ops[0], res, &mut stmts);
            if inst.opcode == Opcode::ADCS {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                flag_update = Some(FlagUpdate::Add { lhs: a, rhs: b, bits });
            }
        }
        Opcode::SBC | Opcode::SBCS => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let c_in = arena.unknown("flag_c");
            let nb = arena.unop(UnOp::Not, b);
            let anb = arena.binop(BinOp::Add, a, nb);
            let res = arena.binop(BinOp::Add, anb, c_in);
            write_dest(arena, &ops[0], res, &mut stmts);
            if inst.opcode == Opcode::SBCS {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                flag_update = Some(FlagUpdate::Sub { lhs: a, rhs: b, bits });
            }
        }
        Opcode::CCMP | Opcode::CCMN => {
            if let (Operand::Immediate(nzcv), Operand::ConditionCode(cond_code)) = (ops[2], ops[3]) {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                let lhs = eval_operand(arena, &ops[0], pc, false);
                let rhs = eval_operand(arena, &ops[1], pc, false);
                flag_update = Some(FlagUpdate::CondCmp {
                    cond_code,
                    fallback_nzcv: nzcv as u8,
                    lhs,
                    rhs,
                    bits,
                    is_add: inst.opcode == Opcode::CCMN,
                });
            }
        }
        Opcode::UMULH | Opcode::SMULH => {
            let rn = eval_operand(arena, &ops[1], pc, false);
            let rm = eval_operand(arena, &ops[2], pc, false);
            let name = if inst.opcode == Opcode::UMULH { "umulh" } else { "smulh" };
            let res = arena.intrinsic(name, vec![rn, rm]);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::UMADDL | Opcode::UMSUBL | Opcode::SMADDL | Opcode::SMSUBL => {
            let rn_raw = eval_operand(arena, &ops[1], pc, false);
            let rm_raw = eval_operand(arena, &ops[2], pc, false);
            let ra = eval_operand(arena, &ops[3], pc, false);
            let is_signed = matches!(inst.opcode, Opcode::SMADDL | Opcode::SMSUBL);
            let (rn, rm) = if is_signed {
                (arena.unop(UnOp::SExt32, rn_raw), arena.unop(UnOp::SExt32, rm_raw))
            } else {
                (rn_raw, rm_raw)
            };
            let prod = arena.binop(BinOp::Mul, rn, rm);
            let res = if matches!(inst.opcode, Opcode::UMSUBL | Opcode::SMSUBL) {
                arena.binop(BinOp::Sub, ra, prod)
            } else {
                arena.binop(BinOp::Add, ra, prod)
            };
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::CLZ | Opcode::CLS | Opcode::RBIT | Opcode::REV | Opcode::REV32 | Opcode::REV16 => {
            if !is_simd_op(&ops[0]) {
                let sz = dest_size(&ops[0]);
                let src = eval_operand(arena, &ops[1], pc, false);
                let op_name = match (inst.opcode, sz) {
                    (Opcode::CLZ, SizeCode::W) => "clz32",
                    (Opcode::CLZ, SizeCode::X) => "clz64",
                    (Opcode::CLS, SizeCode::W) => "cls32",
                    (Opcode::CLS, SizeCode::X) => "cls64",
                    (Opcode::RBIT, SizeCode::W) => "rbit32",
                    (Opcode::RBIT, SizeCode::X) => "rbit64",
                    (Opcode::REV, SizeCode::W) => "rev32_w",
                    (Opcode::REV, SizeCode::X) => "rev64",
                    (Opcode::REV32, _) => "rev32_x",
                    (Opcode::REV16, SizeCode::W) => "rev16_w",
                    (Opcode::REV16, SizeCode::X) => "rev16_x",
                    _ => unreachable!(),
                };
                let res = arena.intrinsic(op_name, vec![src]);
                write_dest(arena, &ops[0], res, &mut stmts);
            } else {
                stmts.push(Stmt::Comment(format!("simd bitop @ {pc:#x}: {inst}")));
            }
        }
        Opcode::EXT => {
            if let (Some((rd, vsz, _)), Operand::Imm16(idx)) = (simd_reg_info(&ops[0]), ops[3]) {
                let (n_lo, n_hi, _) = read_simd_pair(arena, &ops[1]);
                let (m_lo, m_hi, _) = read_simd_pair(arena, &ops[2]);
                let idx_c = arena.const_u64(u64::from(idx));
                let vb_c = arena.const_u64(u64::from(simd_size_bytes(vsz)));
                let r_lo = arena.intrinsic("ext_lo", vec![n_lo, n_hi, m_lo, m_hi, idx_c, vb_c]);
                let r_hi = if vsz == SIMDSizeCode::Q {
                    arena.intrinsic("ext_hi", vec![n_lo, n_hi, m_lo, m_hi, idx_c, vb_c])
                } else {
                    arena.const_u64(0)
                };
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::TBL | Opcode::TBX => {
            if let (Some((rd, vsz, _)), Operand::SIMDRegisterGroup(_, tbl_r0, _, count)) =
                (simd_reg_info(&ops[0]), ops[1])
            {
                let (m_lo, m_hi, _) = read_simd_pair(arena, &ops[2]);
                let is_tbx = inst.opcode == Opcode::TBX;
                let mut args = vec![
                    arena.const_u64(u64::from(count)),
                    arena.const_u64(u64::from(simd_size_bytes(vsz))),
                ];
                if is_tbx {
                    let (d_lo, d_hi, _) = read_simd_pair(arena, &ops[0]);
                    args.push(d_lo);
                    args.push(d_hi);
                }
                args.push(m_lo);
                args.push(m_hi);
                for k in 0..count {
                    let reg_idx = ((tbl_r0 as u8).wrapping_add(k)) & 31;
                    args.push(arena.reg(Reg::VLo(reg_idx)));
                    args.push(arena.reg(Reg::VHi(reg_idx)));
                }
                let (lo_n, hi_n) = if is_tbx { ("tbx_lo", "tbx_hi") } else { ("tbl_lo", "tbl_hi") };
                let r_lo = arena.intrinsic(lo_n, args.clone());
                let r_hi = if vsz == SIMDSizeCode::Q {
                    arena.intrinsic(hi_n, args)
                } else {
                    arena.const_u64(0)
                };
                write_simd_pair(arena, rd, vsz, r_lo, r_hi, &mut stmts);
            }
        }
        Opcode::BFM => {
            let sz = dest_size(&ops[0]);
            let width = if sz == SizeCode::W { 32u32 } else { 64u32 };
            let width_mask = if width == 32 { 0xFFFF_FFFFu64 } else { u64::MAX };
            let dst_cur = eval_operand(arena, &ops[0], pc, false);
            let src = eval_operand(arena, &ops[1], pc, false);
            if let (Operand::Immediate(immr), Operand::Immediate(imms)) = (ops[2], ops[3]) {
                let res = if imms >= immr {
                    let span = imms - immr + 1;
                    if span >= width {
                        src
                    } else {
                        let span_mask = (1u64 << span) - 1;
                        let sh = arena.const_u64(u64::from(immr));
                        let extracted = arena.binop(BinOp::Lsr, src, sh);
                        let sm_id = arena.const_u64(span_mask);
                        let bits = arena.binop(BinOp::And, extracted, sm_id);
                        let clr_mask = arena.const_u64((!span_mask) & width_mask);
                        let kept = arena.binop(BinOp::And, dst_cur, clr_mask);
                        arena.binop(BinOp::Or, kept, bits)
                    }
                } else {
                    let lsb = width - immr;
                    let span = imms + 1;
                    let span_mask = if span >= 64 { u64::MAX } else { (1u64 << span) - 1 };
                    let sm_id = arena.const_u64(span_mask);
                    let src_bits = arena.binop(BinOp::And, src, sm_id);
                    let sh = arena.const_u64(u64::from(lsb));
                    let placed = arena.binop(BinOp::Shl, src_bits, sh);
                    let field_mask = span_mask.wrapping_shl(lsb) & width_mask;
                    let clr_mask = arena.const_u64((!field_mask) & width_mask);
                    let kept = arena.binop(BinOp::And, dst_cur, clr_mask);
                    arena.binop(BinOp::Or, kept, placed)
                };
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::UBFM | Opcode::SBFM => {
            let sz = dest_size(&ops[0]);
            let width = if sz == SizeCode::W { 32u32 } else { 64u32 };
            let src = eval_operand(arena, &ops[1], pc, false);
            if let (Operand::Immediate(immr), Operand::Immediate(imms)) = (ops[2], ops[3]) {
                let is_signed = inst.opcode == Opcode::SBFM;
                let res = if imms >= immr {
                    let span = imms - immr + 1;
                    let sh = arena.const_u64(u64::from(immr));
                    let shifted = arena.binop(BinOp::Lsr, src, sh);
                    if span >= width {
                        shifted
                    } else if !is_signed {
                        let mask = arena.const_u64((1u64 << span) - 1);
                        arena.binop(BinOp::And, shifted, mask)
                    } else {
                        match span {
                            8 => arena.unop(UnOp::SExt8, shifted),
                            16 => arena.unop(UnOp::SExt16, shifted),
                            32 => arena.unop(UnOp::SExt32, shifted),
                            _ => {
                                let shift_up = arena.const_u64(u64::from(64 - span));
                                let tmp = arena.binop(BinOp::Shl, shifted, shift_up);
                                arena.binop(BinOp::Asr, tmp, shift_up)
                            }
                        }
                    }
                } else {
                    let lsl_amt = width - immr;
                    let span = imms + 1;
                    let mask = arena.const_u64(if span >= 64 { u64::MAX } else { (1u64 << span) - 1 });
                    let masked = arena.binop(BinOp::And, src, mask);
                    let sh = arena.const_u64(u64::from(lsl_amt));
                    arena.binop(BinOp::Shl, masked, sh)
                };
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }
        Opcode::EXTR => {
            if let Operand::Immediate(lsb) = ops[3] {
                let rn = eval_operand(arena, &ops[1], pc, false);
                let rm = eval_operand(arena, &ops[2], pc, false);
                let res = if ops[1] == ops[2] {
                    let sh = arena.const_u64(u64::from(lsb));
                    arena.binop(BinOp::Ror, rm, sh)
                } else {
                    let sz_bits = if dest_size(&ops[0]) == SizeCode::W { 32u64 } else { 64u64 };
                    let sh_r = arena.const_u64(u64::from(lsb));
                    let sh_l = arena.const_u64(sz_bits.saturating_sub(u64::from(lsb)));
                    let lo = arena.binop(BinOp::Lsr, rm, sh_r);
                    let hi = arena.binop(BinOp::Shl, rn, sh_l);
                    arena.binop(BinOp::Or, hi, lo)
                };
                write_dest(arena, &ops[0], res, &mut stmts);
            }
        }

        Opcode::CSEL | Opcode::CSINC | Opcode::CSINV | Opcode::CSNEG => {
            if let Operand::ConditionCode(cond_code) = ops[3] {
                let rn = eval_operand(arena, &ops[1], pc, false);
                let mut rm = eval_operand(arena, &ops[2], pc, false);
                match inst.opcode {
                    Opcode::CSINC => {
                        let one = arena.const_u64(1);
                        rm = arena.binop(BinOp::Add, rm, one);
                    }
                    Opcode::CSINV => rm = arena.unop(UnOp::Not, rm),
                    Opcode::CSNEG => rm = arena.unop(UnOp::Neg, rm),
                    _ => {}
                }
                let cond_flag = arena.unknown(format!("cc_{cond_code}"));
                let sel = arena.select(cond_flag, rn, rm);
                write_dest(arena, &ops[0], sel, &mut stmts);
                // Preserve cond_code hint via comment only when symbolic; state.rs handles actual CSEL evaluation.
            }
        }

        Opcode::LDR
        | Opcode::LDUR
        | Opcode::LDRB
        | Opcode::LDURB
        | Opcode::LDRH
        | Opcode::LDURH
        | Opcode::LDRSW
        | Opcode::LDURSW
        | Opcode::LDRSB
        | Opcode::LDURSB
        | Opcode::LDRSH
        | Opcode::LDURSH
        | Opcode::LDAR
        | Opcode::LDARB
        | Opcode::LDARH
        | Opcode::LDLAR
        | Opcode::LDLARB
        | Opcode::LDLARH
        | Opcode::LDAPR
        | Opcode::LDAPRB
        | Opcode::LDAPRH
        | Opcode::LDXR
        | Opcode::LDXRB
        | Opcode::LDXRH
        | Opcode::LDAXR
        | Opcode::LDAXRB
        | Opcode::LDAXRH => {
            let (addr, post_wb) = resolve_mem_addr(arena, &ops[1], pc, &mut stmts);
            if is_simd_op(&ops[0]) {
                if let Some((rd, vsz, _)) = simd_reg_info(&ops[0]) {
                    if vsz == SIMDSizeCode::Q {
                        let lo = arena.load(addr, 8, false);
                        let off8 = arena.const_u64(8);
                        let addr_hi = arena.binop(BinOp::Add, addr, off8);
                        let hi = arena.load(addr_hi, 8, false);
                        write_simd_pair(arena, rd, vsz, lo, hi, &mut stmts);
                    } else {
                        let bytes = simd_size_bytes(vsz).min(8);
                        let lo = arena.load(addr, bytes, false);
                        let zero = arena.const_u64(0);
                        write_simd_pair(arena, rd, vsz, lo, zero, &mut stmts);
                    }
                }
            } else {
                let (bytes, signed) = match inst.opcode {
                    Opcode::LDRB | Opcode::LDURB | Opcode::LDARB | Opcode::LDLARB | Opcode::LDAPRB | Opcode::LDXRB | Opcode::LDAXRB => (1, false),
                    Opcode::LDRSB | Opcode::LDURSB => (1, true),
                    Opcode::LDRH | Opcode::LDURH | Opcode::LDARH | Opcode::LDLARH | Opcode::LDAPRH | Opcode::LDXRH | Opcode::LDAXRH => (2, false),
                    Opcode::LDRSH | Opcode::LDURSH => (2, true),
                    Opcode::LDRSW | Opcode::LDURSW => (4, true),
                    _ => (if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 }, false),
                };
                let loaded = arena.load(addr, bytes, signed);
                write_dest(arena, &ops[0], loaded, &mut stmts);
            }
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::LDP | Opcode::LDPSW | Opcode::LDNP | Opcode::LDXP | Opcode::LDAXP => {
            let (base_addr, post_wb) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            if is_simd_op(&ops[0]) {
                if let (Some((rt1, vsz, _)), Some((rt2, _, _))) = (simd_reg_info(&ops[0]), simd_reg_info(&ops[1])) {
                    if vsz == SIMDSizeCode::Q {
                        let o8 = arena.const_u64(8);
                        let o16 = arena.const_u64(16);
                        let o24 = arena.const_u64(24);
                        let a1 = arena.binop(BinOp::Add, base_addr, o8);
                        let a2 = arena.binop(BinOp::Add, base_addr, o16);
                        let a3 = arena.binop(BinOp::Add, base_addr, o24);
                        let l1_lo = arena.load(base_addr, 8, false);
                        let l1_hi = arena.load(a1, 8, false);
                        let l2_lo = arena.load(a2, 8, false);
                        let l2_hi = arena.load(a3, 8, false);
                        write_simd_pair(arena, rt1, vsz, l1_lo, l1_hi, &mut stmts);
                        write_simd_pair(arena, rt2, vsz, l2_lo, l2_hi, &mut stmts);
                    } else {
                        let elem_bytes = simd_size_bytes(vsz).min(8);
                        let off = arena.const_u64(u64::from(elem_bytes));
                        let addr2 = arena.binop(BinOp::Add, base_addr, off);
                        let l1 = arena.load(base_addr, elem_bytes, false);
                        let l2 = arena.load(addr2, elem_bytes, false);
                        let zero = arena.const_u64(0);
                        write_simd_pair(arena, rt1, vsz, l1, zero, &mut stmts);
                        write_simd_pair(arena, rt2, vsz, l2, zero, &mut stmts);
                    }
                }
            } else {
                let signed = inst.opcode == Opcode::LDPSW;
                let elem_bytes: u8 = if dest_size(&ops[0]) == SizeCode::W || signed { 4 } else { 8 };
                let off_expr = arena.const_u64(u64::from(elem_bytes));
                let addr2 = arena.binop(BinOp::Add, base_addr, off_expr);
                let l1 = arena.load(base_addr, elem_bytes, signed);
                let l2 = arena.load(addr2, elem_bytes, signed);
                write_dest(arena, &ops[0], l1, &mut stmts);
                write_dest(arena, &ops[1], l2, &mut stmts);
            }
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::STR
        | Opcode::STUR
        | Opcode::STRB
        | Opcode::STURB
        | Opcode::STRH
        | Opcode::STURH
        | Opcode::STRW
        | Opcode::STLR
        | Opcode::STLRB
        | Opcode::STLRH
        | Opcode::STLLR
        | Opcode::STLLRB
        | Opcode::STLLRH => {
            let (addr, post_wb) = resolve_mem_addr(arena, &ops[1], pc, &mut stmts);
            if is_simd_op(&ops[0]) {
                let (lo, hi, vsz) = read_simd_pair(arena, &ops[0]);
                if vsz == SIMDSizeCode::Q {
                    let o8 = arena.const_u64(8);
                    let addr_hi = arena.binop(BinOp::Add, addr, o8);
                    stmts.push(Stmt::Store { addr, val: lo, bytes: 8 });
                    stmts.push(Stmt::Store { addr: addr_hi, val: hi, bytes: 8 });
                } else {
                    let bytes = simd_size_bytes(vsz).min(8);
                    stmts.push(Stmt::Store { addr, val: lo, bytes });
                }
            } else {
                let val = eval_operand(arena, &ops[0], pc, false);
                let bytes = match inst.opcode {
                    Opcode::STRB | Opcode::STURB | Opcode::STLRB | Opcode::STLLRB => 1,
                    Opcode::STRH | Opcode::STURH | Opcode::STLRH | Opcode::STLLRH => 2,
                    Opcode::STRW => 4,
                    _ => if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 },
                };
                stmts.push(Stmt::Store { addr, val, bytes });
            }
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::STXR | Opcode::STXRB | Opcode::STXRH | Opcode::STLXR | Opcode::STLXRB | Opcode::STLXRH => {
            let val = eval_operand(arena, &ops[1], pc, false);
            let (addr, _) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            let bytes = match inst.opcode {
                Opcode::STXRB | Opcode::STLXRB => 1,
                Opcode::STXRH | Opcode::STLXRH => 2,
                _ => if dest_size(&ops[1]) == SizeCode::W { 4 } else { 8 },
            };
            stmts.push(Stmt::Store { addr, val, bytes });
            let ok = arena.const_u64(0);
            write_dest(arena, &ops[0], ok, &mut stmts);
        }
        Opcode::STXP | Opcode::STLXP => {
            let v1 = eval_operand(arena, &ops[1], pc, false);
            let v2 = eval_operand(arena, &ops[2], pc, false);
            let (base_addr, _) = resolve_mem_addr(arena, &ops[3], pc, &mut stmts);
            let elem_bytes: u8 = if dest_size(&ops[1]) == SizeCode::W { 4 } else { 8 };
            let off_expr = arena.const_u64(u64::from(elem_bytes));
            let addr2 = arena.binop(BinOp::Add, base_addr, off_expr);
            stmts.push(Stmt::Store { addr: base_addr, val: v1, bytes: elem_bytes });
            stmts.push(Stmt::Store { addr: addr2, val: v2, bytes: elem_bytes });
            let ok = arena.const_u64(0);
            write_dest(arena, &ops[0], ok, &mut stmts);
        }
        Opcode::CAS(_) | Opcode::CASB(_) | Opcode::CASH(_) => {
            let cmp_val = eval_operand(arena, &ops[0], pc, false);
            let new_val = eval_operand(arena, &ops[1], pc, false);
            let (addr, _) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            let bytes = match inst.opcode {
                Opcode::CASB(_) => 1,
                Opcode::CASH(_) => 2,
                _ => if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 },
            };
            let old_val = arena.load(addr, bytes, false);
            let eq = arena.binop(BinOp::Eq, old_val, cmp_val);
            let stored = arena.select(eq, new_val, old_val);
            stmts.push(Stmt::Store { addr, val: stored, bytes });
            write_dest(arena, &ops[0], old_val, &mut stmts);
        }
        Opcode::SWP(_) | Opcode::SWPB(_) | Opcode::SWPH(_) | Opcode::LDADD(_) | Opcode::LDADDB(_) | Opcode::LDADDH(_) | Opcode::LDCLR(_) | Opcode::LDCLRB(_) | Opcode::LDCLRH(_) | Opcode::LDEOR(_) | Opcode::LDEORB(_) | Opcode::LDEORH(_) | Opcode::LDSET(_) | Opcode::LDSETB(_) | Opcode::LDSETH(_) => {
            let src_val = eval_operand(arena, &ops[0], pc, false);
            let (addr, _) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            let bytes = match inst.opcode {
                Opcode::SWPB(_) | Opcode::LDADDB(_) | Opcode::LDCLRB(_) | Opcode::LDEORB(_) | Opcode::LDSETB(_) => 1,
                Opcode::SWPH(_) | Opcode::LDADDH(_) | Opcode::LDCLRH(_) | Opcode::LDEORH(_) | Opcode::LDSETH(_) => 2,
                _ => if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 },
            };
            let old_val = arena.load(addr, bytes, false);
            let new_mem = match inst.opcode {
                Opcode::SWP(_) | Opcode::SWPB(_) | Opcode::SWPH(_) => src_val,
                Opcode::LDADD(_) | Opcode::LDADDB(_) | Opcode::LDADDH(_) => arena.binop(BinOp::Add, old_val, src_val),
                Opcode::LDCLR(_) | Opcode::LDCLRB(_) | Opcode::LDCLRH(_) => {
                    let ns = arena.unop(UnOp::Not, src_val);
                    arena.binop(BinOp::And, old_val, ns)
                }
                Opcode::LDEOR(_) | Opcode::LDEORB(_) | Opcode::LDEORH(_) => arena.binop(BinOp::Xor, old_val, src_val),
                _ => arena.binop(BinOp::Or, old_val, src_val),
            };
            stmts.push(Stmt::Store { addr, val: new_mem, bytes });
            write_dest(arena, &ops[1], old_val, &mut stmts);
        }
        Opcode::STP | Opcode::STNP => {
            let (base_addr, post_wb) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            if is_simd_op(&ops[0]) {
                let (v1_lo, v1_hi, vsz) = read_simd_pair(arena, &ops[0]);
                let (v2_lo, v2_hi, _) = read_simd_pair(arena, &ops[1]);
                if vsz == SIMDSizeCode::Q {
                    let o8 = arena.const_u64(8);
                    let o16 = arena.const_u64(16);
                    let o24 = arena.const_u64(24);
                    let a1 = arena.binop(BinOp::Add, base_addr, o8);
                    let a2 = arena.binop(BinOp::Add, base_addr, o16);
                    let a3 = arena.binop(BinOp::Add, base_addr, o24);
                    stmts.push(Stmt::Store { addr: base_addr, val: v1_lo, bytes: 8 });
                    stmts.push(Stmt::Store { addr: a1, val: v1_hi, bytes: 8 });
                    stmts.push(Stmt::Store { addr: a2, val: v2_lo, bytes: 8 });
                    stmts.push(Stmt::Store { addr: a3, val: v2_hi, bytes: 8 });
                } else {
                    let elem_bytes = simd_size_bytes(vsz).min(8);
                    let off = arena.const_u64(u64::from(elem_bytes));
                    let addr2 = arena.binop(BinOp::Add, base_addr, off);
                    stmts.push(Stmt::Store { addr: base_addr, val: v1_lo, bytes: elem_bytes });
                    stmts.push(Stmt::Store { addr: addr2, val: v2_lo, bytes: elem_bytes });
                }
            } else {
                let v1 = eval_operand(arena, &ops[0], pc, false);
                let v2 = eval_operand(arena, &ops[1], pc, false);
                let elem_bytes: u8 = if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 };
                let off_expr = arena.const_u64(u64::from(elem_bytes));
                let addr2 = arena.binop(BinOp::Add, base_addr, off_expr);
                stmts.push(Stmt::Store {
                    addr: base_addr,
                    val: v1,
                    bytes: elem_bytes,
                });
                stmts.push(Stmt::Store {
                    addr: addr2,
                    val: v2,
                    bytes: elem_bytes,
                });
            }
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }

        Opcode::B => {
            if let Operand::PCOffset(off) = ops[0] {
                branch = BranchKind::Jump(pc.wrapping_add_signed(off));
            }
        }
        Opcode::Bcc(cond) | Opcode::BCcc(cond) => {
            if let Operand::PCOffset(off) = ops[0] {
                branch = BranchKind::Cond {
                    cond_code: cond,
                    target: pc.wrapping_add_signed(off),
                };
            }
        }
        Opcode::CBZ | Opcode::CBNZ => {
            if let Operand::PCOffset(off) = ops[1] {
                let reg_val = eval_operand(arena, &ops[0], pc, false);
                let zero = arena.const_u64(0);
                let cmp_op = if inst.opcode == Opcode::CBZ { BinOp::Eq } else { BinOp::Ne };
                branch = BranchKind::ExprCond {
                    cond_expr: arena.binop(cmp_op, reg_val, zero),
                    target: pc.wrapping_add_signed(off),
                };
            }
        }
        Opcode::TBZ | Opcode::TBNZ => {
            if let (Operand::Imm16(bit), Operand::PCOffset(off)) = (ops[1], ops[2]) {
                let reg_val = eval_operand(arena, &ops[0], pc, false);
                let mask = arena.const_u64(1u64.wrapping_shl(u32::from(bit & 63)));
                let masked = arena.binop(BinOp::And, reg_val, mask);
                let zero = arena.const_u64(0);
                let cmp_op = if inst.opcode == Opcode::TBZ { BinOp::Eq } else { BinOp::Ne };
                branch = BranchKind::ExprCond {
                    cond_expr: arena.binop(cmp_op, masked, zero),
                    target: pc.wrapping_add_signed(off),
                };
            }
        }
        Opcode::BR => {
            let tgt = eval_operand(arena, &ops[0], pc, false);
            branch = BranchKind::Indirect(tgt);
        }
        Opcode::BL => {
            if let Operand::PCOffset(off) = ops[0] {
                branch = BranchKind::Call {
                    target: pc.wrapping_add_signed(off),
                };
            }
        }
        Opcode::BLR => {
            let tgt = eval_operand(arena, &ops[0], pc, false);
            branch = BranchKind::IndirectCall(tgt);
        }
        Opcode::RET => {
            branch = BranchKind::Ret;
        }
        Opcode::SVC => {
            let imm = eval_operand(arena, &ops[0], pc, false);
            stmts.push(Stmt::Call {
                target: imm,
                symbol: Some("svc".to_string()),
                ins_addr: pc,
            });
            let ret_val = arena.unknown(format!("svc_ret_{pc:#x}"));
            write_gpr(arena, SizeCode::X, 0, false, ret_val, &mut stmts);
        }
        Opcode::BRK => {
            stmts.push(Stmt::Comment(format!("brk @ {pc:#x}: {inst}")));
        }
        _ => {
            stmts.push(Stmt::Comment(format!("unmodeled @ {pc:#x}: {inst}")));
        }
    }

    LiftedInsn {
        stmts,
        flag_update,
        branch,
    }
}
