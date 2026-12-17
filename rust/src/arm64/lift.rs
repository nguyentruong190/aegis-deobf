use yaxpeax_arm::armv8::a64::{Instruction, Opcode, Operand, ShiftStyle, SizeCode};

use crate::ir::{BinOp, ExprArena, ExprId, Reg, Stmt, UnOp};

#[derive(Debug, Clone)]
pub enum FlagUpdate {
    Sub { lhs: ExprId, rhs: ExprId, bits: u8 },
    Add { lhs: ExprId, rhs: ExprId, bits: u8 },
    Tst { lhs: ExprId, rhs: ExprId, bits: u8 },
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

pub fn eval_cond_expr(arena: &mut ExprArena, cond_code: u8, flag_update: &FlagUpdate) -> ExprId {
    let base = cond_code & 0xE;
    let invert = (cond_code & 1) != 0;
    let (lhs, rhs, bits, is_tst, is_add) = match flag_update {
        FlagUpdate::Sub { lhs, rhs, bits } => (*lhs, *rhs, *bits, false, false),
        FlagUpdate::Add { lhs, rhs, bits } => (*lhs, *rhs, *bits, false, true),
        FlagUpdate::Tst { lhs, rhs, bits } => (*lhs, *rhs, *bits, true, false),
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
        Opcode::HINT | Opcode::ISB | Opcode::DSB(_) | Opcode::DMB(_) | Opcode::PRFM | Opcode::PRFUM => {}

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
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::And, a, b);
            write_dest(arena, &ops[0], res, &mut stmts);
            if inst.opcode == Opcode::ANDS {
                let bits = if dest_size(&ops[0]) == SizeCode::W { 32 } else { 64 };
                flag_update = Some(FlagUpdate::Tst { lhs: a, rhs: b, bits });
            }
        }
        Opcode::ORR => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Or, a, b);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::ORN => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let nb = arena.unop(UnOp::Not, b);
            let res = arena.binop(BinOp::Or, a, nb);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::NOT => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let res = arena.unop(UnOp::Not, a);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::EOR => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let res = arena.binop(BinOp::Xor, a, b);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::EON => {
            let a = eval_operand(arena, &ops[1], pc, false);
            let b = eval_operand(arena, &ops[2], pc, false);
            let nb = arena.unop(UnOp::Not, b);
            let res = arena.binop(BinOp::Xor, a, nb);
            write_dest(arena, &ops[0], res, &mut stmts);
        }
        Opcode::BIC | Opcode::BICS => {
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

        Opcode::LDR | Opcode::LDUR | Opcode::LDRB | Opcode::LDURB | Opcode::LDRH | Opcode::LDURH | Opcode::LDRSW | Opcode::LDURSW | Opcode::LDRSB | Opcode::LDURSB | Opcode::LDRSH | Opcode::LDURSH => {
            let (addr, post_wb) = resolve_mem_addr(arena, &ops[1], pc, &mut stmts);
            let (bytes, signed) = match inst.opcode {
                Opcode::LDRB | Opcode::LDURB => (1, false),
                Opcode::LDRSB | Opcode::LDURSB => (1, true),
                Opcode::LDRH | Opcode::LDURH => (2, false),
                Opcode::LDRSH | Opcode::LDURSH => (2, true),
                Opcode::LDRSW | Opcode::LDURSW => (4, true),
                _ => (if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 }, false),
            };
            let loaded = arena.load(addr, bytes, signed);
            write_dest(arena, &ops[0], loaded, &mut stmts);
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::LDP | Opcode::LDPSW => {
            let (base_addr, post_wb) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
            let signed = inst.opcode == Opcode::LDPSW;
            let elem_bytes: u8 = if dest_size(&ops[0]) == SizeCode::W || signed { 4 } else { 8 };
            let off_expr = arena.const_u64(u64::from(elem_bytes));
            let addr2 = arena.binop(BinOp::Add, base_addr, off_expr);
            let l1 = arena.load(base_addr, elem_bytes, signed);
            let l2 = arena.load(addr2, elem_bytes, signed);
            write_dest(arena, &ops[0], l1, &mut stmts);
            write_dest(arena, &ops[1], l2, &mut stmts);
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::STR | Opcode::STUR | Opcode::STRB | Opcode::STURB | Opcode::STRH | Opcode::STURH | Opcode::STRW => {
            let val = eval_operand(arena, &ops[0], pc, false);
            let (addr, post_wb) = resolve_mem_addr(arena, &ops[1], pc, &mut stmts);
            let bytes = match inst.opcode {
                Opcode::STRB | Opcode::STURB => 1,
                Opcode::STRH | Opcode::STURH => 2,
                Opcode::STRW => 4,
                _ => if dest_size(&ops[0]) == SizeCode::W { 4 } else { 8 },
            };
            stmts.push(Stmt::Store { addr, val, bytes });
            if let Some(wb) = post_wb {
                stmts.push(wb);
            }
        }
        Opcode::STP => {
            let v1 = eval_operand(arena, &ops[0], pc, false);
            let v2 = eval_operand(arena, &ops[1], pc, false);
            let (base_addr, post_wb) = resolve_mem_addr(arena, &ops[2], pc, &mut stmts);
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
