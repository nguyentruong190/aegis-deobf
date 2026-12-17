use std::collections::BTreeMap;
use std::time::Instant;

use rayon::prelude::*;
use serde::Serialize;
use yaxpeax_arm::armv8::a64::{Opcode, Operand, SizeCode};

use crate::arm64::decode::decode_bytes;
use crate::loader::BinaryImage;

#[derive(Debug, Clone, Serialize)]
pub struct ReconCandidate {
    pub start_addr: String,
    pub name: String,
    pub ins_count: usize,
    pub br_count: usize,
    pub blr_count: usize,
    pub csel_count: usize,
    pub mba_op_count: usize,
    pub mba_ratio: f64,
    pub dispatcher_addrs: Vec<String>,
    pub score: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct ReconReport {
    pub path: String,
    pub platform: String,
    pub total_instructions_scanned: usize,
    pub high_entropy_regions: Vec<[String; 2]>,
    pub candidates: Vec<ReconCandidate>,
    pub elapsed_ms: u128,
}

#[derive(Clone)]
struct FuncRange {
    start: u64,
    end: u64,
    name: String,
}

fn is_bti_hint(inst: &yaxpeax_arm::armv8::a64::Instruction) -> bool {
    inst.opcode == Opcode::HINT
        && matches!(
            (inst.operands[0], inst.operands[1]),
            (Operand::ControlReg(4), Operand::Immediate(0 | 2 | 4 | 6))
        )
}

fn is_arm64_prologue(inst: &yaxpeax_arm::armv8::a64::Instruction, prev_was_terminator: bool) -> bool {
    match inst.opcode {
        Opcode::PACIASP | Opcode::PACIBSP | Opcode::PACIAZ | Opcode::PACIBZ => true,
        Opcode::HINT => is_bti_hint(inst),
        Opcode::STP => {
            matches!(
                (inst.operands[0], inst.operands[1], inst.operands[2]),
                (
                    Operand::Register(SizeCode::X, 29),
                    Operand::Register(SizeCode::X, 30),
                    Operand::RegPreIndex(31, off, true)
                ) if off < 0
            )
        }
        Opcode::SUB if prev_was_terminator => {
            matches!(
                (inst.operands[0], inst.operands[1]),
                (Operand::RegisterOrSP(SizeCode::X, 31), Operand::RegisterOrSP(SizeCode::X, 31))
            )
        }
        _ => false,
    }
}

fn collect_function_ranges(image: &BinaryImage) -> Vec<FuncRange> {
    // 1. Seed with all known executable symbol addresses & sizes.
    let mut addr_meta: BTreeMap<u64, (Option<u64>, String)> = BTreeMap::new();
    for sym in &image.symbols {
        if sym.vaddr != 0 && image.is_executable(sym.vaddr) {
            let sz = if sym.size > 0 { Some(sym.size) } else { None };
            addr_meta
                .entry(sym.vaddr)
                .or_insert_with(|| (sz, sym.name.clone()));
        }
    }

    // 2. Also scan executable sections (or executable PT_LOAD segments if stripped headers)
    //    for hidden internal functions (PAC/BTI, STP x29,x30,[sp,#-N]!, post-RET prologues).
    let mut exec_regions: Vec<(u64, u64)> = image
        .sections
        .iter()
        .filter(|s| {
            s.executable
                && s.file_size >= 4
                && s.name != ".plt"
                && !s.name.contains("stubs")
        })
        .map(|s| (s.vaddr, s.vaddr.saturating_add(s.file_size as u64)))
        .collect();

    if exec_regions.is_empty() {
        for seg in &image.segments {
            if seg.executable && seg.file_size >= 4 {
                exec_regions.push((seg.vaddr, seg.vaddr.saturating_add(seg.file_size as u64)));
            }
        }
    }

    for &(reg_start, reg_end) in &exec_regions {
        let mut pos = reg_start;
        let mut prev_term = true;
        let mut in_entry_prologue = false;
        let mut cur_chunk_start = reg_start;
        while pos + 4 <= reg_end {
            let Some(bytes) = image.read_bytes(pos, 4) else {
                prev_term = true;
                in_entry_prologue = false;
                pos += 4;
                cur_chunk_start = pos;
                continue;
            };
            if let Some(inst) = decode_bytes(bytes) {
                let starts_fn = is_arm64_prologue(&inst, prev_term);
                if starts_fn && !in_entry_prologue {
                    addr_meta
                        .entry(pos)
                        .or_insert_with(|| (None, format!("sub_{pos:x}")));
                } else if prev_term && cur_chunk_start == pos {
                    addr_meta
                        .entry(pos)
                        .or_insert_with(|| (None, format!("sub_{pos:x}")));
                }
                in_entry_prologue = is_bti_hint(&inst)
                    || matches!(
                        inst.opcode,
                        Opcode::PACIASP | Opcode::PACIBSP | Opcode::PACIAZ | Opcode::PACIBZ
                    );
                prev_term = matches!(
                    inst.opcode,
                    Opcode::RET | Opcode::BR | Opcode::B | Opcode::BRK
                ) || (inst.opcode == Opcode::HINT && !is_bti_hint(&inst));
                if inst.opcode == Opcode::RET {
                    cur_chunk_start = pos + 4;
                    in_entry_prologue = false;
                }
            } else {
                prev_term = true;
                in_entry_prologue = false;
                cur_chunk_start = pos + 4;
            }
            pos += 4;
        }
    }

    let entries: Vec<(u64, Option<u64>, String)> = addr_meta
        .into_iter()
        .map(|(a, (sz, n))| (a, sz, n))
        .collect();
    let max_span = 0x20000u64;
    let mut ranges = Vec::with_capacity(entries.len());
    for (i, (start, size_opt, name)) in entries.iter().enumerate() {
        let next_start = entries.get(i + 1).map(|x| x.0).unwrap_or(u64::MAX);
        let reg_limit = exec_regions
            .iter()
            .find(|&&(lo, hi)| *start >= lo && *start < hi)
            .map(|&(_, hi)| hi)
            .unwrap_or(next_start);
        let natural_end = size_opt
            .map(|s| start.saturating_add(s))
            .unwrap_or_else(|| start.saturating_add(max_span));
        let end = natural_end.min(next_start).min(reg_limit).min(start.saturating_add(max_span));
        if end > *start {
            ranges.push(FuncRange {
                start: *start,
                end,
                name: name.clone(),
            });
        }
    }
    ranges
}

pub fn recon_binary(
    image: &BinaryImage,
    min_entropy: f64,
    max_candidates: usize,
) -> ReconReport {
    let t0 = Instant::now();
    let ranges = collect_function_ranges(image);

    let per_func: Vec<(usize, Option<ReconCandidate>)> = ranges
        .par_iter()
        .map(|fr| {
            let mut ins_count = 0usize;
            let mut br_count = 0usize;
            let mut blr_count = 0usize;
            let mut csel_count = 0usize;
            let mut mba_ops = 0usize;
            let mut dispatchers = Vec::new();

            let mut addr = fr.start;
            let limit = fr.end.min(fr.start.saturating_add(0x20000));
            while addr + 4 <= limit {
                let Some(bytes) = image.read_bytes(addr, 4) else {
                    break;
                };
                if let Some(inst) = decode_bytes(bytes) {
                    ins_count += 1;
                    match inst.opcode {
                        Opcode::BR => {
                            br_count += 1;
                            if dispatchers.len() < 8 {
                                dispatchers.push(format!("{addr:#x}"));
                            }
                        }
                        Opcode::BLR => blr_count += 1,
                        Opcode::CSEL | Opcode::CSINC | Opcode::CSINV | Opcode::CSNEG => csel_count += 1,
                        Opcode::EOR | Opcode::EON | Opcode::AND | Opcode::ORR | Opcode::ORN | Opcode::BIC | Opcode::BICS | Opcode::NOT => {
                            mba_ops += 1;
                        }
                        _ => {}
                    }
                }
                addr += 4;
            }

            if ins_count < 3 {
                return (ins_count, None);
            }
            let mba_ratio = ((mba_ops as f64) / (ins_count as f64) * 1000.0).round() / 1000.0;
            let score = (br_count as f64) * 15.0
                + (csel_count as f64) * 3.0
                + (mba_ops as f64) * 0.5
                + mba_ratio * 20.0
                + (blr_count as f64) * 0.5;

            let cand = if br_count > 0 || csel_count >= 2 || (ins_count >= 12 && mba_ratio >= 0.2) {
                Some(ReconCandidate {
                    start_addr: format!("{:#x}", fr.start),
                    name: fr.name.clone(),
                    ins_count,
                    br_count,
                    blr_count,
                    csel_count,
                    mba_op_count: mba_ops,
                    mba_ratio,
                    dispatcher_addrs: dispatchers,
                    score: (score * 100.0).round() / 100.0,
                })
            } else {
                None
            };
            (ins_count, cand)
        })
        .collect();

    let total_instructions_scanned: usize = per_func.iter().map(|x| x.0).sum();
    let mut candidates: Vec<ReconCandidate> = per_func.into_iter().filter_map(|x| x.1).collect();
    candidates.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal));
    candidates.truncate(max_candidates);

    let high_entropy_regions = image
        .sections
        .iter()
        .filter(|s| s.size > 0 && s.entropy >= min_entropy)
        .map(|s| [format!("{:#x}", s.vaddr), format!("{:#x}", s.vaddr.saturating_add(s.size))])
        .collect();

    ReconReport {
        path: image.path.clone(),
        platform: image.platform.as_str().to_string(),
        total_instructions_scanned,
        high_entropy_regions,
        candidates,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}
