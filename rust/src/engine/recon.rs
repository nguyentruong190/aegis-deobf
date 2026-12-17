use std::time::Instant;

use rayon::prelude::*;
use serde::Serialize;
use yaxpeax_arm::armv8::a64::Opcode;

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

fn collect_function_ranges(image: &BinaryImage) -> Vec<FuncRange> {
    let mut ranges = Vec::new();
    let mut sym_starts: Vec<(u64, u64, String)> = image
        .symbols
        .iter()
        .filter(|s| s.vaddr != 0 && image.is_executable(s.vaddr))
        .map(|s| (s.vaddr, s.size, s.name.clone()))
        .collect();
    sym_starts.sort_by_key(|x| x.0);
    sym_starts.dedup_by_key(|x| x.0);

    if !sym_starts.is_empty() {
        for (i, (start, size, name)) in sym_starts.iter().enumerate() {
            let next_start = sym_starts.get(i + 1).map(|x| x.0).unwrap_or(u64::MAX);
            let max_span = 0x20000u64; // cap per-function scan at 128 KB
            let end = if *size > 0 {
                start.saturating_add(*size).min(next_start)
            } else {
                start.saturating_add(max_span).min(next_start)
            };
            if end > *start {
                ranges.push(FuncRange {
                    start: *start,
                    end,
                    name: name.clone(),
                });
            }
        }
        return ranges;
    }

    // Fallback for stripped binaries: scan executable sections in RET-delimited chunks.
    for sec in &image.sections {
        if !sec.executable || sec.file_size < 4 {
            continue;
        }
        let mut cur_start = sec.vaddr;
        let end = sec.vaddr.saturating_add(sec.file_size as u64);
        let mut pos = cur_start;
        while pos + 4 <= end {
            if let Some(bytes) = image.read_bytes(pos, 4) {
                if let Some(inst) = decode_bytes(bytes) {
                    if inst.opcode == Opcode::RET {
                        ranges.push(FuncRange {
                            start: cur_start,
                            end: pos + 4,
                            name: format!("sub_{cur_start:x}"),
                        });
                        cur_start = pos + 4;
                    }
                }
            }
            pos += 4;
        }
        if cur_start < end {
            ranges.push(FuncRange {
                start: cur_start,
                end,
                name: format!("sub_{cur_start:x}"),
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
