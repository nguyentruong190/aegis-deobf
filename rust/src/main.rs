use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::process;

use clap::{Parser, Subcommand};

use aegis_arm64::engine::cfg_recovery::{deobfuscate_function, DeobfConfig};
use aegis_arm64::engine::eval::evaluate_cfg_dumps;
use aegis_arm64::engine::recon::recon_binary;
use aegis_arm64::ir::export::{to_idapython, write_deobf_dump_gz};
use aegis_arm64::ir::mba::simplify_mba_str;
use aegis_arm64::ir::smt::prove_predicate_str;
use aegis_arm64::ir::Reg;
use aegis_arm64::loader::BinaryImage;

#[derive(Parser)]
#[command(name = "aegis-arm64", version, about = "Trace-free ARM64 deobfuscation engine for Android ELF .so and iOS Mach-O")]
struct Cli {
    #[command(subcommand)]
    cmd: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Inspect an ELF64 AArch64, Mach-O ARM64, or raw ARM64 binary.
    Inspect {
        binary: PathBuf,
        #[arg(long, default_value_t = 5.0)]
        entropy: f64,
        #[arg(long)]
        base_addr: Option<String>,
    },
    /// Scan executable sections in parallel to rank VM/CFF/MBA candidate functions.
    Recon {
        binary: PathBuf,
        #[arg(long, default_value_t = 5.0)]
        min_entropy: f64,
        #[arg(long, default_value_t = 30)]
        max_candidates: usize,
        #[arg(long)]
        base_addr: Option<String>,
    },
    /// Recover trace-free CFG, resolve indirect BR dispatchers, fold MBA/opaque predicates, and optimize IR.
    Deobfuscate {
        binary: PathBuf,
        #[arg(long)]
        start_addr: String,
        #[arg(long = "stop-addr")]
        stop_addrs: Vec<String>,
        #[arg(long = "init-reg")]
        init_regs: Vec<String>,
        #[arg(long)]
        vpc_reg: Option<String>,
        #[arg(long)]
        vsp_reg: Option<String>,
        #[arg(long)]
        vpc_mem: Option<String>,
        #[arg(long = "bytecode-range")]
        bytecode_range: Vec<String>,
        #[arg(long, default_value_t = 6.8)]
        min_entropy: f64,
        #[arg(long, default_value_t = false)]
        no_auto_vpc: bool,
        #[arg(long, default_value_t = false)]
        unroll_same_vpc: bool,
        #[arg(long, default_value_t = false)]
        flat_ir: bool,
        #[arg(long, default_value_t = 4000)]
        max_steps: usize,
        #[arg(long, default_value_t = 64)]
        max_unroll: usize,
        #[arg(long, default_value_t = 512)]
        max_blocks: usize,
        #[arg(long, default_value_t = false)]
        no_mba: bool,
        #[arg(long)]
        base_addr: Option<String>,
        #[arg(long = "mem-overlay")]
        mem_overlays: Vec<String>,
        #[arg(long)]
        snapshot: Option<PathBuf>,
        #[arg(long, default_value_t = 2)]
        inline_depth: usize,
        #[arg(long, default_value_t = 64)]
        max_inline_insns: usize,
        #[arg(long, default_value_t = false)]
        no_smt: bool,
        #[arg(long)]
        ida_script: Option<PathBuf>,
        #[arg(long)]
        output_dir: Option<PathBuf>,
        #[arg(long)]
        dump_gz: Option<PathBuf>,
        #[arg(long)]
        export_format: Option<String>,
    },
    /// Simplify a 64-bit Mixed Boolean-Arithmetic expression using the egg e-graph engine.
    SimplifyMba {
        expr: String,
    },
    /// Prove whether a bitvector predicate is always true, always false, or satisfiable via KnownBits + truth-table + batsat CDCL.
    ProvePredicate {
        expr: String,
        #[arg(long, default_value_t = 64)]
        width: u8,
    },
    /// Evaluate structural similarity, WL kernel similarity, GED, and reduction ratio between two .json.gz CFG dumps.
    EvaluateCfg {
        recovered: PathBuf,
        reference: PathBuf,
    },
}

fn parse_u64_addr(raw: &str) -> Result<u64, String> {
    BinaryImage::parse_addr_u64(raw).map_err(|e| e.to_string())
}

fn parse_mem_overlay_arg(raw: &str) -> Result<(u64, PathBuf), String> {
    let (va_s, path_s) = raw
        .split_once(':')
        .or_else(|| raw.split_once('='))
        .ok_or_else(|| format!("expected VA:PATH for --mem-overlay, got {raw:?}"))?;
    let va = parse_u64_addr(va_s)?;
    Ok((va, PathBuf::from(path_s.trim())))
}

fn parse_reg_kv(raw: &str) -> Result<(Reg, u64), String> {
    let (k, v) = raw
        .split_once('=')
        .ok_or_else(|| format!("expected REG=VALUE, got {raw:?}"))?;
    let reg = Reg::from_name(k).ok_or_else(|| format!("unknown ARM64 register {k:?}"))?;
    let val = parse_u64_addr(v)?;
    Ok((reg, val))
}

fn parse_signed_offset(raw: &str) -> Result<i64, String> {
    let trimmed = raw.trim();
    let (neg, body) = if let Some(rest) = trimmed.strip_prefix('-') {
        (true, rest.trim())
    } else if let Some(rest) = trimmed.strip_prefix('+') {
        (false, rest.trim())
    } else {
        (false, trimmed)
    };
    let mag = parse_u64_addr(body)?;
    let val = i64::try_from(mag).map_err(|_| format!("offset {raw:?} overflows i64"))?;
    Ok(if neg { -val } else { val })
}

fn parse_mem_loc(raw: &str) -> Result<(Reg, i64), String> {
    let s = raw.trim();
    let (reg_s, off) = if let Some((r, o)) = s.split_once(':') {
        (r, parse_signed_offset(o)?)
    } else if let Some((r, o)) = s.split_once('+') {
        (r, parse_signed_offset(o)?)
    } else if let Some((r, o)) = s.split_once('-') {
        (r, -parse_signed_offset(o)?)
    } else {
        (s, 0)
    };
    let reg = Reg::from_name(reg_s.trim())
        .ok_or_else(|| format!("unknown register in --vpc-mem {raw:?}"))?;
    Ok((reg, off))
}

fn parse_hex_range(raw: &str) -> Result<(u64, u64), String> {
    let (lo_s, hi_s) = raw
        .split_once(':')
        .or_else(|| raw.split_once('-'))
        .ok_or_else(|| format!("expected LO:HI for --bytecode-range, got {raw:?}"))?;
    let lo = parse_u64_addr(lo_s)?;
    let hi = parse_u64_addr(hi_s)?;
    if hi <= lo {
        return Err(format!("invalid --bytecode-range {raw:?}: hi must be > lo"));
    }
    Ok((lo, hi))
}

fn run() -> Result<(), String> {
    let cli = Cli::parse();
    match cli.cmd {
        Command::Inspect {
            binary,
            entropy,
            base_addr,
        } => {
            let base = base_addr.as_deref().map(parse_u64_addr).transpose()?;
            let image = BinaryImage::from_file(&binary, base).map_err(|e| e.to_string())?;
            let report = image.inspect_report(entropy);
            println!("{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?);
        }
        Command::Recon {
            binary,
            min_entropy,
            max_candidates,
            base_addr,
        } => {
            let base = base_addr.as_deref().map(parse_u64_addr).transpose()?;
            let image = BinaryImage::from_file(&binary, base).map_err(|e| e.to_string())?;
            let report = recon_binary(&image, min_entropy, max_candidates);
            println!("{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?);
        }
        Command::Deobfuscate {
            binary,
            start_addr,
            stop_addrs,
            init_regs,
            vpc_reg,
            vsp_reg,
            vpc_mem,
            bytecode_range,
            min_entropy,
            no_auto_vpc,
            unroll_same_vpc,
            flat_ir,
            max_steps,
            max_unroll,
            max_blocks,
            no_mba,
            base_addr,
            mem_overlays,
            snapshot,
            inline_depth,
            max_inline_insns,
            no_smt,
            ida_script,
            output_dir,
            dump_gz,
            export_format,
        } => {
            let base = base_addr.as_deref().map(parse_u64_addr).transpose()?;
            let mut image = BinaryImage::from_file(&binary, base).map_err(|e| e.to_string())?;
            let mut parsed_regs = Vec::new();
            if let Some(ref snap_path) = snapshot {
                let loaded = image.load_snapshot_manifest(snap_path).map_err(|e| e.to_string())?;
                for (rk, rv) in loaded.init_regs {
                    if let Some(reg) = Reg::from_name(&rk) {
                        parsed_regs.push((reg, rv));
                    }
                }
            }
            for ov in mem_overlays {
                let (va, path) = parse_mem_overlay_arg(&ov)?;
                image.load_overlay_file(va, path, true, true).map_err(|e| e.to_string())?;
            }
            let start = parse_u64_addr(&start_addr)?;
            let mut stops = HashSet::new();
            for s in stop_addrs {
                stops.insert(parse_u64_addr(&s)?);
            }
            for kv in init_regs {
                parsed_regs.push(parse_reg_kv(&kv)?);
            }
            let vpc = vpc_reg
                .as_deref()
                .map(|r| Reg::from_name(r).ok_or_else(|| format!("unknown vpc_reg {r:?}")))
                .transpose()?;
            let vsp = vsp_reg
                .as_deref()
                .map(|r| Reg::from_name(r).ok_or_else(|| format!("unknown vsp_reg {r:?}")))
                .transpose()?;
            let vpc_mem_loc = vpc_mem.as_deref().map(parse_mem_loc).transpose()?;
            let bytecode_regions = bytecode_range
                .iter()
                .map(|s| parse_hex_range(s))
                .collect::<Result<Vec<_>, _>>()?;

            let cfg_opts = DeobfConfig {
                start_addr: start,
                stop_addrs: stops,
                init_regs: parsed_regs,
                vpc_reg: vpc,
                vsp_reg: vsp,
                vpc_mem_loc,
                auto_vpc_finder: !no_auto_vpc,
                unroll_same_vpc_loop: unroll_same_vpc,
                remove_semantically_same_branch: true,
                split_select_vpc: true,
                bytecode_regions,
                min_entropy,
                structured_c: !flat_ir,
                max_steps,
                max_unroll,
                max_blocks,
                simplify_mba: !no_mba,
                inline_depth,
                max_inline_insns,
                use_smt: !no_smt,
                func_name: None,
            };

            let outcome = deobfuscate_function(&image, &cfg_opts, export_format.as_deref())?;

            let mut dump_written: Option<String> = None;
            let mut decomp_written: Option<String> = None;
            let mut ida_written: Option<String> = None;

            if let Some(ref out_dir) = output_dir {
                fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
                let c_path = out_dir.join("last_decomp_result.c");
                fs::write(&c_path, &outcome.report.pseudocode).map_err(|e| e.to_string())?;
                decomp_written = Some(c_path.to_string_lossy().into_owned());

                let inst_count: usize = outcome.cfg.blocks.values().map(|b| b.ins_addrs.len()).sum();
                let _ = fs::write(out_dir.join("inst_count.txt"), inst_count.to_string());
                let _ = fs::write(out_dir.join("total_node_count"), outcome.cfg.blocks.len().to_string());

                if dump_gz.is_none() {
                    let auto_dump = out_dir.join("arm64_deobf_dump.json.gz");
                    write_deobf_dump_gz(&outcome.cfg, &outcome.arena, &image, &outcome.report.func_name, &auto_dump)
                        .map_err(|e| e.to_string())?;
                    dump_written = Some(auto_dump.to_string_lossy().into_owned());
                }
                if export_format.as_deref() == Some("idapython") && ida_script.is_none() {
                    let auto_ida = out_dir.join("ida_apply.py");
                    let script_body = outcome.report.graph.clone().unwrap_or_else(|| {
                        to_idapython(
                            &outcome.cfg,
                            &outcome.arena,
                            &outcome.report.func_name,
                            cfg_opts.start_addr,
                            &outcome.report.resolved_branches,
                            &outcome.report.folded_predicates,
                        )
                    });
                    fs::write(&auto_ida, script_body).map_err(|e| e.to_string())?;
                    ida_written = Some(auto_ida.to_string_lossy().into_owned());
                }
            }
            if let Some(ref ipath) = ida_script {
                if let Some(parent) = ipath.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                    }
                }
                let script_body = to_idapython(
                    &outcome.cfg,
                    &outcome.arena,
                    &outcome.report.func_name,
                    cfg_opts.start_addr,
                    &outcome.report.resolved_branches,
                    &outcome.report.folded_predicates,
                );
                fs::write(ipath, script_body).map_err(|e| e.to_string())?;
                ida_written = Some(ipath.to_string_lossy().into_owned());
            }
            if let Some(ref dpath) = dump_gz {
                if let Some(parent) = dpath.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
                    }
                }
                write_deobf_dump_gz(&outcome.cfg, &outcome.arena, &image, &outcome.report.func_name, dpath)
                    .map_err(|e| e.to_string())?;
                dump_written = Some(dpath.to_string_lossy().into_owned());
            }

            let mut val = serde_json::to_value(&outcome.report).map_err(|e| e.to_string())?;
            if let Some(obj) = val.as_object_mut() {
                obj.insert("decompiled_path".to_string(), serde_json::json!(decomp_written));
                obj.insert("dump_gz_path".to_string(), serde_json::json!(dump_written));
                obj.insert("ida_script_path".to_string(), serde_json::json!(ida_written));
            }
            println!("{}", serde_json::to_string_pretty(&val).map_err(|e| e.to_string())?);
        }
        Command::SimplifyMba { expr } => {
            let res = simplify_mba_str(&expr)?;
            println!("{}", serde_json::to_string_pretty(&res).map_err(|e| e.to_string())?);
        }
        Command::ProvePredicate { expr, width } => {
            let res = prove_predicate_str(&expr, width)?;
            println!("{}", serde_json::to_string_pretty(&res).map_err(|e| e.to_string())?);
        }
        Command::EvaluateCfg {
            recovered,
            reference,
        } => {
            let res = evaluate_cfg_dumps(&recovered, &reference)?;
            println!("{}", serde_json::to_string_pretty(&res).map_err(|e| e.to_string())?);
        }
    }
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("{{\"error\": {}}}", serde_json::json!(err));
        process::exit(1);
    }
}
