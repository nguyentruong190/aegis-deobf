# aegis-deobf

**AEGIS** (`v1.0.0`) is an MCP (Model Context Protocol) server and standalone Rust AArch64 deobfuscation engine (**`aegis-arm64`**) built for trace-free VM/CFF/MBA recovery on Android `.so` (`libmetasec_ov.so`, OLLVM, Clang NDK) and iOS Mach-O binaries, alongside full [sefcom/pushan](https://github.com/sefcom/pushan) (`angr` + `pushan-eval`) orchestration for x86/x86_64 Windows/Linux targets.

## Architecture

1. **Native Rust Engine (`aegis-arm64`, pure Rust)**:
   - Zero-dependency static/hybrid ARM64 analysis (`yaxpeax-arm`, `goblin`, `egg`, `batsat`, `rayon`).
   - **Android ELF64 `.so` & iOS Mach-O ARM64 Loader**: `R_AARCH64_RELATIVE` relocation patching (`rebase`-aware), auto read-only marking for `.data.rel.ro`, `.data.rel.ro.local`, non-writable `.got`, and high-entropy bytecode sections (`--min-entropy`, `--bytecode-range`).
   - **Stripped Binary Recon**: Parallel `rayon` scanner combining symbols with ARM64 prologue discovery (`PACIASP`/`PACIBSP`/`BTI`/`STP x29,x30,[sp,#-N]!`/post-terminator frames).
   - **Full PUSHAN Deobfuscation Pipeline on ARM64**:
     - Auto-VPC discovery (`auto_vpc_finder`) + memory-resident VPC (`--vpc-mem REG+OFF`) + VSP virtual stack window folding (`--vsp-reg`, `0x7FFE_1000_0000`).
     - Bounded jump-table `switch` recovery (`CMP + B.HI/B.LS` + table load + `BR`) with IDA xref emission.
     - `Select`-on-VPC path splitting and same-VPC loop widening (`--unroll-same-vpc`).
     - `egg` e-graph 64-bit MBA simplifier, global backward DSE (`VecDeque` liveness), same-branch collapse, and 3-tier `batsat` CDCL SMT predicate prover.
     - Cooper-Harvey-Kennedy dominator/post-dominator & natural-loop C structurer (`while`, `if/else`, `switch`, clean fallback `goto`).
     - Broad ARMv8 lifting: PAC/AUT/XPAC, `ADC`/`SBC`, `CCMP`/`CCMN`, `UMULH`/`SMULH`, `UMADDL`/`SMADDL`, `CLZ`/`CLS`/`RBIT`/`REV*`, `BFM`/`UBFM`/`SBFM`, `EXT`, `TBL`/`TBX`, NEON SIMD/FIPS-197 AES/SHA/PMULL, atomics (`LDAR`/`STLR`/`CAS`/`SWP`/`LDADD`...).
     - Native Rust CFG evaluator (`evaluate-cfg`): Weisfeiler-Lehman subtree kernel, bipartite GED approximation, exact node/edge match, and reduction ratios on `.json.gz` dumps.
2. **Upstream x86/x86_64 PUSHAN Bridge**:
   - Async Docker / WSL / local job orchestration (`vmp`, `vmp_ultra`, `themida`, `themida_tiger`, `ctf`, `tigress`, `android_arm64`, `custom`), snapshot & hook script generation, `last_decomp_result.c` slicing/search, and `pushan-eval` runner.

## Installation & Build

```sh
git clone https://github.com/nguyentruong190/aegis-deobf.git
cd aegis-deobf
uv sync --python 3.12

# Build the native Rust ARM64 engine & CLI
cd rust && cargo build --release && cd ..
```

To run upstream x86 PUSHAN jobs, build the [sefcom/pushan](https://github.com/sefcom/pushan) Docker image (`docker build -t pushan-artifact:latest .`) or configure WSL / local `AEGIS_PYTHON`.

## MCP Client Configuration

```json
{
  "mcpServers": {
    "aegis-deobf": {
      "command": "uv",
      "args": [
        "--directory",
        "/path/to/aegis-deobf",
        "run",
        "aegis-deobf"
      ],
      "env": {
        "AEGIS_BACKEND": "auto",
        "AEGIS_DOCKER_IMAGE": "pushan-artifact:latest",
        "AEGIS_MAX_CONCURRENT_JOBS": "2",
        "AEGIS_DOCKER_NETWORK": "none"
      }
    }
  }
}
```

### Environment Variables

All `AEGIS_*` variables fall back to legacy `PUSHAN_*` names when unset.

| Variable | Default | Description |
| --- | --- | --- |
| `AEGIS_BACKEND` | `auto` | Execution backend for angr PUSHAN: `auto`, `local`, `docker`, or `wsl` |
| `AEGIS_ARM64_BIN` | auto-detected (`rust/target/release/aegis-arm64`) | Path to compiled `aegis-arm64` Rust binary |
| `AEGIS_PYTHON` | `/opt/pushan/bin/python` (or active Python if local) | Python executable containing PUSHAN's `angr` fork |
| `AEGIS_EVAL_PYTHON` | `/opt/eval/bin/python` | Python executable containing `pushan_eval` |
| `AEGIS_DOCKER_IMAGE` | `pushan-artifact:latest` | Docker image tag built from `sefcom/pushan` |
| `AEGIS_DOCKER_MEMORY` | *(unset)* | Optional container memory cap (`--memory`) |
| `AEGIS_DOCKER_CPUS` | *(unset)* | Optional container CPU cap (`--cpus`) |
| `AEGIS_DOCKER_NETWORK` | `none` | Container `--network` mode (empty disables `--network`) |
| `AEGIS_WSL_DISTRO` | `Ubuntu` | WSL distribution name used when `backend=wsl` |
| `AEGIS_REPO_DIR` | *(unset)* | Optional local clone of `sefcom/pushan` |
| `AEGIS_JOBS_DIR` | `<tempdir>/aegis_deobf_jobs` | Directory storing job workdirs, `job_meta.json`, scripts, and logs |
| `AEGIS_MAX_CONCURRENT_JOBS` | `2` | Maximum simultaneous running jobs |

## Available MCP Tools (17)

| Tool | Purpose |
| --- | --- |
| `aegis_health` | Probe local, Docker, WSL, and native Rust `aegis-arm64` readiness |
| `aegis_inspect_binary` | Parse PE/ELF/Mach-O headers, section entropies, PE exports & TLS callbacks |
| `aegis_arm64_recon` | Parallel Rust scan of Android `.so` / iOS Mach-O ARM64 (stripped prologues, VM dispatchers, CFF, MBA) |
| `aegis_arm64_deobfuscate` | Trace-free Rust ARM64 deobfuscation (auto-VPC, VSP window, switch tables, overlays, BL inlining, NEON/crypto, MBA/SMT, structured C, IDAPython export) |
| `aegis_arm64_simplify_mba` | Simplify 64-bit MBA expressions via Rust `egg` e-graph engine |
| `aegis_arm64_prove_predicate` | Prove bitvector predicates (`KnownBits` + truth-table + `batsat` CDCL SAT bit-blaster) |
| `aegis_arm64_evaluate_cfg` | Native Rust CFG evaluation (`exact_node_match`, `exact_edge_match`, WL similarity, GED, reduction ratios) |
| `aegis_list_samples` | Browse `AEGIS_REPO_DIR/samples/` or built-in upstream catalog |
| `aegis_read_sample` | Read a sample's `script.py`, reference C output, or file listing |
| `aegis_generate_script` | Generate PUSHAN `script.py` with presets, hooks, prototypes, and initial regs |
| `aegis_deobfuscate` | Launch a background upstream PUSHAN job (optional `wait_sec` up to 60s) |
| `aegis_job_status` | Poll `job_id` or list all persisted jobs when `job_id` is omitted |
| `aegis_job_cancel` | Terminate a running job's process tree or Docker container |
| `aegis_cleanup_jobs` | Remove finished job workdirs inside `AEGIS_JOBS_DIR` |
| `aegis_read_decompiled` | Slice or regex-search `last_decomp_result.c` by path, workdir, or `job_id` |
| `aegis_inspect_deobf_dump` | Summarize, inspect a block's VEX IR, or export `mermaid`/`dot` CFG from a dump |
| `aegis_evaluate_cfg` | Run upstream `pushan-eval` (sync or `async_mode=True`) for GED and CFG similarity metrics |

## Native CLI Reference (`aegis-arm64`)

```sh
# Inspect sections, segments, symbols, and entropy
aegis-arm64 inspect libmetasec_ov.so

# Scan stripped & exported functions for VM dispatchers / CFF / MBA
aegis-arm64 recon libmetasec_ov.so --min-entropy 6.0 --max-candidates 30

# Trace-free deobfuscation with VSP/memory-VPC/overlays + IDAPython + structured C
aegis-arm64 deobfuscate libmetasec_ov.so --start-addr 0x12340 --vsp-reg x19 --vpc-mem x20+8 --snapshot snap.json --output-dir out/ --export-format idapython

# Standalone MBA simplification & CDCL predicate proof
aegis-arm64 simplify-mba "(x ^ y) + 2 * (x & y)"
aegis-arm64 prove-predicate "((x * (x + 1)) & 1) == 0"

# Compare two recovered/reference .json.gz CFG dumps
aegis-arm64 evaluate-cfg recovered.json.gz reference.json.gz
```

## Development & Tests

```sh
# Rust engine tests & release build (14 integration tests, 0 warnings)
cd rust && cargo test --release && cargo build --release && cd ..

# Python MCP server tests
uv sync --python 3.12 --extra dev
uv run pytest -v
```

## License

Original `aegis-deobf` and `aegis-arm64` code is licensed under [BSD-2-Clause](LICENSE).
