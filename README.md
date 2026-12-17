# pushan-mcp

MCP (Model Context Protocol) server for **[PUSHAN](https://github.com/sefcom/pushan)** (*Trace-Free Deobfuscation of Virtualization-Obfuscated Binaries*, NDSS 2027) **plus** a native Rust ARM64 engine (**`pushan-arm64`**) built for Android `.so` (ELF64 AArch64) and iOS Mach-O ARM64 targets.

`pushan-mcp` bridges AI reverse-engineering agents with both:
1. **Upstream PUSHAN (`angr.analyses.VMDeobfuscation` + `pushan-eval`)** for x86/x86_64 Windows/Linux VMP/Themida/Tigress/CTF targets.
2. **Native Rust `pushan-arm64`** (`yaxpeax-arm` + `goblin` + `egg` e-graph + `batsat` CDCL + `rayon`) for fast, trace-free ARM64 MBA simplification, non-linear opaque-predicate proving, NEON/Crypto lifting, inter-procedural `BL` inlining, runtime snapshot overlays, CFF deflattening, indirect `BR` / custom VM recovery, IDAPython export, and whole-binary recon on Android `.so` and iOS Mach-O binaries.

## Features

- **Native Rust `pushan-arm64` engine (`v0.4.0`, Android ELF `.so` & iOS Mach-O ARM64)**:
  - Loads ELF64 AArch64 (`.so`, `PT_LOAD`, `.dynsym`/`.symtab`, `.rela.plt`) and Mach-O 64-bit / FAT universal ARM64 slices via `goblin`.
  - **Runtime memory overlays & snapshot manifests**: Override static `.so`/Mach-O regions with runtime decrypted dumps (`--mem-overlay VA:FILE`, `--snapshot snapshot.json`).
  - **Bounded inter-procedural `BL`/`BLR` inlining**: Inline internal helpers (`--inline-depth`, `--max-inline-insns`) while skipping PLT/import stubs.
  - **NEON/SIMD (`v0..v31`) & ARMv8 Crypto lifting**: Models `FMOV`, `UMOV`/`SMOV`, `INS`, `DUP`, `MOVI`, SIMD `LDR`/`STR`/`LDP`/`STP` (`B/H/S/D/Q`), bitwise vector ops, `PMULL`/`PMULL2`, `SHA1`/`SHA256`, and concrete FIPS-197 `AESE`/`AESD`/`AESMC`/`AESIMC` evaluation.
  - **3-tier pure-Rust SMT opaque predicate solver (`batsat`)**: Combines `KnownBits`, 4-variable bitwise truth-table synthesis, mod-16/mod-256 ring homomorphism checks, and full bit-blasted CDCL SAT solving.
  - Parallel `rayon` whole-binary recon, `egg` e-graph MBA simplifier, `u128` backward DAE, `deobf_schema`-compatible `.json.gz` dumps, and safe-by-default **IDAPython (`ida_apply.py`)** script generation.
- **Fast binary triage (`pushan_inspect_binary`)**: Streams SHA-256 and maps PE32/PE32+, ELF32/ELF64, and Mach-O 64/FAT via `mmap` + C-speed Shannon entropy, extracting PE **exports**, **TLS callbacks**, VMProtect/Themida/UPX markers, and ARM64/x86 defaults.
- **Preset & hook script generation**: Builds validated PUSHAN `script.py` runners (`vmp`, `vmp_ultra`, `themida`, `themida_tiger`, `ctf`, `tigress`, `android_arm64`, `custom`).
- **Persistent async job runner**: Concurrent job limits, `wait_sec` fast return, O(1) EOF log tailing, PUSHAN stage progress parsing, `job_meta.json` persistence, and Docker resource limits (`--memory`/`--cpus`/`--network`).

## Installation & Build

Using [`uv`](https://docs.astral.sh/uv/) and `cargo`:

```sh
git clone https://github.com/nguyentruong190/pushan-mcp.git
cd pushan-mcp
uv sync --python 3.12

# Build the native Rust ARM64 engine (required for pushan_arm64_* tools)
cd rust && cargo build --release && cd ..
```

To run upstream x86 PUSHAN jobs, also build the official [sefcom/pushan](https://github.com/sefcom/pushan) Docker image (`docker build -t pushan-artifact:latest .`) or configure WSL/local `PUSHAN_PYTHON`.

## MCP Client Configuration

```json
{
  "mcpServers": {
    "pushan": {
      "command": "uv",
      "args": [
        "--directory",
        "/path/to/pushan-mcp",
        "run",
        "pushan-mcp"
      ],
      "env": {
        "PUSHAN_BACKEND": "auto",
        "PUSHAN_DOCKER_IMAGE": "pushan-artifact:latest",
        "PUSHAN_MAX_CONCURRENT_JOBS": "2",
        "PUSHAN_DOCKER_NETWORK": "none"
      }
    }
  }
}
```

### Environment Variables

| Variable | Default | Description |
| --- | --- | --- |
| `PUSHAN_BACKEND` | `auto` | Execution backend for angr PUSHAN: `auto`, `local`, `docker`, or `wsl` |
| `PUSHAN_ARM64_BIN` | auto-detected (`rust/target/release/pushan-arm64`) | Path to compiled `pushan-arm64` Rust binary |
| `PUSHAN_PYTHON` | `/opt/pushan/bin/python` (or active Python if local) | Python executable containing PUSHAN's `angr` fork |
| `PUSHAN_EVAL_PYTHON` | `/opt/eval/bin/python` | Python executable containing `pushan_eval` |
| `PUSHAN_DOCKER_IMAGE` | `pushan-artifact:latest` | Docker image tag built from `sefcom/pushan` |
| `PUSHAN_DOCKER_MEMORY` | *(unset)* | Optional container memory cap (`--memory`) |
| `PUSHAN_DOCKER_CPUS` | *(unset)* | Optional container CPU cap (`--cpus`) |
| `PUSHAN_DOCKER_NETWORK` | `none` | Container `--network` mode (empty disables `--network`) |
| `PUSHAN_WSL_DISTRO` | `Ubuntu` | WSL distribution name used when `backend=wsl` |
| `PUSHAN_REPO_DIR` | *(unset)* | Optional local clone of `sefcom/pushan` |
| `PUSHAN_JOBS_DIR` | `<tempdir>/pushan_mcp_jobs` | Directory where job workdirs, `job_meta.json`, scripts, and logs are stored |
| `PUSHAN_MAX_CONCURRENT_JOBS` | `2` | Maximum simultaneous running jobs |

## Available Tools (16)

| Tool | Purpose |
| --- | --- |
| `pushan_health` | Probe local, Docker, WSL, and native Rust `pushan-arm64` readiness |
| `pushan_inspect_binary` | Parse PE/ELF/Mach-O headers, section entropies, PE exports & TLS callbacks |
| `pushan_arm64_recon` | Parallel Rust scan of Android `.so` / iOS Mach-O ARM64 for VM dispatchers, CFF, and MBA hotspots |
| `pushan_arm64_deobfuscate` | Trace-free Rust ARM64 deobfuscation (overlays, `BL` inlining, NEON/crypto, MBA/SMT, IDAPython export, `.json.gz` dump) |
| `pushan_arm64_simplify_mba` | Simplify 64-bit MBA expressions via Rust `egg` e-graph engine |
| `pushan_arm64_prove_predicate` | Prove bitvector predicates (`KnownBits` + truth-table + `batsat` CDCL SAT bit-blaster) |
| `pushan_list_samples` | Browse `PUSHAN_REPO_DIR/samples/` or built-in upstream catalog |
| `pushan_read_sample` | Read a sample's `script.py`, reference C output, or file listing |
| `pushan_generate_script` | Generate PUSHAN `script.py` with presets, hooks, prototypes, and initial regs |
| `pushan_deobfuscate` | Launch a background upstream PUSHAN job (optional `wait_sec` up to 60s) |
| `pushan_job_status` | Poll `job_id` or list all persisted jobs when `job_id` is omitted |
| `pushan_job_cancel` | Terminate a running job's process tree or Docker container |
| `pushan_cleanup_jobs` | Remove finished job workdirs inside `PUSHAN_JOBS_DIR` |
| `pushan_read_decompiled` | Slice or regex-search `last_decomp_result.c` by path, workdir, or `job_id` |
| `pushan_inspect_deobf_dump` | Summarize, inspect a block's VEX IR, or export `mermaid`/`dot` CFG from a dump |
| `pushan_evaluate_cfg` | Run `pushan-eval` (sync or `async_mode=True`) for GED and CFG similarity metrics |

## Development & Tests

```sh
# Rust engine tests & release build
cd rust && cargo test --release && cargo build --release && cd ..

# Python MCP server tests
uv sync --python 3.12 --extra dev
uv run pytest -v
```

## License

Original `pushan-mcp` and `pushan-arm64` code is licensed under [BSD-2-Clause](LICENSE).
