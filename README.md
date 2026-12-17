# pushan-mcp

MCP (Model Context Protocol) server for **[PUSHAN](https://github.com/sefcom/pushan)** (*Trace-Free Deobfuscation of Virtualization-Obfuscated Binaries*, NDSS 2027).

`pushan-mcp` bridges AI coding/reverse-engineering agents and PUSHAN's `angr.analyses.VMDeobfuscation` + `pushan-eval` toolchain over stdio MCP.

## Features

- **Fast binary triage**: Streams SHA-256 and maps PE32/PE32+/ELF32/ELF64 with `mmap` + C-speed Shannon entropy, extracting PE **exports**, **TLS callbacks**, VMProtect/Themida/UPX/Enigma/Obsidium markers, and suggested `byte_code_regions`.
- **Preset & hook script generation**: Builds validated PUSHAN `script.py` runners for `vmp`, `vmp_ultra`, `themida`, `themida_tiger`, `ctf`, `tigress`, and `custom` targets with `hooks`, `init_regs`, `main_func_prototype`, and `load_win32api_definitions`.
- **Persistent async job runner**: Concurrent job limits, `wait_sec` fast return on short runs, O(1) EOF log tailing, parsed PUSHAN stage progress, `job_meta.json` persistence across restarts, process-tree/container termination, and `pushan_cleanup_jobs`.
- **Multi-backend execution**: Parallel + TTL-cached readiness checks across `local`, `docker` (with `--memory`/`--cpus`/`--network` limits), and single-shot `wsl` probing.
- **Artifact, search & CFG visualization**: Regex search in `last_decomp_result.c`, LRU-cached inspection of `.json.gz` dumps from `deobf_writer`, per-block VEX IR inspection, `mermaid`/`dot` CFG export, and sync/async `pushan-eval`.

## Requirements & Backends

`pushan-mcp` runs anywhere Python >= 3.10 is installed (Windows, Linux, macOS). To execute actual deobfuscation jobs, provide at least one PUSHAN runtime backend:

1. **Docker (recommended on Windows/macOS/Linux)**:
   Clone [sefcom/pushan](https://github.com/sefcom/pushan) and build the official image:
   ```sh
   git clone https://github.com/sefcom/pushan.git
   cd pushan
   docker build -t pushan-artifact:latest .
   ```
2. **WSL (Windows)**:
   Install PUSHAN inside WSL (`/opt/pushan/bin/python` and optionally `/opt/eval/bin/python`).
3. **Local Python (Linux x86-64)**:
   Install PUSHAN's modified `archinfo`, `ailment`, `claripy`, `cle`, `pyvex`, and `angr` packages into a virtualenv and set `PUSHAN_PYTHON` / `PUSHAN_EVAL_PYTHON`.

## Installation

Using [`uv`](https://docs.astral.sh/uv/):

```sh
git clone https://github.com/nguyentruong190/pushan-mcp.git
cd pushan-mcp
uv sync --python 3.12
```

Or with `pip`:

```sh
pip install -e .
```

## MCP Client Configuration

Example configuration for Claude Desktop, Cursor, or Antigravity (`stdio` transport):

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
| `PUSHAN_BACKEND` | `auto` | Execution backend: `auto`, `local`, `docker`, or `wsl` |
| `PUSHAN_PYTHON` | `/opt/pushan/bin/python` (or active Python if local) | Python executable containing PUSHAN's `angr` fork |
| `PUSHAN_EVAL_PYTHON` | `/opt/eval/bin/python` | Python executable containing `pushan_eval` |
| `PUSHAN_DOCKER_IMAGE` | `pushan-artifact:latest` | Docker image tag built from `sefcom/pushan` |
| `PUSHAN_DOCKER_MEMORY` | *(unset)* | Optional container memory cap passed to `--memory` (e.g., `8g`) |
| `PUSHAN_DOCKER_CPUS` | *(unset)* | Optional container CPU cap passed to `--cpus` (e.g., `4`) |
| `PUSHAN_DOCKER_NETWORK` | `none` | Container `--network` mode (set empty to disable `--network` flag) |
| `PUSHAN_WSL_DISTRO` | `Ubuntu` | WSL distribution name used when `backend=wsl` |
| `PUSHAN_REPO_DIR` | *(unset)* | Optional local clone of `sefcom/pushan` for browsing/reading `samples/` |
| `PUSHAN_JOBS_DIR` | `<tempdir>/pushan_mcp_jobs` | Directory where job workdirs, `job_meta.json`, scripts, and logs are stored |
| `PUSHAN_MAX_CONCURRENT_JOBS` | `2` | Maximum simultaneous running jobs |

## Available Tools (12)

| Tool | Purpose |
| --- | --- |
| `pushan_health` | Parallel + TTL-cached probe across local, Docker, and WSL backends plus active job counts |
| `pushan_inspect_binary` | Parse PE/ELF headers, section entropies, exports, TLS callbacks, and obfuscator hints |
| `pushan_list_samples` | Browse `PUSHAN_REPO_DIR/samples/` or the built-in upstream sample catalog |
| `pushan_read_sample` | Read a sample's `script.py`, reference C output, or file listing |
| `pushan_generate_script` | Generate a complete PUSHAN `script.py` with presets, hooks, prototypes, and initial regs |
| `pushan_deobfuscate` | Launch a background deobfuscation job (optionally waiting up to `wait_sec=60`) |
| `pushan_job_status` | Poll `job_id` (progress, log tail, artifacts) or list all persisted jobs when omitted |
| `pushan_job_cancel` | Terminate a running job's process tree or Docker container |
| `pushan_cleanup_jobs` | Remove finished job workdirs inside `PUSHAN_JOBS_DIR` (supports `dry_run`) |
| `pushan_read_decompiled` | Slice or regex-search `last_decomp_result.c` by path, workdir, or `job_id` |
| `pushan_inspect_deobf_dump` | Summarize, inspect a block's VEX IR, or export `mermaid`/`dot` CFG from a dump |
| `pushan_evaluate_cfg` | Run `pushan-eval` (sync or `async_mode=True`) for GED and CFG similarity metrics |

## Typical Workflow

1. Call `pushan_health` to confirm a backend (`docker`, `wsl`, or `local`) is ready.
2. Call `pushan_inspect_binary` to inspect exports, TLS callbacks, section entropies, and suggested presets.
3. Call `pushan_deobfuscate` (optionally with `wait_sec=10` for small targets, `hooks`, or `deobf_dump_path`).
4. Poll `pushan_job_status(job_id)` to monitor PUSHAN stages (`progress`), or list runs via `pushan_job_status()`.
5. Inspect output directly by `job_id` with `pushan_read_decompiled(path=job_id, search_pattern=...)` and `pushan_inspect_deobf_dump(path=job_id, export_format="mermaid")`.
6. Score recovery quality with `pushan_evaluate_cfg`, and tidy old runs with `pushan_cleanup_jobs`.

## Development & Tests

```sh
uv sync --python 3.12 --extra dev
uv run pytest -v
```

## License

Original `pushan-mcp` code is licensed under [BSD-2-Clause](LICENSE), matching upstream [sefcom/pushan](https://github.com/sefcom/pushan).
