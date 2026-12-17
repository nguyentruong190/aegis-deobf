# pushan-mcp

MCP (Model Context Protocol) server for **[PUSHAN](https://github.com/sefcom/pushan)** (*Trace-Free Deobfuscation of Virtualization-Obfuscated Binaries*, NDSS 2027).

`pushan-mcp` bridges AI coding/reverse-engineering agents and PUSHAN's `angr.analyses.VMDeobfuscation` + `pushan-eval` toolchain over stdio MCP.

## Features

- **Zero-dependency binary triage**: Parses PE32/PE32+ and ELF32/ELF64 headers, computes section Shannon entropy, flags VMProtect/Themida sections, and suggests `preset` and `byte_code_regions`.
- **Preset-driven script generation**: Builds validated PUSHAN `script.py` runners for `vmp`, `vmp_ultra`, `themida`, `themida_tiger`, `ctf`, `tigress`, and `custom` targets using `VMDeobfuscation.__init__` parameters.
- **Non-blocking job runner**: Launches deobfuscation runs asynchronously with isolated work directories, timeout enforcement, log tailing, and process/container cancellation.
- **Multi-backend execution**: Automatically detects and dispatches to `local`, `docker` (`pushan-artifact:latest`), or `wsl` (`/opt/pushan/bin/python`).
- **Artifact & CFG inspection**: Reads bounded slices of `last_decomp_result.c`, summarizes gzipped JSON dumps from `deobf_writer`, and runs `pushan-eval` CFG similarity scoring.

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
        "PUSHAN_DOCKER_IMAGE": "pushan-artifact:latest"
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
| `PUSHAN_WSL_DISTRO` | `Ubuntu` | WSL distribution name used when `backend=wsl` |
| `PUSHAN_REPO_DIR` | *(unset)* | Optional local clone of `sefcom/pushan` for browsing `samples/` |
| `PUSHAN_JOBS_DIR` | `<tempdir>/pushan_mcp_jobs` | Directory where job workdirs, scripts, and logs are stored |

## Available Tools

| Tool | Purpose |
| --- | --- |
| `pushan_health` | Detect local, Docker, and WSL readiness and report the effective backend |
| `pushan_inspect_binary` | Parse PE/ELF headers, section entropies, entry point, and obfuscator hints |
| `pushan_list_samples` | Browse `PUSHAN_REPO_DIR/samples/` or the built-in upstream sample catalog |
| `pushan_generate_script` | Generate a complete PUSHAN `script.py` from a preset and VM addresses |
| `pushan_deobfuscate` | Launch a background deobfuscation job and return `job_id` immediately |
| `pushan_job_status` | Poll status, elapsed runtime, log tail, and output artifact paths |
| `pushan_job_cancel` | Terminate a running job (and remove its Docker container if applicable) |
| `pushan_read_decompiled` | Read `last_decomp_result.c` in bounded line ranges with sibling counts |
| `pushan_inspect_deobf_dump` | Summarize a `.json.gz` CFG dump emitted via `deobf_writer` |
| `pushan_evaluate_cfg` | Run `pushan-eval` and return structured GED and CFG similarity metrics |

## Typical Workflow

1. Call `pushan_health` to confirm a backend (`docker`, `wsl`, or `local`) is ready.
2. Call `pushan_inspect_binary` on the protected PE/ELF to locate high-entropy sections and entry points.
3. Call `pushan_generate_script` (to inspect/tweak) or `pushan_deobfuscate` directly with `start_addr` and `preset` (e.g., `vmp`, `themida`, `ctf`).
4. Poll `pushan_job_status(job_id)` until `status` is `completed`.
5. Read pseudocode with `pushan_read_decompiled(path=workdir)` and optionally score against the original binary with `pushan_evaluate_cfg`.

## Development & Tests

```sh
uv sync --python 3.12 --extra dev
uv run pytest -v
```

## License

Original `pushan-mcp` code is licensed under [BSD-2-Clause](LICENSE), matching upstream [sefcom/pushan](https://github.com/sefcom/pushan).
