"""Unit and integration tests for aegis-deobf v1.0.0."""

from __future__ import annotations

import ast
import asyncio
import gzip
import inspect
import json
import os
import struct
import sys
import time
from pathlib import Path

import pytest

from aegis_deobf import server
from aegis_deobf.binary_info import inspect_binary, shannon_entropy
from aegis_deobf.config import (
    AegisConfig,
    clear_environment_cache,
    detect_environment,
    load_config,
    win_to_wsl_path,
)
from aegis_deobf.dump_reader import (
    inspect_deobf_dump,
    parse_eval_output,
    parse_pushan_progress,
    read_decompiled_result,
)
from aegis_deobf.runner import JobManager, _tail_text
from aegis_deobf.script_gen import PRESETS, generate_pushan_script, list_samples, parse_addr, read_sample


def _make_minimal_pe64(path: Path, *, with_exports_and_tls: bool = False) -> Path:
    """Create a valid minimal PE32+ executable with .text, .vmp0, and optional exports/TLS."""
    buf = bytearray(0xA00 if with_exports_and_tls else 0x600)
    buf[0:2] = b"MZ"
    e_lfanew = 0x80
    struct.pack_into("<I", buf, 0x3C, e_lfanew)
    buf[e_lfanew : e_lfanew + 4] = b"PE\x00\x00"

    coff_off = e_lfanew + 4
    opt_size = 0xF0
    num_sec = 3 if with_exports_and_tls else 2
    struct.pack_into("<HHIIIHH", buf, coff_off, 0x8664, num_sec, 0, 0, 0, opt_size, 0x0022)

    opt_off = coff_off + 20
    image_base = 0x140000000
    struct.pack_into("<H", buf, opt_off, 0x20B)  # PE32+
    struct.pack_into("<I", buf, opt_off + 16, 0x1000)  # AddressOfEntryPoint
    struct.pack_into("<Q", buf, opt_off + 24, image_base)

    if with_exports_and_tls:
        struct.pack_into("<I", buf, opt_off + 108, 16)
        dd_off = opt_off + 112
        struct.pack_into("<II", buf, dd_off, 0x3000, 0x100)  # Export Dir
        struct.pack_into("<II", buf, dd_off + 9 * 8, 0x3200, 0x28)  # TLS Dir

    sec_off = opt_off + opt_size
    struct.pack_into("<8sIIIIIIHI", buf, sec_off, b".text\x00\x00\x00", 0x100, 0x1000, 0x100, 0x300, 0, 0, 0, 0x60000020)
    struct.pack_into("<8sIIIIIIHI", buf, sec_off + 40, b".vmp0\x00\x00\x00", 0x200, 0x2000, 0x200, 0x400, 0, 0, 0, 0xE0000020)
    if with_exports_and_tls:
        struct.pack_into(
            "<8sIIIIIIHI", buf, sec_off + 80, b".rdata\x00\x00", 0x400, 0x3000, 0x400, 0x600, 0, 0, 0, 0x40000040
        )

    buf[0x300:0x400] = b"\x90" * 0x100
    buf[0x400:0x600] = bytes((i * 73 + 19) & 0xFF for i in range(0x200))

    if with_exports_and_tls:
        # Export directory at RVA 0x3000 (file 0x600)
        struct.pack_into("<IIHHIIIIIII", buf, 0x600, 0, 0, 0, 0, 0, 1, 2, 2, 0x3040, 0x3050, 0x3060)
        struct.pack_into("<II", buf, 0x640, 0x1000, 0x1080)
        struct.pack_into("<II", buf, 0x650, 0x3070, 0x3080)
        struct.pack_into("<HH", buf, 0x660, 0, 1)
        buf[0x670:0x679] = b"vm_entry\x00"
        buf[0x680:0x68A] = b"helper_fn\x00"
        # TLS directory at RVA 0x3200 (file 0x800)
        struct.pack_into("<Q", buf, 0x800 + 24, image_base + 0x3240)
        struct.pack_into("<QQ", buf, 0x840, image_base + 0x1050, 0)

    path.write_bytes(bytes(buf))
    return path


def _make_minimal_pe32_upx(path: Path) -> Path:
    buf = bytearray(0x400)
    buf[0:2] = b"MZ"
    struct.pack_into("<I", buf, 0x3C, 0x80)
    buf[0x80:0x84] = b"PE\x00\x00"
    struct.pack_into("<HHIIIHH", buf, 0x84, 0x014C, 1, 0, 0, 0, 0xE0, 0x0102)
    opt_off = 0x98
    struct.pack_into("<H", buf, opt_off, 0x10B)
    struct.pack_into("<I", buf, opt_off + 16, 0x1000)
    struct.pack_into("<I", buf, opt_off + 28, 0x400000)
    struct.pack_into("<8sIIIIIIHI", buf, opt_off + 0xE0, b"UPX0\x00\x00\x00\x00", 0x100, 0x1000, 0x100, 0x300, 0, 0, 0, 0xE0000020)
    buf[0x300:0x400] = b"\xcc" * 0x100
    path.write_bytes(bytes(buf))
    return path


def _make_minimal_elf64(path: Path) -> Path:
    """Create a valid minimal ELF64 binary with .shstrtab, .text, and high-entropy .vmcode."""
    shstrtab = b"\x00.shstrtab\x00.text\x00.vmcode\x00"
    text_data = b"\xc3" * 0x40
    vm_data = bytes((i * 131 + 7) & 0xFF for i in range(0x100))

    ehdr_size = 64
    shstr_off = ehdr_size
    text_off = shstr_off + len(shstrtab)
    vm_off = text_off + len(text_data)
    shoff = vm_off + len(vm_data)

    buf = bytearray(shoff + 4 * 64)
    buf[0:4] = b"\x7fELF"
    buf[4] = 2
    buf[5] = 1
    buf[6] = 1

    struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 2, 62, 1, 0x401000, 0, shoff, 0, ehdr_size, 0, 0, 64, 4, 1)
    buf[shstr_off : shstr_off + len(shstrtab)] = shstrtab
    buf[text_off : text_off + len(text_data)] = text_data
    buf[vm_off : vm_off + len(vm_data)] = vm_data

    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 64, 1, 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 128, 11, 1, 6, 0x401000, text_off, len(text_data), 0, 0, 16, 0)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 192, 17, 1, 6, 0x402000, vm_off, len(vm_data), 0, 0, 16, 0)

    path.write_bytes(bytes(buf))
    return path


def test_config_wsl_env_limits_and_cache(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    clear_environment_cache()
    assert win_to_wsl_path(r"D:\AI Code\Tiktok_android\sample.exe") == "/mnt/d/AI Code/Tiktok_android/sample.exe"
    assert win_to_wsl_path("c:/work/test") == "/mnt/c/work/test"
    assert win_to_wsl_path("/opt/pushan/bin/python") == "/opt/pushan/bin/python"

    monkeypatch.setenv("PUSHAN_BACKEND", "local")
    monkeypatch.setenv("PUSHAN_PYTHON", "/nonexistent/opt/pushan/bin/python")
    monkeypatch.setenv("PUSHAN_JOBS_DIR", str(tmp_path / "jobs"))
    monkeypatch.setenv("PUSHAN_MAX_CONCURRENT_JOBS", "4")
    monkeypatch.setenv("PUSHAN_DOCKER_MEMORY", "8g")
    monkeypatch.setenv("PUSHAN_DOCKER_CPUS", "4")
    monkeypatch.setenv("PUSHAN_DOCKER_NETWORK", "")
    cfg_fallback = load_config()
    assert cfg_fallback.backend == "local"
    assert cfg_fallback.max_concurrent_jobs == 4
    assert cfg_fallback.docker_memory == "8g"
    assert cfg_fallback.docker_cpus == "4"
    assert cfg_fallback.docker_network == ""
    assert cfg_fallback.resolved_jobs_dir() == tmp_path / "jobs"

    monkeypatch.setenv("AEGIS_JOBS_DIR", str(tmp_path / "aegis_jobs"))
    monkeypatch.setenv("AEGIS_MAX_CONCURRENT_JOBS", "6")
    cfg = load_config()
    assert cfg.backend == "local"
    assert cfg.max_concurrent_jobs == 6
    assert cfg.resolved_jobs_dir() == tmp_path / "aegis_jobs"

    env1 = detect_environment(cfg)
    assert env1["cached"] is False
    assert env1["backends"]["local"]["pushan_available"] is False
    env2 = detect_environment(cfg)
    assert env2["cached"] is True
    env3 = detect_environment(cfg, refresh=True)
    assert env3["cached"] is False


def test_binary_info_pe_exports_tls_upx_elf_and_raw(tmp_path: Path) -> None:
    pe_path = _make_minimal_pe64(tmp_path / "sample.vmp.exe", with_exports_and_tls=True)
    pe_info = inspect_binary(str(pe_path), entropy_threshold=5.0)
    assert pe_info["format"] == "PE32+"
    assert pe_info["arch"] == "amd64"
    assert pe_info["bits"] == 64
    assert pe_info["entry_point"] == "0x140001000"
    assert pe_info["suggested_preset"] == "vmp"
    assert ["0x140002000", "0x140002200"] in pe_info["suggested_byte_code_regions"]
    assert pe_info["exports"] == [
        {"name": "vm_entry", "ordinal": 1, "va": "0x140001000"},
        {"name": "helper_fn", "ordinal": 2, "va": "0x140001080"},
    ]
    assert pe_info["tls_callbacks"] == ["0x140001050"]

    upx_path = _make_minimal_pe32_upx(tmp_path / "upx32.exe")
    upx_info = inspect_binary(str(upx_path))
    assert upx_info["format"] == "PE32"
    assert upx_info["default_cc"] == "ms_cdecl"
    assert any("UPX" in h for h in upx_info["hints"])

    elf_path = _make_minimal_elf64(tmp_path / "chal_elf")
    elf_info = inspect_binary(str(elf_path), entropy_threshold=5.0)
    assert elf_info["format"] == "ELF64"
    assert elf_info["arch"] == "amd64"
    assert elf_info["entry_point"] == "0x401000"
    assert elf_info["default_cc"] == "sysv_amd64"
    assert ["0x402000", "0x402100"] in elf_info["suggested_byte_code_regions"]

    # Minimal Mach-O 64-bit ARM64 binary
    macho_buf = bytearray(0x1100)
    struct.pack_into("<IIIIIII", macho_buf, 0, 0xFEEDFACF, 0x0100000C, 0, 2, 1, 72 + 80, 0)
    struct.pack_into("<II16sQQQQIIII", macho_buf, 32, 0x19, 152, b"__TEXT", 0x100000000, 0x1100, 0, 0x1100, 5, 5, 1, 0)
    struct.pack_into("<16s16sQQIIIII", macho_buf, 104, b"__text", b"__TEXT", 0x100001000, 16, 0x1000, 2, 0, 0, 0x80000400)
    macho_buf[0x1000:0x1010] = b"\xc0\x03\x5f\xd6" * 4
    macho_path = tmp_path / "ios_bin"
    macho_path.write_bytes(bytes(macho_buf))
    macho_info = inspect_binary(str(macho_path))
    assert macho_info["format"] == "Mach-O 64"
    assert macho_info["arch"] == "aarch64"
    assert macho_info["default_cc"] == "aarch64_aapcs"
    assert macho_info["default_vsp_reg"] == "x29"

    raw_path = tmp_path / "dump.bin"
    raw_path.write_bytes(b"\x00\x01\x02\x03" * 32)
    raw_info = inspect_binary(str(raw_path))
    assert raw_info["format"] == "raw"
    assert raw_info["suggested_preset"] == "custom"
    assert shannon_entropy(b"") == 0.0
    assert shannon_entropy(b"\x00" * 100) == 0.0
    assert shannon_entropy(bytes(range(256))) == 8.0

    with pytest.raises(FileNotFoundError):
        inspect_binary(str(tmp_path / "missing.exe"))


def test_script_gen_hooks_proto_regs_and_read_sample(tmp_path: Path) -> None:
    assert parse_addr("0x1401a67c6") == 0x1401A67C6
    assert parse_addr(4198400) == 4198400
    for bad in (True, -1, "", "not_hex"):
        arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
            parse_addr(bad)  # type: ignore[arg-type]

    for preset_name in PRESETS:
        code = generate_pushan_script(
            "/target/prog.exe",
            "0x140001000",
            preset=preset_name,
            vsp_reg="rbp",
            deobfuscation_end_addr=["0x140001200"],
            stop_addrs=["0x140001250"],
            byte_code_regions=[["0x140010000", "0x140020000"]],
            calling_convention="ms_amd64",
            stdin_hex="350a",
            deobf_dump_path="out.json.gz",
            load_win32api_definitions=True,
            main_func_prototype="int(int, ptr)",
            init_regs={"rcx": "0x2a", "rdx": 7},
            hooks=[
                {"addr": "0x140005000", "library": "ws2_32.dll", "symbol": "connect"},
                {"addr": "0x140005100", "stub": "ReturnUnconstrained", "name": "printf"},
            ],
        )
        ast.parse(code)
        assert "VMDeobfuscation(" in code
        assert "load_win32api_definitions()" in code
        assert "SimTypeFunction([SimTypeInt(), SimTypePointer(SimTypeTop())], SimTypeInt())" in code
        assert "setattr(start_state.regs, \"rcx\", 0x2a)" in code
        assert "SIM_LIBRARIES.get(\"ws2_32.dll\").get_stub(\"connect\"" in code
        assert "ReturnUnconstrained" in code

    arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", preset="invalid_preset")
    arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", init_regs={"bad reg!": "0x1"})
    arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", main_func_prototype="bad_proto")
    arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", hooks=[{"addr": "0x10"}])

    builtin = list_samples(query="themida")
    assert builtin["source"] == "builtin_catalog"
    assert any("themida" in item["name"] for item in builtin["samples"])

    cat_sample = read_sample("just_if_vmp")
    assert cat_sample["source"] == "builtin_catalog"
    assert "sefcom/pushan" in cat_sample["github_url"]

    arm64_script = generate_pushan_script(
        "/target/libmetasec_ov.so",
        "0x10000",
        preset="android_arm64",
        vsp_reg="x29",
        calling_convention="aarch64_aapcs",
    )
    ast.parse(arm64_script)
    assert "SimCCAArch64" in arm64_script

    with pytest.raises(ValueError):
        read_sample("../etc/passwd")

    sample_dir = tmp_path / "repo" / "samples" / "just_if_vmp"
    sample_dir.mkdir(parents=True)
    (sample_dir / "script.py").write_text("print('sample')\n", encoding="utf-8")
    (sample_dir / "last_decomp_result.c").write_text("int main() { return 0; }\n", encoding="utf-8")
    local_samples = list_samples(repo_dir=str(tmp_path / "repo"))
    assert local_samples["source"] == "local_repo"
    assert local_samples["samples"][0]["has_reference_decomp"] is True

    read_sc = read_sample("just_if_vmp", repo_dir=str(tmp_path / "repo"), file_kind="script")
    assert "print('sample')" in read_sc["content"]
    read_ls = read_sample("just_if_vmp", repo_dir=str(tmp_path / "repo"), file_kind="list")
    assert {f["name"] for f in read_ls["files"]} == {"script.py", "last_decomp_result.c"}


def test_dump_reader_cache_block_export_search_and_progress(tmp_path: Path) -> None:
    huge_addr = str((1 << 100) + 12345)
    dump_obj = {
        "format_version": 1,
        "addr_encoding": "raw",
        "tmp_type_sentinel": "tmp removed",
        "producer": {"tool": "pushan", "arch": "AMD64"},
        "project": {"binary": "test.exe", "arch": "AMD64", "base_addr": str(0x140000000)},
        "function": {
            "addr": str(0x140001000),
            "name": "sub_140001000",
            "prototype": "int f(void)",
            "calling_convention": "SimCCMicrosoftAMD64",
            "normalized": True,
            "returning": True,
            "startpoint": "n0",
            "ret_sites": ["n1"],
        },
        "nodes": [
            {
                "key": "n0",
                "addr": huge_addr,
                "size": 12,
                "name": "entry",
                "simprocedure_name": None,
                "no_ret": False,
                "block_id": ["0x140001000"],
                "instruction_addrs": [huge_addr],
                "irsb": {"statements": [{"tag": "IMark"}, {"tag": "WrTmp"}]},
            },
            {
                "key": "n1",
                "addr": str(0x140001020),
                "size": 4,
                "name": "exit",
                "simprocedure_name": None,
                "no_ret": False,
                "block_id": ["0x140001020"],
                "instruction_addrs": [str(0x140001020)],
                "irsb": {"statements": [{"tag": "IMark"}]},
            },
        ],
        "callees": [],
        "edges": [{"type": "transition", "src": "n0", "dst": "n1", "outside": False}],
        "enc_addr_map": [{"enc": huge_addr, "addr": str(0x140001000)}],
        "callsite_prototypes": [],
    }
    gz_path = tmp_path / "cfg_dump.json.gz"
    gz_path.write_bytes(gzip.compress(json.dumps(dump_obj).encode("utf-8")))

    summary1 = inspect_deobf_dump(str(gz_path), include_blocks=True, max_blocks=1, export_format="mermaid")
    assert summary1["cache_hit"] is False
    assert summary1["counts"]["nodes"] == 2
    assert "flowchart TD" in summary1["graph"]
    assert "-->|transition|" in summary1["graph"]

    summary2 = inspect_deobf_dump(str(tmp_path), export_format="dot")
    assert summary2["cache_hit"] is True
    assert "digraph pushan_cfg" in summary2["graph"]

    blk = inspect_deobf_dump(str(gz_path), block_key="n0")
    assert blk["statement_count"] == 2
    assert blk["statements"][0]["tag"] == "IMark"

    c_file = tmp_path / "last_decomp_result.c"
    c_file.write_text("\n".join(f"int var_{i} = {i};" for i in range(1, 11)), encoding="utf-8")
    (tmp_path / "inst_count.txt").write_text("42", encoding="utf-8")
    (tmp_path / "total_node_count").write_text("7", encoding="utf-8")

    sliced = read_decompiled_result(str(tmp_path), start_line=2, end_line=4)
    assert sliced["content"] == "int var_2 = 2;\nint var_3 = 3;\nint var_4 = 4;"
    assert sliced["sibling_stats"] == {"inst_count.txt": "42", "total_node_count": "7"}

    searched = read_decompiled_result(str(tmp_path), search_pattern=r"var_7\b", context_lines=1)
    assert searched["total_matches"] == 1
    assert searched["matches"][0]["line_number"] == 7
    assert "6: int var_6 = 6;" in searched["matches"][0]["snippet"]

    prog = parse_pushan_progress(
        "\n".join(
            [
                "INFO - Started: symbolize_vm",
                "INFO - [timing]   symbolize_vm took 12.340000 seconds (12340.000000 milliseconds).",
                "INFO - Finished: symbolize_vm",
                "INFO - time taken so far 14.500000 seconds (14500.000000 milliseconds).",
                "INFO - Started: run_decompiler",
            ]
        )
    )
    assert prog["current_stage"] == "run_decompiler"
    assert prog["completed_stages"] == [{"stage": "symbolize_vm", "seconds": 12.34}]
    assert prog["last_elapsed_logged_sec"] == 14.5

    sample_stdout = "\n".join(
        [
            "[+] GED: 14.5",
            "[+] Similarity score: 78.25%",
            "[+] Node diff: 3",
            "[+] Edge diff: 5",
            "[+] Signed node diff: -3",
            "[+] Signed edge diff: 5",
            "[+] Original nodes: 20",
            "[+] Original edges: 25",
            "[+] Deobfuscated nodes: 17",
            "[+] Deobfuscated edges: 30",
        ]
    )
    assert parse_eval_output(sample_stdout)["similarity_percent"] == 78.25


def _wait_job(manager: JobManager, job_id: str, timeout: float = 10.0) -> dict:
    deadline = time.time() + timeout
    while time.time() < deadline:
        st = manager.get_status(job_id)
        if st["status"] != "running":
            return st
        time.sleep(0.05)
    raise AssertionError(f"Job {job_id} did not finish within {timeout}s")


def test_job_manager_tail_wait_persistence_limits_cleanup_and_async_eval(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    # O(1) tail test on >250KB file
    big_log = tmp_path / "big.log"
    big_log.write_bytes(("A" * 100 + "\n").encode("ascii") * 3000 + b"last_1\nlast_2\nlast_3\n")
    assert _tail_text(big_log, 2) == "last_2\nlast_3"

    cfg = AegisConfig(
        backend="local",
        pushan_python=sys.executable,
        eval_python=sys.executable,
        jobs_dir=str(tmp_path / "jobs"),
        max_concurrent_jobs=1,
    )
    mgr = JobManager(cfg)

    # 1. Fast return via wait_sec + stage progress parsing
    ok_script = (
        "from pathlib import Path\n"
        "Path('last_decomp_result.c').write_text('int sub_1() { return 7; }\\n', encoding='utf-8')\n"
        "print('Started: mock_stage')\n"
        "print('[timing] mock_stage took 0.12 seconds')\n"
        "print('Finished: mock_stage')\n"
    )
    done = mgr.start_deobfuscation(script_override=ok_script, timeout_sec=10, wait_sec=5.0)
    assert done["status"] == "completed"
    assert done["progress"]["completed_stages"] == [{"stage": "mock_stage", "seconds": 0.12}]

    # 2. Persistence reload across JobManager restarts + stale running -> interrupted
    stale_dir = Path(cfg.jobs_dir) / "stalejob1234"
    stale_dir.mkdir(parents=True)
    (stale_dir / "job_meta.json").write_text(
        json.dumps(
            {
                "job_id": "stalejob1234",
                "kind": "deobfuscate",
                "backend": "local",
                "workdir": str(stale_dir),
                "script_path": str(stale_dir / "script.py"),
                "command": [],
                "log_path": str(stale_dir / "mcp_run.log"),
                "timeout_sec": 60,
                "started_at": 1.0,
                "status": "running",
            }
        ),
        encoding="utf-8",
    )
    mgr2 = JobManager(cfg)
    assert mgr2.get_status("stalejob1234")["status"] == "interrupted"
    assert mgr2.get_status(done["job_id"])["status"] == "completed"

    # 3. Concurrency cap + cancel
    slow_script = "import time\ntime.sleep(10)\n"
    running_job = mgr2.start_deobfuscation(script_override=slow_script, timeout_sec=20)
    with pytest.raises(RuntimeError, match="Max concurrent jobs"):
        mgr2.start_deobfuscation(script_override=slow_script, timeout_sec=20)

    # dry_run cleanup skips running job
    dry = mgr2.cleanup_jobs(dry_run=True)
    assert running_job["job_id"] in dry["skipped_running"]
    assert "stalejob1234" in dry["removed"]

    cancelled = mgr2.cancel(running_job["job_id"])
    assert cancelled["cancelled"] is True
    assert cancelled["status"] == "cancelled"

    # 4. Async CFG evaluation
    fake_pkg = tmp_path / "fake_site" / "pushan_eval"
    fake_pkg.mkdir(parents=True)
    (fake_pkg / "__init__.py").write_text("", encoding="utf-8")
    (fake_pkg / "__main__.py").write_text(
        "print('[+] GED: 4.0')\nprint('[+] Similarity score: 91.5%')\n",
        encoding="utf-8",
    )
    orig_bin = _make_minimal_pe64(tmp_path / "orig.exe")
    pickle_file = tmp_path / "raw_ail_pickle.pickle"
    pickle_file.write_bytes(b"mock")
    old_pp = os.environ.get("PYTHONPATH", "")
    monkeypatch.setenv("PYTHONPATH", f"{tmp_path / 'fake_site'}{os.pathsep}{old_pp}" if old_pp else str(tmp_path / "fake_site"))

    eval_job = mgr2.evaluate_cfg(
        original_binary_path=str(orig_bin),
        deobfuscated_pickle_path=str(pickle_file),
        function_addr="0x140001000",
        backend="local",
        async_mode=True,
    )
    eval_done = _wait_job(mgr2, eval_job["job_id"])
    assert eval_done["status"] == "completed"
    assert eval_done["eval_metrics"]["similarity_percent"] == 91.5

    cleaned = mgr2.cleanup_jobs(dry_run=False)
    assert cleaned["removed_count"] >= 3


def _build_arm64_elf_so(path: Path) -> Path:
    """Create a valid ELF64 AArch64 .so with MBA + opaque predicate + exported symbol."""
    # eor x8, x0, x1; and x9, x0, x1; add x0, x8, x9, lsl #1; eor x10, x0, x0; cmp x10, #0; b.ne +8; ret; movz x0, #0xdead; ret
    insns = [
        0xCA010008,
        0x8A010009,
        0x8B090500,
        0xCA0A014A,  # eor x10, x10, x10
        0xF100015F,  # cmp x10, #0
        0x54000041,  # b.ne +8
        0xD65F03C0,  # ret
        0xD29BD5A0,  # movz x0, #0xdead
        0xD65F03C0,  # ret
    ]
    code = b"".join(struct.pack("<I", w) for w in insns)
    shstrtab = b"\x00.shstrtab\x00.text\x00.dynsym\x00.dynstr\x00"
    dynstr = b"\x00mba_func\x00"

    code_off = 0x1000
    dynsym_off = 0x1200
    dynstr_off = 0x1240
    shstr_off = 0x1280
    shoff = 0x1300
    buf = bytearray(shoff + 5 * 64)

    buf[0:4] = b"\x7fELF"
    buf[4], buf[5], buf[6] = 2, 1, 1
    struct.pack_into("<HHIQQQIHHHHHH", buf, 16, 3, 183, 1, 0x10000, 64, shoff, 0, 64, 56, 1, 64, 5, 1)
    # PT_LOAD RX
    struct.pack_into("<IIQQQQQQ", buf, 64, 1, 5, code_off, 0x10000, 0x10000, len(code), len(code), 0x1000)
    buf[code_off : code_off + len(code)] = code
    # Sym 1 in .dynsym
    struct.pack_into("<IBBHQQ", buf, dynsym_off + 24, 1, (1 << 4) | 2, 0, 2, 0x10000, len(code))
    buf[dynstr_off : dynstr_off + len(dynstr)] = dynstr
    buf[shstr_off : shstr_off + len(shstrtab)] = shstrtab

    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 64, 1, 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 128, 11, 1, 6, 0x10000, code_off, len(code), 0, 0, 4, 0)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 192, 17, 11, 2, 0, dynsym_off, 48, 4, 1, 8, 24)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 256, 25, 3, 2, 0, dynstr_off, len(dynstr), 0, 0, 1, 0)

    path.write_bytes(bytes(buf))
    return path


def test_mcp_server_17_tools_and_arm64_rust_integration(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    import ast

    listed = server.mcp.list_tools()
    tools = asyncio.run(listed) if inspect.isawaitable(listed) else listed
    tool_names = {t.name for t in tools}
    expected = {
        "aegis_health",
        "aegis_inspect_binary",
        "aegis_arm64_recon",
        "aegis_arm64_deobfuscate",
        "aegis_arm64_simplify_mba",
        "aegis_arm64_prove_predicate",
        "aegis_arm64_evaluate_cfg",
        "aegis_list_samples",
        "aegis_read_sample",
        "aegis_generate_script",
        "aegis_deobfuscate",
        "aegis_job_status",
        "aegis_job_cancel",
        "aegis_cleanup_jobs",
        "aegis_read_decompiled",
        "aegis_inspect_deobf_dump",
        "aegis_evaluate_cfg",
    }
    assert expected == tool_names

    test_cfg = AegisConfig(
        backend="local",
        pushan_python=sys.executable,
        eval_python=sys.executable,
        jobs_dir=str(tmp_path / "mcp_jobs"),
    )
    monkeypatch.setattr(server, "_CONFIG", test_cfg)
    monkeypatch.setattr(server, "_JOBS", JobManager(test_cfg))

    health = server.aegis_health(refresh=True)
    assert health["configured_backend"] == "local"
    assert health["backends"]["arm64_rust_engine"]["available"] is True

    # Real Rust MBA e-graph simplification & batsat SMT proving via MCP
    mba_res = server.aegis_arm64_simplify_mba("(x ^ y) + 2 * (x & y)")
    assert mba_res["simplified"] == "x + y"

    smt_true = server.aegis_arm64_prove_predicate("((x * (x + 1)) & 1) == 0")
    assert smt_true["verdict"] == "always_true"
    smt_mod = server.aegis_arm64_prove_predicate("7 * y * y - 1 != x * x")
    assert smt_mod["verdict"] == "always_true"
    smt_unk = server.aegis_arm64_prove_predicate("(x ^ y) == 0x1234")
    assert smt_unk["verdict"] == "unknown"

    # Real Rust ELF64 AArch64 .so recon + deobfuscate + dump_reader + native CFG evaluator interop
    so_path = _build_arm64_elf_so(tmp_path / "libmock_arm64.so")
    so_info = server.aegis_inspect_binary(str(so_path))
    assert so_info["arch"] == "aarch64"
    assert so_info["default_cc"] == "aarch64_aapcs"
    assert so_info["default_vsp_reg"] == "x29"

    recon_res = server.aegis_arm64_recon(str(so_path))
    assert recon_res["platform"] == "android_elf_arm64"
    assert recon_res["total_instructions_scanned"] >= 9

    arm64_deobf = server.aegis_arm64_deobfuscate(
        str(so_path),
        start_addr="0x10000",
        auto_vpc_finder=True,
        structured_c=True,
        export_format="mermaid",
        emit_ida_script=True,
    )
    assert arm64_deobf["blocks_recovered"] == 1
    assert "(x0 + x1)" in arm64_deobf["pseudocode"]
    assert "0xdead" not in arm64_deobf["pseudocode"]
    ida_path = Path(arm64_deobf["ida_script_path"])
    assert ida_path.is_file()
    ida_src = ida_path.read_text(encoding="utf-8")
    ast.parse(ida_src)
    assert "APPLY_PATCHES = False" in ida_src
    assert "ida_xref.add_cref" in ida_src
    arm64_jid = arm64_deobf["job_id"]
    assert "(x0 + x1)" in server.aegis_read_decompiled(arm64_jid)["content"]
    assert server.aegis_inspect_deobf_dump(arm64_jid)["producer"]["tool"] == "aegis-arm64"

    # Native Rust CFG evaluator (self-similarity = 1.0, GED = 0)
    dump_gz = arm64_deobf["dump_gz_path"]
    eval_res = server.aegis_arm64_evaluate_cfg(dump_gz, dump_gz)
    assert eval_res["exact_node_match"] is True
    assert eval_res["exact_edge_match"] is True
    assert eval_res["cfg_similarity"] == 1.0
    assert eval_res["ged_approx"] == 0

    # Bounded switch jump-table recovery + structured C output via MCP
    sw_insns = [
        0x7100081F,  # cmp w0, #2
        0x54000148,  # b.hi +0x28 (idx 11)
        0xD2A00041,  # movz x1, #2, lsl #16 (0x20000)
        0xF8607829,  # ldr x9, [x1, x0, lsl #3]
        0xD61F0120,  # br x9
        0xD2800220,  # movz x0, #0x11
        0xD65F03C0,  # ret
        0xD2800440,  # movz x0, #0x22
        0xD65F03C0,  # ret
        0xD2800660,  # movz x0, #0x33
        0xD65F03C0,  # ret
        0xD2801FE0,  # movz x0, #0xff
        0xD65F03C0,  # ret
    ]
    sw_code = b"".join(struct.pack("<I", w) for w in sw_insns)
    sw_ro = bytearray(32)
    for idx, ins_i in enumerate((5, 7, 9)):
        struct.pack_into("<Q", sw_ro, idx * 8, 0x10000 + ins_i * 4)
    shstrtab = b"\x00.shstrtab\x00.text\x00.rodata\x00"
    sw_buf = bytearray(0x3000)
    sw_buf[0:4] = b"\x7fELF"
    sw_buf[4], sw_buf[5], sw_buf[6] = 2, 1, 1
    struct.pack_into("<HHIQQQIHHHHHH", sw_buf, 16, 3, 183, 1, 0x10000, 64, 0x2400, 0, 64, 56, 2, 64, 4, 1)
    struct.pack_into("<IIQQQQQQ", sw_buf, 64, 1, 5, 0x1000, 0x10000, 0x10000, len(sw_code), len(sw_code), 0x1000)
    struct.pack_into("<IIQQQQQQ", sw_buf, 120, 1, 4, 0x2000, 0x20000, 0x20000, len(sw_ro), len(sw_ro), 0x1000)
    sw_buf[0x1000 : 0x1000 + len(sw_code)] = sw_code
    sw_buf[0x2000 : 0x2000 + len(sw_ro)] = sw_ro
    sw_buf[0x2200 : 0x2200 + len(shstrtab)] = shstrtab
    struct.pack_into("<IIQQQQIIQQ", sw_buf, 0x2400 + 64, 1, 3, 0, 0, 0x2200, len(shstrtab), 0, 0, 1, 0)
    struct.pack_into("<IIQQQQIIQQ", sw_buf, 0x2400 + 128, 11, 1, 6, 0x10000, 0x1000, len(sw_code), 0, 0, 4, 0)
    struct.pack_into("<IIQQQQIIQQ", sw_buf, 0x2400 + 192, 17, 1, 2, 0x20000, 0x2000, len(sw_ro), 0, 0, 8, 0)
    sw_path = tmp_path / "libswitch.so"
    sw_path.write_bytes(bytes(sw_buf))
    sw_deobf = server.aegis_arm64_deobfuscate(str(sw_path), start_addr="0x10000", structured_c=True)
    assert sw_deobf["switch_tables_recovered"] >= 1
    assert "switch (" in sw_deobf["pseudocode"]

    # Runtime overlay manifest test through MCP tool
    ov_bin = tmp_path / "ov_patch.bin"
    # Replace code at 0x10000 with: movz x0, #0x42; ret -> returns 0x42
    ov_bin.write_bytes(
        int(0xD280_0840).to_bytes(4, "little") + int(0xD65F_03C0).to_bytes(4, "little")
    )
    snap_json = tmp_path / "snap.json"
    snap_json.write_text(
        json.dumps({"regions": [{"va": "0x10000", "file": "ov_patch.bin", "readonly": True, "executable": True}]}),
        encoding="utf-8",
    )
    ov_deobf = server.aegis_arm64_deobfuscate(
        str(so_path),
        start_addr="0x10000",
        snapshot_path=str(snap_json),
    )
    assert "0x42" in ov_deobf["pseudocode"]

    sample_meta = server.aegis_read_sample("just_if_vmp")
    assert sample_meta["preset"] == "vmp"

    status = server.aegis_deobfuscate(
        script_override=(
            "import gzip, json\n"
            "from pathlib import Path\n"
            "Path('last_decomp_result.c').write_text('void fn_target() {}\\n', encoding='utf-8')\n"
            "doc = {'format_version': 1, 'nodes': [{'key': 'n0', 'addr': '4096', 'irsb': {'statements': []}}], 'edges': [], 'function': {'addr': '4096', 'name': 'f'}}\n"
            "Path('out.json.gz').write_bytes(gzip.compress(json.dumps(doc).encode()))\n"
        ),
        backend="local",
        wait_sec=10.0,
    )
    assert status["status"] == "completed"
    jid = status["job_id"]

    # List jobs via omitted job_id
    all_jobs = server.aegis_job_status()
    assert all_jobs["total_jobs"] >= 3

    # Read decompiled & inspect dump directly by job_id
    c_res = server.aegis_read_decompiled(jid, search_pattern="fn_target")
    assert c_res["total_matches"] == 1

    dump_res = server.aegis_inspect_deobf_dump(jid, export_format="mermaid")
    assert "flowchart TD" in dump_res["graph"]

    cleanup_res = server.aegis_cleanup_jobs()
    assert jid in cleanup_res["removed"]
