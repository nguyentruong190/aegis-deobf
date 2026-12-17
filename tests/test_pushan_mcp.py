"""Unit and integration tests for pushan-mcp."""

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

from pushan_mcp.binary_info import inspect_binary, shannon_entropy
from pushan_mcp.config import PushanConfig, detect_environment, load_config, win_to_wsl_path
from pushan_mcp.dump_reader import inspect_deobf_dump, parse_eval_output, read_decompiled_result
from pushan_mcp.runner import JobManager
from pushan_mcp.script_gen import PRESETS, generate_pushan_script, list_samples, parse_addr
from pushan_mcp import server


def _make_minimal_pe64(path: Path) -> Path:
    """Create a valid minimal PE32+ executable with .text and high-entropy .vmp0 sections."""
    buf = bytearray(0x600)
    buf[0:2] = b"MZ"
    e_lfanew = 0x80
    struct.pack_into("<I", buf, 0x3C, e_lfanew)
    buf[e_lfanew : e_lfanew + 4] = b"PE\x00\x00"

    coff_off = e_lfanew + 4
    opt_size = 0xF0
    struct.pack_into("<HHIIIHH", buf, coff_off, 0x8664, 2, 0, 0, 0, opt_size, 0x0022)

    opt_off = coff_off + 20
    struct.pack_into("<H", buf, opt_off, 0x20B)  # PE32+
    struct.pack_into("<I", buf, opt_off + 16, 0x1000)  # AddressOfEntryPoint
    struct.pack_into("<Q", buf, opt_off + 24, 0x140000000)  # ImageBase

    sec_off = opt_off + opt_size
    # Section 1: .text
    struct.pack_into("<8sIIIIIIHI", buf, sec_off, b".text\x00\x00\x00", 0x100, 0x1000, 0x100, 0x300, 0, 0, 0, 0x60000020)
    # Section 2: .vmp0
    struct.pack_into("<8sIIIIIIHI", buf, sec_off + 40, b".vmp0\x00\x00\x00", 0x200, 0x2000, 0x200, 0x400, 0, 0, 0, 0xE0000020)

    buf[0x300:0x400] = b"\x90" * 0x100
    buf[0x400:0x600] = bytes((i * 73 + 19) & 0xFF for i in range(0x200))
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
    # e_ident
    buf[0:4] = b"\x7fELF"
    buf[4] = 2  # ELF64
    buf[5] = 1  # LE
    buf[6] = 1  # EV_CURRENT

    struct.pack_into(
        "<HHIQQQIHHHHHH",
        buf,
        16,
        2,  # ET_EXEC
        62,  # EM_X86_64
        1,
        0x401000,  # e_entry
        0,
        shoff,
        0,
        ehdr_size,
        0,
        0,
        64,
        4,
        1,  # e_shstrndx
    )

    buf[shstr_off : shstr_off + len(shstrtab)] = shstrtab
    buf[text_off : text_off + len(text_data)] = text_data
    buf[vm_off : vm_off + len(vm_data)] = vm_data

    # Section 0: NULL
    # Section 1: .shstrtab (type=3 SHT_STRTAB)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 64, 1, 3, 0, 0, shstr_off, len(shstrtab), 0, 0, 1, 0)
    # Section 2: .text (type=1, SHF_EXECINSTR=4 | SHF_ALLOC=2)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 128, 11, 1, 6, 0x401000, text_off, len(text_data), 0, 0, 16, 0)
    # Section 3: .vmcode (type=1, SHF_EXECINSTR=4 | SHF_ALLOC=2)
    struct.pack_into("<IIQQQQIIQQ", buf, shoff + 192, 17, 1, 6, 0x402000, vm_off, len(vm_data), 0, 0, 16, 0)

    path.write_bytes(bytes(buf))
    return path


def test_config_win_to_wsl_and_env(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    assert win_to_wsl_path(r"D:\AI Code\Tiktok_android\sample.exe") == "/mnt/d/AI Code/Tiktok_android/sample.exe"
    assert win_to_wsl_path("c:/work/test") == "/mnt/c/work/test"
    assert win_to_wsl_path("/opt/pushan/bin/python") == "/opt/pushan/bin/python"

    monkeypatch.setenv("PUSHAN_BACKEND", "local")
    monkeypatch.setenv("PUSHAN_PYTHON", sys.executable)
    monkeypatch.setenv("PUSHAN_JOBS_DIR", str(tmp_path / "jobs"))
    cfg = load_config()
    assert cfg.backend == "local"
    assert cfg.pushan_python == sys.executable
    assert cfg.resolved_jobs_dir() == tmp_path / "jobs"

    env = detect_environment(cfg)
    assert env["configured_backend"] == "local"
    assert env["effective_backend"] == "local"


def test_binary_info_pe_elf_and_raw(tmp_path: Path) -> None:
    pe_path = _make_minimal_pe64(tmp_path / "sample.vmp.exe")
    pe_info = inspect_binary(str(pe_path), entropy_threshold=5.0)
    assert pe_info["format"] == "PE32+"
    assert pe_info["arch"] == "amd64"
    assert pe_info["bits"] == 64
    assert pe_info["entry_point"] == "0x140001000"
    assert pe_info["suggested_preset"] == "vmp"
    assert ["0x140002000", "0x140002200"] in pe_info["suggested_byte_code_regions"]

    elf_path = _make_minimal_elf64(tmp_path / "chal_elf")
    elf_info = inspect_binary(str(elf_path), entropy_threshold=5.0)
    assert elf_info["format"] == "ELF64"
    assert elf_info["arch"] == "amd64"
    assert elf_info["entry_point"] == "0x401000"
    assert elf_info["default_cc"] == "sysv_amd64"
    assert ["0x402000", "0x402100"] in elf_info["suggested_byte_code_regions"]

    raw_path = tmp_path / "dump.bin"
    raw_path.write_bytes(b"\x00\x01\x02\x03" * 32)
    raw_info = inspect_binary(str(raw_path))
    assert raw_info["format"] == "raw"
    assert raw_info["suggested_preset"] == "custom"
    assert shannon_entropy(b"") == 0.0

    with pytest.raises(FileNotFoundError):
        inspect_binary(str(tmp_path / "missing.exe"))


def test_script_gen_all_presets_and_validation(tmp_path: Path) -> None:
    assert parse_addr("0x1401a67c6") == 0x1401A67C6
    assert parse_addr(4198400) == 4198400
    for bad in (True, -1, "", "not_hex"):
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
        )
        ast.parse(code)
        assert "VMDeobfuscation(" in code
        assert "vm_deob_dump_path" in code

    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", preset="invalid_preset")
    with pytest.raises(ValueError):
        generate_pushan_script("a.exe", "0x1000", extra_options={"nonexistent_kwarg": True})

    # Sample catalog and local repo listing
    builtin = list_samples(query="themida")
    assert builtin["source"] == "builtin_catalog"
    assert any("themida" in item["name"] for item in builtin["samples"])

    sample_dir = tmp_path / "repo" / "samples" / "just_if_vmp"
    sample_dir.mkdir(parents=True)
    (sample_dir / "script.py").write_text("# sample", encoding="utf-8")
    (sample_dir / "last_decomp_result.c").write_text("int main() { return 0; }", encoding="utf-8")
    local_samples = list_samples(repo_dir=str(tmp_path / "repo"))
    assert local_samples["source"] == "local_repo"
    assert local_samples["samples"][0]["has_reference_decomp"] is True


def test_dump_reader_and_eval_parser(tmp_path: Path) -> None:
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

    summary = inspect_deobf_dump(str(gz_path), include_blocks=True, max_blocks=1)
    assert summary["counts"]["nodes"] == 2
    assert summary["counts"]["edges"] == 1
    assert summary["counts"]["vex_statements"] == 3
    assert summary["edge_types"] == {"transition": 1}
    assert summary["blocks_truncated"] is True
    assert "(101b)" in summary["blocks_preview"][0]["addr"]

    c_file = tmp_path / "last_decomp_result.c"
    c_file.write_text("\n".join(f"line_{i};" for i in range(1, 11)), encoding="utf-8")
    (tmp_path / "inst_count.txt").write_text("42", encoding="utf-8")
    (tmp_path / "total_node_count").write_text("7", encoding="utf-8")

    sliced = read_decompiled_result(str(tmp_path), start_line=2, end_line=4)
    assert sliced["total_lines"] == 10
    assert sliced["content"] == "line_2;\nline_3;\nline_4;"
    assert sliced["truncated"] is True
    assert sliced["sibling_stats"] == {"inst_count.txt": "42", "total_node_count": "7"}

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
    metrics = parse_eval_output(sample_stdout)
    assert metrics == {
        "ged": 14.5,
        "similarity_percent": 78.25,
        "node_diff": 3,
        "edge_diff": 5,
        "signed_node_diff": -3,
        "signed_edge_diff": 5,
        "original_nodes": 20,
        "original_edges": 25,
        "deobfuscated_nodes": 17,
        "deobfuscated_edges": 30,
    }


def _wait_job(manager: JobManager, job_id: str, timeout: float = 10.0) -> dict:
    deadline = time.time() + timeout
    while time.time() < deadline:
        st = manager.get_status(job_id)
        if st["status"] != "running":
            return st
        time.sleep(0.05)
    raise AssertionError(f"Job {job_id} did not finish within {timeout}s")


def test_job_manager_run_timeout_cancel_and_eval(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    cfg = PushanConfig(
        backend="local",
        pushan_python=sys.executable,
        eval_python=sys.executable,
        jobs_dir=str(tmp_path / "jobs"),
    )
    mgr = JobManager(cfg)

    # 1. Successful job with artifact creation
    ok_script = (
        "from pathlib import Path\n"
        "Path('last_decomp_result.c').write_text('int sub_1() { return 7; }\\n', encoding='utf-8')\n"
        "Path('inst_count.txt').write_text('15', encoding='utf-8')\n"
        "print('done mock deobfuscation')\n"
    )
    started = mgr.start_deobfuscation(script_override=ok_script, timeout_sec=10)
    done = _wait_job(mgr, started["job_id"])
    assert done["status"] == "completed"
    assert done["exit_code"] == 0
    assert "last_decomp_result.c" in done["artifacts"]
    assert "done mock deobfuscation" in done["log_tail"]

    # 2. Timeout enforcement
    slow_script = "import time\ntime.sleep(10)\n"
    slow_job = mgr.start_deobfuscation(script_override=slow_script, timeout_sec=1)
    timed_out = _wait_job(mgr, slow_job["job_id"], timeout=10.0)
    assert timed_out["status"] == "timeout"

    # 3. Cancellation
    cancel_job = mgr.start_deobfuscation(script_override=slow_script, timeout_sec=20)
    cancelled = mgr.cancel(cancel_job["job_id"])
    assert cancelled["cancelled"] is True
    assert cancelled["status"] == "cancelled"

    # 4. CFG evaluation subprocess round-trip using a fake pushan_eval module
    fake_pkg = tmp_path / "fake_site" / "pushan_eval"
    fake_pkg.mkdir(parents=True)
    (fake_pkg / "__init__.py").write_text("", encoding="utf-8")
    (fake_pkg / "__main__.py").write_text(
        "print('[+] GED: 4.0')\n"
        "print('[+] Similarity score: 91.5%')\n"
        "print('[+] Original nodes: 10')\n"
        "print('[+] Deobfuscated nodes: 11')\n",
        encoding="utf-8",
    )
    orig_bin = _make_minimal_pe64(tmp_path / "orig.exe")
    pickle_file = tmp_path / "raw_ail_pickle.pickle"
    pickle_file.write_bytes(b"mock")

    old_pp = os.environ.get("PYTHONPATH", "")
    new_pp = f"{tmp_path / 'fake_site'}{os.pathsep}{old_pp}" if old_pp else str(tmp_path / "fake_site")
    monkeypatch.setenv("PYTHONPATH", new_pp)

    eval_res = mgr.evaluate_cfg(
        original_binary_path=str(orig_bin),
        deobfuscated_pickle_path=str(pickle_file),
        function_addr="0x140001000",
        backend="local",
    )
    assert eval_res["exit_code"] == 0
    assert eval_res["metrics"]["ged"] == 4.0
    assert eval_res["metrics"]["similarity_percent"] == 91.5


def test_mcp_server_tools_registered_and_roundtrip(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    listed = server.mcp.list_tools()
    tools = asyncio.run(listed) if inspect.isawaitable(listed) else listed
    tool_names = {t.name for t in tools}
    expected = {
        "pushan_health",
        "pushan_inspect_binary",
        "pushan_list_samples",
        "pushan_generate_script",
        "pushan_deobfuscate",
        "pushan_job_status",
        "pushan_job_cancel",
        "pushan_read_decompiled",
        "pushan_inspect_deobf_dump",
        "pushan_evaluate_cfg",
    }
    assert expected.issubset(tool_names)

    test_cfg = PushanConfig(
        backend="local",
        pushan_python=sys.executable,
        eval_python=sys.executable,
        jobs_dir=str(tmp_path / "mcp_jobs"),
    )
    monkeypatch.setattr(server, "_CONFIG", test_cfg)
    monkeypatch.setattr(server, "_JOBS", JobManager(test_cfg))

    health = server.pushan_health()
    assert health["configured_backend"] == "local"

    pe_path = _make_minimal_pe64(tmp_path / "target.vmp.exe")
    inspected = server.pushan_inspect_binary(str(pe_path))
    assert inspected["suggested_preset"] == "vmp"

    gen = server.pushan_generate_script(
        binary_path=str(pe_path),
        start_addr="0x140001000",
        preset="vmp",
        output_script_path=str(tmp_path / "generated_script.py"),
    )
    assert Path(gen["saved_to"]).is_file()
    ast.parse(gen["script"])

    job = server.pushan_deobfuscate(
        script_override=(
            "from pathlib import Path\n"
            "Path('last_decomp_result.c').write_text('void fn() {}\\n', encoding='utf-8')\n"
        ),
        backend="local",
    )
    deadline = time.time() + 10.0
    status = {}
    while time.time() < deadline:
        status = server.pushan_job_status(job["job_id"])
        if status["status"] != "running":
            break
        time.sleep(0.05)
    assert status["status"] == "completed"

    c_res = server.pushan_read_decompiled(status["workdir"])
    assert "void fn()" in c_res["content"]
