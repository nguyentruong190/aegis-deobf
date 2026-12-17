"""Pure-Python PE/ELF binary inspection, entropy analysis, exports, TLS callbacks, and VM hints."""

from __future__ import annotations

import hashlib
import math
import mmap
import struct
from collections import Counter
from pathlib import Path
from typing import Any

_PE_MACHINES = {
    0x014C: ("x86", 32),
    0x8664: ("amd64", 64),
    0xAA64: ("aarch64", 64),
    0x01C0: ("arm", 32),
    0x01C4: ("arm", 32),
}

_ELF_MACHINES = {
    3: ("x86", 32),
    62: ("amd64", 64),
    40: ("arm", 32),
    183: ("aarch64", 64),
    8: ("mips", 32),
    243: ("riscv", 64),
}

_IMAGE_SCN_MEM_EXECUTE = 0x20000000
_SHF_EXECINSTR = 0x4
_MAX_FULL_ENTROPY_BYTES = 16 * 1024 * 1024
_SAMPLE_CHUNK_BYTES = 256 * 1024
_SAMPLE_CHUNK_COUNT = 16


def shannon_entropy(data: bytes | bytearray | memoryview) -> float:
    """Return Shannon entropy in bits per byte (0.0 .. 8.0) using C-accelerated Counter."""
    total = len(data)
    if total == 0:
        return 0.0
    counts = Counter(data)
    entropy = 0.0
    for count in counts.values():
        if count:
            p = count / total
            entropy -= p * math.log2(p)
    return round(entropy, 4)


def _file_entropy(data: Any) -> tuple[float, bool]:
    total = len(data)
    if total <= _MAX_FULL_ENTROPY_BYTES:
        return shannon_entropy(memoryview(data) if not isinstance(data, memoryview) else data), False
    # ponytail: 4MB evenly spaced sample for >16MB dumps -> stream full histogram if exact entropy needed
    counts: Counter[int] = Counter()
    sampled = 0
    step = max(1, (total - _SAMPLE_CHUNK_BYTES) // max(1, _SAMPLE_CHUNK_COUNT - 1))
    mv = memoryview(data)
    for idx in range(_SAMPLE_CHUNK_COUNT):
        off = min(total - _SAMPLE_CHUNK_BYTES, idx * step)
        chunk = mv[off : off + _SAMPLE_CHUNK_BYTES]
        counts.update(chunk)
        sampled += len(chunk)
    entropy = 0.0
    for count in counts.values():
        if count:
            p = count / sampled
            entropy -= p * math.log2(p)
    return round(entropy, 4), True


def _detect_obfuscator(sections: list[dict], entropy_threshold: float) -> dict:
    names = [sec["name"].lower() for sec in sections]
    hints: list[str] = []
    suggested_preset = "custom"

    if any(name.startswith(".vmp") for name in names):
        hints.append("VMProtect sections detected (.vmp*)")
        suggested_preset = "vmp"
    if any(tag in name for name in names for tag in (".themida", ".winlice", ".oreans", ".boot")):
        hints.append("Themida / WinLicense sections detected")
        suggested_preset = "themida"
    if any(tag in name for name in names for tag in (".cv", ".vlizer")):
        hints.append("Code Virtualizer section detected")
        if suggested_preset == "custom":
            suggested_preset = "themida"
    if any(name in ("upx0", "upx1", ".upx") for name in names):
        hints.append("UPX packer sections detected (unpack before VM deobfuscation if applicable)")
    if any(".enigma" in name for name in names):
        hints.append("Enigma Protector sections detected")
    if any(".obsid" in name for name in names):
        hints.append("Obsidium protector sections detected")

    high_entropy_sections = [
        sec for sec in sections if sec["entropy"] >= entropy_threshold and sec["virtual_size"] > 0
    ]
    if high_entropy_sections and not hints:
        hints.append(f"{len(high_entropy_sections)} high-entropy section(s) >= {entropy_threshold:.2f}")

    byte_code_regions = [
        [sec["va_start"], sec["va_end"]]
        for sec in high_entropy_sections
        if sec["va_start_int"] > 0 and sec["va_end_int"] > sec["va_start_int"]
    ]

    return {
        "hints": hints,
        "suggested_preset": suggested_preset,
        "suggested_byte_code_regions": byte_code_regions,
    }


def _rva_to_offset(sections_raw: list[tuple[int, int, int, int]], rva: int, data_len: int) -> int | None:
    if rva <= 0:
        return None
    first_vaddr = min((s[0] for s in sections_raw if s[0] > 0), default=0)
    if first_vaddr and rva < first_vaddr and rva < data_len:
        return rva
    for vaddr, vsize, raw_ptr, raw_size in sections_raw:
        span = max(vsize, raw_size)
        if vaddr <= rva < vaddr + span:
            delta = rva - vaddr
            if delta < raw_size and raw_ptr + delta < data_len:
                return raw_ptr + delta
            return None
    return None


def _read_cstr(data: Any, offset: int | None, limit: int = 128) -> str:
    if offset is None or offset < 0 or offset >= len(data):
        return ""
    raw = bytes(data[offset : min(len(data), offset + limit)])
    nul = raw.find(b"\x00")
    if nul != -1:
        raw = raw[:nul]
    return raw.decode("ascii", errors="replace")


def _parse_pe_exports(
    data: Any,
    sections_raw: list[tuple[int, int, int, int]],
    dd_off: int,
    num_dd: int,
    image_base: int,
) -> list[dict]:
    if num_dd < 1 or dd_off + 8 > len(data):
        return []
    exp_rva, exp_size = struct.unpack_from("<II", data, dd_off)
    if not exp_rva or not exp_size:
        return []
    exp_off = _rva_to_offset(sections_raw, exp_rva, len(data))
    if exp_off is None or exp_off + 40 > len(data):
        return []

    _, _, _, _, _, ord_base, num_funcs, num_names, funcs_rva, names_rva, ords_rva = struct.unpack_from(
        "<IIHHIIIIIII", data, exp_off
    )
    funcs_off = _rva_to_offset(sections_raw, funcs_rva, len(data))
    names_off = _rva_to_offset(sections_raw, names_rva, len(data))
    ords_off = _rva_to_offset(sections_raw, ords_rva, len(data))
    if funcs_off is None or names_off is None or ords_off is None:
        return []

    exports: list[dict] = []
    cap = min(num_names, 64)
    for idx in range(cap):
        if names_off + idx * 4 + 4 > len(data) or ords_off + idx * 2 + 2 > len(data):
            break
        name_rva = struct.unpack_from("<I", data, names_off + idx * 4)[0]
        ord_idx = struct.unpack_from("<H", data, ords_off + idx * 2)[0]
        if ord_idx >= min(num_funcs, 4096) or funcs_off + ord_idx * 4 + 4 > len(data):
            continue
        func_rva = struct.unpack_from("<I", data, funcs_off + ord_idx * 4)[0]
        if func_rva == 0:
            continue
        name = _read_cstr(data, _rva_to_offset(sections_raw, name_rva, len(data)))
        exports.append(
            {
                "name": name or f"ord_{ord_base + ord_idx}",
                "ordinal": ord_base + ord_idx,
                "va": hex(image_base + func_rva),
            }
        )
    return exports


def _parse_pe_tls(
    data: Any,
    sections_raw: list[tuple[int, int, int, int]],
    dd_off: int,
    num_dd: int,
    image_base: int,
    is_pe64: bool,
) -> list[str]:
    if num_dd <= 9 or dd_off + 10 * 8 > len(data):
        return []
    tls_rva, tls_size = struct.unpack_from("<II", data, dd_off + 9 * 8)
    if not tls_rva or not tls_size:
        return []
    tls_off = _rva_to_offset(sections_raw, tls_rva, len(data))
    if tls_off is None:
        return []

    if is_pe64:
        if tls_off + 32 > len(data):
            return []
        cb_va = struct.unpack_from("<Q", data, tls_off + 24)[0]
        ptr_fmt, ptr_size = "<Q", 8
    else:
        if tls_off + 16 > len(data):
            return []
        cb_va = struct.unpack_from("<I", data, tls_off + 12)[0]
        ptr_fmt, ptr_size = "<I", 4

    if cb_va < image_base:
        return []
    cb_off = _rva_to_offset(sections_raw, cb_va - image_base, len(data))
    if cb_off is None:
        return []

    callbacks: list[str] = []
    for idx in range(16):
        pos = cb_off + idx * ptr_size
        if pos + ptr_size > len(data):
            break
        val = struct.unpack_from(ptr_fmt, data, pos)[0]
        if val == 0:
            break
        callbacks.append(hex(val))
    return callbacks


def _parse_pe(data: Any, entropy_threshold: float) -> dict | None:
    total_len = len(data)
    if total_len < 0x40 or data[:2] != b"MZ":
        return None
    e_lfanew = struct.unpack_from("<I", data, 0x3C)[0]
    if e_lfanew + 24 > total_len or data[e_lfanew : e_lfanew + 4] != b"PE\x00\x00":
        return None

    coff_off = e_lfanew + 4
    machine, num_sections, _, _, _, opt_size, characteristics = struct.unpack_from("<HHIIIHH", data, coff_off)
    opt_off = coff_off + 20
    if opt_off + 2 > total_len or opt_off + opt_size > total_len:
        return None

    magic = struct.unpack_from("<H", data, opt_off)[0]
    dd_off: int | None = None
    num_dd = 0
    is_pe64 = False
    if magic == 0x10B and opt_size >= 32:
        entry_rva = struct.unpack_from("<I", data, opt_off + 16)[0]
        image_base = struct.unpack_from("<I", data, opt_off + 28)[0]
        pe_type = "PE32"
        if opt_size >= 96:
            num_dd = min(struct.unpack_from("<I", data, opt_off + 92)[0], 16)
            dd_off = opt_off + 96
    elif magic == 0x20B and opt_size >= 32:
        entry_rva = struct.unpack_from("<I", data, opt_off + 16)[0]
        image_base = struct.unpack_from("<Q", data, opt_off + 24)[0]
        pe_type = "PE32+"
        is_pe64 = True
        if opt_size >= 112:
            num_dd = min(struct.unpack_from("<I", data, opt_off + 108)[0], 16)
            dd_off = opt_off + 112
    else:
        entry_rva = 0
        image_base = 0
        pe_type = f"PE(0x{magic:x})"

    arch_name, bits = _PE_MACHINES.get(machine, (f"unknown(0x{machine:x})", 64 if magic == 0x20B else 32))
    sec_table_off = opt_off + opt_size
    sections: list[dict] = []
    sections_raw: list[tuple[int, int, int, int]] = []
    mv = memoryview(data)

    for idx in range(num_sections):
        off = sec_table_off + idx * 40
        if off + 40 > total_len:
            break
        raw_name, vsize, vaddr, raw_size, raw_ptr, _, _, _, sec_chars = struct.unpack_from("<8sIIIIIIHI", data, off)
        name = raw_name.split(b"\x00", 1)[0].decode("ascii", errors="replace")
        raw_slice = mv[raw_ptr : min(total_len, raw_ptr + raw_size)] if raw_size > 0 and raw_ptr < total_len else b""
        va_start = image_base + vaddr
        va_size = max(vsize, raw_size)
        sections_raw.append((vaddr, vsize, raw_ptr, raw_size))
        sections.append(
            {
                "name": name,
                "va_start": hex(va_start),
                "va_end": hex(va_start + va_size),
                "va_start_int": va_start,
                "va_end_int": va_start + va_size,
                "virtual_size": vsize,
                "raw_size": raw_size,
                "raw_offset": hex(raw_ptr),
                "executable": bool(sec_chars & _IMAGE_SCN_MEM_EXECUTE),
                "characteristics": hex(sec_chars),
                "entropy": shannon_entropy(raw_slice),
            }
        )

    exports = _parse_pe_exports(data, sections_raw, dd_off, num_dd, image_base) if dd_off is not None else []
    tls_callbacks = (
        _parse_pe_tls(data, sections_raw, dd_off, num_dd, image_base, is_pe64) if dd_off is not None else []
    )

    obf = _detect_obfuscator(sections, entropy_threshold)
    if tls_callbacks:
        obf["hints"].append(f"{len(tls_callbacks)} TLS callback(s) present (inspect before entry point)")

    for sec in sections:
        sec.pop("va_start_int", None)
        sec.pop("va_end_int", None)

    return {
        "format": pe_type,
        "arch": arch_name,
        "bits": bits,
        "is_dll": bool(characteristics & 0x2000),
        "image_base": hex(image_base),
        "entry_point": hex(image_base + entry_rva) if entry_rva else None,
        "default_vsp_reg": "rbp" if bits == 64 else "ebp",
        "default_cc": "ms_amd64" if bits == 64 else "ms_cdecl",
        "sections": sections,
        "exports": exports,
        "tls_callbacks": tls_callbacks,
        **obf,
    }


def _parse_elf(data: Any, entropy_threshold: float) -> dict | None:
    total_len = len(data)
    if total_len < 52 or data[:4] != b"\x7fELF":
        return None
    ei_class = data[4]
    ei_data = data[5]
    endian = "<" if ei_data == 1 else ">" if ei_data == 2 else None
    if endian is None or ei_class not in (1, 2):
        return None

    if ei_class == 2:
        if total_len < 64:
            return None
        _, e_machine, _, e_entry, _, e_shoff, _, _, _, _, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
            f"{endian}HHIQQQIHHHHHH", data, 16
        )
        sh_fmt = f"{endian}IIQQQQIIQQ"
        sh_min_size = 64
        bits = 64
    else:
        _, e_machine, _, e_entry, _, e_shoff, _, _, _, _, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
            f"{endian}HHIIIIIHHHHHH", data, 16
        )
        sh_fmt = f"{endian}IIIIIIIIII"
        sh_min_size = 40
        bits = 32

    shstrtab = b""
    if e_shoff > 0 and e_shentsize >= sh_min_size and e_shstrndx < e_shnum:
        str_hdr_off = e_shoff + e_shstrndx * e_shentsize
        if str_hdr_off + sh_min_size <= total_len:
            fields = struct.unpack_from(sh_fmt, data, str_hdr_off)
            str_off, str_size = fields[4], fields[5]
            if str_off + str_size <= total_len:
                shstrtab = bytes(data[str_off : str_off + str_size])

    sections: list[dict] = []
    mv = memoryview(data)
    if e_shoff > 0 and e_shentsize >= sh_min_size:
        for idx in range(e_shnum):
            hdr_off = e_shoff + idx * e_shentsize
            if hdr_off + sh_min_size > total_len:
                break
            sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, *_ = struct.unpack_from(sh_fmt, data, hdr_off)
            name = ""
            if sh_name < len(shstrtab):
                end = shstrtab.find(b"\x00", sh_name)
                raw_name = shstrtab[sh_name:] if end == -1 else shstrtab[sh_name:end]
                name = raw_name.decode("ascii", errors="replace")
            raw_slice = (
                mv[sh_offset : min(total_len, sh_offset + sh_size)]
                if sh_type != 8 and sh_size > 0 and sh_offset < total_len
                else b""
            )
            sections.append(
                {
                    "name": name or f"section_{idx}",
                    "va_start": hex(sh_addr),
                    "va_end": hex(sh_addr + sh_size),
                    "va_start_int": sh_addr,
                    "va_end_int": sh_addr + sh_size,
                    "virtual_size": sh_size,
                    "raw_size": 0 if sh_type == 8 else len(raw_slice),
                    "raw_offset": hex(sh_offset),
                    "executable": bool(sh_flags & _SHF_EXECINSTR),
                    "characteristics": hex(sh_flags),
                    "entropy": shannon_entropy(raw_slice),
                }
            )

    arch_name, inferred_bits = _ELF_MACHINES.get(e_machine, (f"unknown({e_machine})", bits))
    obf = _detect_obfuscator(sections, entropy_threshold)
    for sec in sections:
        sec.pop("va_start_int", None)
        sec.pop("va_end_int", None)

    default_vsp = {"aarch64": "x29", "arm": "r11", "amd64": "rbp"}.get(arch_name, "ebp")
    default_cc = {
        "aarch64": "aarch64_aapcs",
        "arm": "arm_aapcs",
        "amd64": "sysv_amd64",
    }.get(arch_name, "cdecl")

    return {
        "format": f"ELF{bits}",
        "arch": arch_name,
        "bits": inferred_bits,
        "endian": "little" if endian == "<" else "big",
        "entry_point": hex(e_entry) if e_entry else None,
        "default_vsp_reg": default_vsp,
        "default_cc": default_cc,
        "sections": sections,
        **obf,
    }


def _parse_macho(data: Any, entropy_threshold: float) -> dict | None:
    total_len = len(data)
    if total_len < 32:
        return None
    magic_le = struct.unpack_from("<I", data, 0)[0]
    magic_be = struct.unpack_from(">I", data, 0)[0]

    slice_off = 0
    slice_len = total_len
    is_fat = False

    if magic_be in (0xCAFEBABE, 0xCAFEBABF):
        is_fat = True
        nfat = struct.unpack_from(">I", data, 4)[0]
        entry_sz = 20 if magic_be == 0xCAFEBABE else 32
        chosen = None
        for idx in range(min(nfat, 16)):
            off = 8 + idx * entry_sz
            if off + entry_sz > total_len:
                break
            if magic_be == 0xCAFEBABE:
                cputype, _, f_off, f_sz, _ = struct.unpack_from(">IIIII", data, off)
            else:
                cputype, _, f_off, f_sz, _, _ = struct.unpack_from(">IIQQII", data, off)
            if cputype == 0x0100000C:
                chosen = (int(f_off), int(f_sz))
                break
        if chosen is None:
            return None
        slice_off, slice_len = chosen
        if slice_off + 32 > total_len:
            return None
        magic_le = struct.unpack_from("<I", data, slice_off)[0]

    if magic_le not in (0xFEEDFACF, 0xCFFAEDFE):
        return None
    endian = "<" if magic_le == 0xFEEDFACF else ">"
    _, cputype, _, _, ncmds, sizeofcmds, _ = struct.unpack_from(f"{endian}IIIIIII", data, slice_off)

    arch_name = "aarch64" if cputype == 0x0100000C else f"macho_cpu(0x{cputype:x})"
    sections: list[dict] = []
    text_base = 0
    entry_off: int | None = None
    mv = memoryview(data)
    cmd_pos = slice_off + 32
    cmd_limit = min(total_len, cmd_pos + sizeofcmds)

    for _ in range(min(ncmds, 256)):
        if cmd_pos + 8 > cmd_limit:
            break
        cmd, cmdsize = struct.unpack_from(f"{endian}II", data, cmd_pos)
        if cmdsize < 8 or cmd_pos + cmdsize > cmd_limit:
            break
        if cmd == 0x19 and cmdsize >= 72:  # LC_SEGMENT_64
            segname_raw, vmaddr, vmsize, fileoff, filesize, _, initprot, nsects, _ = struct.unpack_from(
                f"{endian}16sQQQQIIII", data, cmd_pos + 8
            )
            segname = segname_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
            if segname == "__TEXT":
                text_base = vmaddr
            sec_pos = cmd_pos + 72
            for _ in range(min(nsects, 128)):
                if sec_pos + 80 > cmd_pos + cmdsize:
                    break
                s_name_raw, s_seg_raw, s_addr, s_size, s_off, _, _, _, s_flags = struct.unpack_from(
                    f"{endian}16s16sQQIIIII", data, sec_pos
                )
                s_name = s_name_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                s_seg = s_seg_raw.split(b"\x00", 1)[0].decode("ascii", errors="replace")
                abs_off = slice_off + s_off
                raw_slice = mv[abs_off : min(total_len, abs_off + s_size)] if s_off > 0 and abs_off < total_len else b""
                is_exec = bool((s_flags & 0x80000400) or (initprot & 0x4))
                sections.append(
                    {
                        "name": f"{s_seg}.{s_name}",
                        "va_start": hex(s_addr),
                        "va_end": hex(s_addr + s_size),
                        "va_start_int": s_addr,
                        "va_end_int": s_addr + s_size,
                        "virtual_size": s_size,
                        "raw_size": len(raw_slice),
                        "raw_offset": hex(abs_off),
                        "executable": is_exec,
                        "characteristics": hex(s_flags),
                        "entropy": shannon_entropy(raw_slice),
                    }
                )
                sec_pos += 80
        elif cmd == 0x80000028 and cmdsize >= 24:  # LC_MAIN
            entry_off = struct.unpack_from(f"{endian}Q", data, cmd_pos + 8)[0]

        cmd_pos += cmdsize

    obf = _detect_obfuscator(sections, entropy_threshold)
    for sec in sections:
        sec.pop("va_start_int", None)
        sec.pop("va_end_int", None)

    return {
        "format": "Mach-O FAT (ARM64)" if is_fat else "Mach-O 64",
        "arch": arch_name,
        "bits": 64,
        "endian": "little" if endian == "<" else "big",
        "entry_point": hex(text_base + entry_off) if entry_off is not None and text_base else None,
        "default_vsp_reg": "x29" if arch_name == "aarch64" else "rbp",
        "default_cc": "aarch64_aapcs" if arch_name == "aarch64" else "sysv_amd64",
        "sections": sections,
        **obf,
    }


def _inspect_buffer(data: Any, base: dict, entropy_threshold: float) -> dict:
    file_ent, sampled = _file_entropy(data)
    base["file_entropy"] = file_ent
    base["entropy_sampled"] = sampled
    parsed = _parse_pe(data, entropy_threshold) or _parse_elf(data, entropy_threshold) or _parse_macho(data, entropy_threshold)
    if parsed is None:
        return {
            **base,
            "format": "raw",
            "arch": "unknown",
            "bits": None,
            "entry_point": None,
            "sections": [],
            "hints": ["Unrecognized header; treat as raw blob or memory dump (set base_addr/start_addr explicitly)."],
            "suggested_preset": "custom",
            "suggested_byte_code_regions": [],
        }
    return {**base, **parsed}


def inspect_binary(path: str, entropy_threshold: float = 5.0) -> dict:
    """Inspect a PE, ELF, or raw memory dump binary using streaming SHA-256 and mmap."""
    target = Path(path)
    if not target.is_file():
        raise FileNotFoundError(f"Binary not found: {path}")

    size_bytes = target.stat().st_size
    with target.open("rb") as fp:
        sha256 = hashlib.file_digest(fp, "sha256").hexdigest()
        base: dict[str, Any] = {
            "path": str(target.resolve()),
            "name": target.name,
            "size_bytes": size_bytes,
            "sha256": sha256,
        }
        if size_bytes == 0:
            return _inspect_buffer(b"", base, entropy_threshold)
        try:
            with mmap.mmap(fp.fileno(), 0, access=mmap.ACCESS_READ) as mm:
                return _inspect_buffer(mm, base, entropy_threshold)
        except (OSError, ValueError):
            fp.seek(0)
            return _inspect_buffer(fp.read(), base, entropy_threshold)
