"""Pure-Python PE/ELF binary inspection and VM obfuscator section triage."""

from __future__ import annotations

import hashlib
import math
import struct
from pathlib import Path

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


def shannon_entropy(data: bytes) -> float:
    """Return Shannon entropy in bits per byte (0.0 .. 8.0)."""
    if not data:
        return 0.0
    counts = [0] * 256
    for byte in data:
        counts[byte] += 1
    total = len(data)
    entropy = 0.0
    for count in counts:
        if count:
            p = count / total
            entropy -= p * math.log2(p)
    return round(entropy, 4)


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


def _parse_pe(data: bytes, entropy_threshold: float) -> dict | None:
    if len(data) < 0x40 or data[:2] != b"MZ":
        return None
    e_lfanew = struct.unpack_from("<I", data, 0x3C)[0]
    if e_lfanew + 24 > len(data) or data[e_lfanew : e_lfanew + 4] != b"PE\x00\x00":
        return None

    coff_off = e_lfanew + 4
    machine, num_sections, _, _, _, opt_size, characteristics = struct.unpack_from("<HHIIIHH", data, coff_off)
    opt_off = coff_off + 20
    if opt_off + 2 > len(data) or opt_off + opt_size > len(data):
        return None

    magic = struct.unpack_from("<H", data, opt_off)[0]
    if magic == 0x10B and opt_size >= 32:
        entry_rva = struct.unpack_from("<I", data, opt_off + 16)[0]
        image_base = struct.unpack_from("<I", data, opt_off + 28)[0]
        pe_type = "PE32"
    elif magic == 0x20B and opt_size >= 32:
        entry_rva = struct.unpack_from("<I", data, opt_off + 16)[0]
        image_base = struct.unpack_from("<Q", data, opt_off + 24)[0]
        pe_type = "PE32+"
    else:
        entry_rva = 0
        image_base = 0
        pe_type = f"PE(0x{magic:x})"

    arch_name, bits = _PE_MACHINES.get(machine, (f"unknown(0x{machine:x})", 64 if magic == 0x20B else 32))
    sec_table_off = opt_off + opt_size
    sections: list[dict] = []

    for idx in range(num_sections):
        off = sec_table_off + idx * 40
        if off + 40 > len(data):
            break
        raw_name, vsize, vaddr, raw_size, raw_ptr, _, _, _, sec_chars = struct.unpack_from("<8sIIIIIIHI", data, off)
        name = raw_name.split(b"\x00", 1)[0].decode("ascii", errors="replace")
        raw_slice = b""
        if raw_size > 0 and raw_ptr < len(data):
            raw_slice = data[raw_ptr : min(len(data), raw_ptr + raw_size)]
        va_start = image_base + vaddr
        va_size = max(vsize, raw_size)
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

    obf = _detect_obfuscator(sections, entropy_threshold)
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
        "default_cc": "ms_amd64" if bits == 64 else "cdecl",
        "sections": sections,
        **obf,
    }


def _parse_elf(data: bytes, entropy_threshold: float) -> dict | None:
    if len(data) < 52 or data[:4] != b"\x7fELF":
        return None
    ei_class = data[4]
    ei_data = data[5]
    endian = "<" if ei_data == 1 else ">" if ei_data == 2 else None
    if endian is None or ei_class not in (1, 2):
        return None

    if ei_class == 2:
        if len(data) < 64:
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
        if str_hdr_off + sh_min_size <= len(data):
            fields = struct.unpack_from(sh_fmt, data, str_hdr_off)
            str_off, str_size = fields[4], fields[5]
            if str_off + str_size <= len(data):
                shstrtab = data[str_off : str_off + str_size]

    sections: list[dict] = []
    if e_shoff > 0 and e_shentsize >= sh_min_size:
        for idx in range(e_shnum):
            hdr_off = e_shoff + idx * e_shentsize
            if hdr_off + sh_min_size > len(data):
                break
            sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, *_ = struct.unpack_from(sh_fmt, data, hdr_off)
            name = ""
            if sh_name < len(shstrtab):
                end = shstrtab.find(b"\x00", sh_name)
                raw_name = shstrtab[sh_name:] if end == -1 else shstrtab[sh_name:end]
                name = raw_name.decode("ascii", errors="replace")
            raw_slice = b""
            if sh_type != 8 and sh_size > 0 and sh_offset < len(data):
                raw_slice = data[sh_offset : min(len(data), sh_offset + sh_size)]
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

    return {
        "format": f"ELF{bits}",
        "arch": arch_name,
        "bits": inferred_bits,
        "endian": "little" if endian == "<" else "big",
        "entry_point": hex(e_entry) if e_entry else None,
        "default_vsp_reg": "rbp" if inferred_bits == 64 else "ebp",
        "default_cc": "sysv_amd64" if inferred_bits == 64 else "cdecl",
        "sections": sections,
        **obf,
    }


def inspect_binary(path: str, entropy_threshold: float = 5.0) -> dict:
    """Inspect a PE, ELF, or raw memory dump binary without external dependencies."""
    target = Path(path)
    if not target.is_file():
        raise FileNotFoundError(f"Binary not found: {path}")

    data = target.read_bytes()
    base = {
        "path": str(target.resolve()),
        "name": target.name,
        "size_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "file_entropy": shannon_entropy(data),
    }

    parsed = _parse_pe(data, entropy_threshold) or _parse_elf(data, entropy_threshold)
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
