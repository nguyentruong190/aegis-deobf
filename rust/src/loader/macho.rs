use std::collections::BTreeMap;

use goblin::mach::constants::cputype::CPU_TYPE_ARM64;
use goblin::mach::{Mach, MachO};

use super::{shannon_entropy, BinaryImage, LoaderError, Platform, Section, Segment, Symbol};

const VM_PROT_READ: u32 = 0x1;
const VM_PROT_WRITE: u32 = 0x2;
const VM_PROT_EXECUTE: u32 = 0x4;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

struct MachoMeta {
    base_addr: u64,
    entry_point: Option<u64>,
    segments: Vec<Segment>,
    sections: Vec<Section>,
    symbols: Vec<Symbol>,
}

fn extract_macho_meta(slice_offset: usize, macho: &MachO<'_>) -> Result<MachoMeta, LoaderError> {
    if !macho.is_64 || macho.header.cputype() != CPU_TYPE_ARM64 {
        return Err(LoaderError::Unsupported(format!(
            "Mach-O is not 64-bit ARM64 (is_64={}, cputype={:#x})",
            macho.is_64,
            macho.header.cputype()
        )));
    }

    let mut segments = Vec::new();
    let mut sections = Vec::new();
    let mut base_addr = u64::MAX;

    for seg in &macho.segments {
        let seg_name = seg.name().unwrap_or("").to_string();
        if seg.vmsize > 0 && seg_name != "__PAGEZERO" {
            base_addr = base_addr.min(seg.vmaddr);
        }
        segments.push(Segment {
            name: seg_name.clone(),
            vaddr: seg.vmaddr,
            mem_size: seg.vmsize,
            file_offset: slice_offset.saturating_add(seg.fileoff as usize),
            file_size: seg.filesize as usize,
            readable: (seg.initprot & VM_PROT_READ) != 0,
            writable: (seg.initprot & VM_PROT_WRITE) != 0,
            executable: (seg.initprot & VM_PROT_EXECUTE) != 0,
        });

        for sec_res in seg {
            if let Ok((sec, sec_data)) = sec_res {
                let sec_name = sec.name().unwrap_or("").to_string();
                let is_exec = (sec.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0
                    || (seg.initprot & VM_PROT_EXECUTE) != 0;
                let is_write = (seg.initprot & VM_PROT_WRITE) != 0;
                sections.push(Section {
                    name: format!("{seg_name}.{sec_name}"),
                    vaddr: sec.addr,
                    size: sec.size,
                    file_offset: slice_offset.saturating_add(sec.offset as usize),
                    file_size: sec_data.len(),
                    executable: is_exec,
                    writable: is_write,
                    entropy: shannon_entropy(sec_data),
                });
            }
        }
    }

    let mut symbols = Vec::new();
    for sym_res in macho.symbols() {
        if let Ok((name, nlist)) = sym_res {
            if name.is_empty() {
                continue;
            }
            let is_import = nlist.is_undefined();
            symbols.push(Symbol {
                name: name.to_string(),
                vaddr: nlist.n_value,
                size: 0,
                is_export: !is_import && nlist.n_value != 0,
                is_import,
            });
        }
    }

    let resolved_base = if base_addr == u64::MAX { 0 } else { base_addr };
    if let Ok(exports) = macho.exports() {
        for exp in exports {
            if !exp.name.is_empty() {
                symbols.push(Symbol {
                    name: exp.name,
                    vaddr: resolved_base.saturating_add(exp.offset),
                    size: exp.size as u64,
                    is_export: true,
                    is_import: false,
                });
            }
        }
    }

    // goblin already resolves LC_MAIN entryoff to virtual address when __TEXT is present.
    let entry_point = if macho.entry == 0 {
        None
    } else {
        Some(macho.entry)
    };

    Ok(MachoMeta {
        base_addr: resolved_base,
        entry_point,
        segments,
        sections,
        symbols,
    })
}

pub fn load_macho_arm64(path: String, data: Vec<u8>) -> Result<BinaryImage, LoaderError> {
    let meta = {
        let parsed = Mach::parse(&data).map_err(|e| LoaderError::Parse(e.to_string()))?;
        match parsed {
            Mach::Binary(ref macho) => extract_macho_meta(0, macho)?,
            Mach::Fat(ref multi) => {
                let arch = multi
                    .find_cputype(CPU_TYPE_ARM64)
                    .map_err(|e| LoaderError::Parse(e.to_string()))?
                    .ok_or_else(|| {
                        LoaderError::Unsupported("FAT Mach-O does not contain an ARM64 slice".to_string())
                    })?;
                let slice_off = arch.offset as usize;
                let slice_bytes = arch.slice(&data);
                let macho = MachO::parse(slice_bytes, 0).map_err(|e| LoaderError::Parse(e.to_string()))?;
                extract_macho_meta(slice_off, &macho)?
            }
        }
    };

    let mut image = BinaryImage {
        path,
        platform: Platform::IosMachOArm64,
        arch: "aarch64".to_string(),
        bits: 64,
        base_addr: meta.base_addr,
        orig_base: meta.base_addr,
        entry_point: meta.entry_point,
        data,
        segments: meta.segments,
        sections: meta.sections,
        symbols: meta.symbols,
        addr_to_sym: BTreeMap::new(),
        extra_ro_ranges: Vec::new(),
        overlays: Vec::new(),
        reloc_relative: Vec::new(),
    };
    image.build_symbol_index();
    Ok(image)
}
