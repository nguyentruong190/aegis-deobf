use std::collections::BTreeMap;

use goblin::elf::header::EM_AARCH64;
use goblin::elf::program_header::{PF_R, PF_W, PF_X, PT_LOAD};
use goblin::elf::reloc::R_AARCH64_RELATIVE;
use goblin::elf::section_header::{SHF_EXECINSTR, SHF_WRITE, SHT_NOBITS};
use goblin::elf::Elf;

use super::{shannon_entropy, BinaryImage, LoaderError, Platform, Section, Segment, Symbol};

pub fn load_elf64_arm64(path: String, data: Vec<u8>) -> Result<BinaryImage, LoaderError> {
    let elf = Elf::parse(&data).map_err(|e| LoaderError::Parse(e.to_string()))?;
    if !elf.is_64 || elf.header.e_machine != EM_AARCH64 {
        return Err(LoaderError::Unsupported(format!(
            "ELF is not 64-bit AArch64 (is_64={}, e_machine={})",
            elf.is_64, elf.header.e_machine
        )));
    }

    let mut segments = Vec::new();
    let mut min_vaddr = u64::MAX;
    for (idx, ph) in elf.program_headers.iter().enumerate() {
        if ph.p_type != PT_LOAD {
            continue;
        }
        min_vaddr = min_vaddr.min(ph.p_vaddr);
        segments.push(Segment {
            name: format!("PT_LOAD_{idx}"),
            vaddr: ph.p_vaddr,
            mem_size: ph.p_memsz,
            file_offset: ph.p_offset as usize,
            file_size: ph.p_filesz as usize,
            readable: (ph.p_flags & PF_R) != 0,
            writable: (ph.p_flags & PF_W) != 0,
            executable: (ph.p_flags & PF_X) != 0,
        });
    }

    let mut sections = Vec::new();
    for sh in &elf.section_headers {
        let name = elf.shdr_strtab.get_at(sh.sh_name).unwrap_or("").to_string();
        let file_off = sh.sh_offset as usize;
        let file_size = if sh.sh_type == SHT_NOBITS {
            0
        } else {
            sh.sh_size as usize
        };
        let slice = if file_size > 0 && file_off < data.len() {
            let end = file_off.saturating_add(file_size).min(data.len());
            &data[file_off..end]
        } else {
            &[]
        };
        sections.push(Section {
            name,
            vaddr: sh.sh_addr,
            size: sh.sh_size,
            file_offset: file_off,
            file_size,
            executable: (sh.sh_flags & SHF_EXECINSTR as u64) != 0,
            writable: (sh.sh_flags & SHF_WRITE as u64) != 0,
            entropy: shannon_entropy(slice),
        });
    }

    let mut symbols = Vec::new();
    for sym in elf.dynsyms.iter() {
        let name = elf.dynstrtab.get_at(sym.st_name).unwrap_or("").to_string();
        if name.is_empty() {
            continue;
        }
        let is_import = sym.is_import();
        symbols.push(Symbol {
            name,
            vaddr: sym.st_value,
            size: sym.st_size,
            is_export: !is_import && sym.st_value != 0,
            is_import,
        });
    }
    for sym in elf.syms.iter() {
        let name = elf.strtab.get_at(sym.st_name).unwrap_or("").to_string();
        if name.is_empty() || sym.st_value == 0 {
            continue;
        }
        symbols.push(Symbol {
            name,
            vaddr: sym.st_value,
            size: sym.st_size,
            is_export: sym.st_shndx != 0 && !sym.is_import(),
            is_import: sym.is_import(),
        });
    }

    // Map GOT/PLT relocations back to imported symbol names so BL/BR indirect GOT calls resolve symbolically,
    // and collect R_AARCH64_RELATIVE entries so static vtables/.data.rel.ro pointer tables resolve cleanly.
    let mut got_names = BTreeMap::new();
    let mut reloc_relative = Vec::new();
    for reloc in elf.pltrelocs.iter().chain(elf.dynrelas.iter()) {
        if reloc.r_type == R_AARCH64_RELATIVE {
            reloc_relative.push((reloc.r_offset, reloc.r_addend.unwrap_or(0)));
        }
        if let Some(sym) = elf.dynsyms.get(reloc.r_sym) {
            if let Some(name) = elf.dynstrtab.get_at(sym.st_name) {
                if !name.is_empty() {
                    got_names.insert(reloc.r_offset, name.to_string());
                }
            }
        }
    }

    let mut extra_ro_ranges = Vec::new();
    for sec in &sections {
        if sec.size > 0
            && (sec.name == ".data.rel.ro"
                || sec.name == ".data.rel.ro.local"
                || (sec.name == ".got" && !sec.writable))
        {
            extra_ro_ranges.push((sec.vaddr, sec.vaddr.saturating_add(sec.size)));
        }
    }

    let base_addr = if min_vaddr == u64::MAX { 0 } else { min_vaddr };
    let entry_point = if elf.entry != 0 { Some(elf.entry) } else { None };

    let mut image = BinaryImage {
        path,
        platform: Platform::AndroidElfArm64,
        arch: "aarch64".to_string(),
        bits: 64,
        base_addr,
        orig_base: base_addr,
        entry_point,
        data,
        segments,
        sections,
        symbols,
        addr_to_sym: got_names,
        extra_ro_ranges,
        overlays: Vec::new(),
        reloc_relative,
    };
    image.apply_relative_relocations();
    for sym in &image.symbols {
        if sym.vaddr != 0 && !sym.name.is_empty() {
            image
                .addr_to_sym
                .entry(sym.vaddr)
                .or_insert_with(|| sym.name.clone());
        }
    }
    Ok(image)
}
