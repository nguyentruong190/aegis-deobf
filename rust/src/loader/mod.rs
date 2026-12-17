use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde::{Deserialize, Serialize};
use thiserror::Error;

pub mod elf;
pub mod macho;

#[derive(Debug, Error)]
pub enum LoaderError {
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("binary parse error: {0}")]
    Parse(String),
    #[error("unsupported binary format or architecture: {0}")]
    Unsupported(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Platform {
    AndroidElfArm64,
    IosMachOArm64,
    RawArm64,
}

impl Platform {
    pub fn as_str(&self) -> &'static str {
        match self {
            Platform::AndroidElfArm64 => "android_elf_arm64",
            Platform::IosMachOArm64 => "ios_macho_arm64",
            Platform::RawArm64 => "raw_arm64",
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Segment {
    pub name: String,
    pub vaddr: u64,
    pub mem_size: u64,
    pub file_offset: usize,
    pub file_size: usize,
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Section {
    pub name: String,
    pub vaddr: u64,
    pub size: u64,
    pub file_offset: usize,
    pub file_size: usize,
    pub executable: bool,
    pub writable: bool,
    pub entropy: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct Symbol {
    pub name: String,
    pub vaddr: u64,
    pub size: u64,
    pub is_export: bool,
    pub is_import: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct InspectReport {
    pub path: String,
    pub platform: Platform,
    pub arch: String,
    pub bits: u8,
    pub base_addr: String,
    pub entry_point: Option<String>,
    pub segment_count: usize,
    pub section_count: usize,
    pub symbol_count: usize,
    pub sections: Vec<SectionView>,
    pub high_entropy_regions: Vec<[String; 2]>,
    pub top_exports: Vec<SymbolView>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SectionView {
    pub name: String,
    pub va_start: String,
    pub va_end: String,
    pub size: u64,
    pub executable: bool,
    pub writable: bool,
    pub entropy: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct SymbolView {
    pub name: String,
    pub vaddr: String,
    pub size: u64,
}

#[derive(Debug, Clone)]
pub struct MemOverlay {
    pub vaddr: u64,
    pub bytes: Vec<u8>,
    pub readonly: bool,
    pub executable: bool,
}

#[derive(Debug, Clone, Deserialize)]
pub struct SnapshotRegionSpec {
    pub va: String,
    pub file: String,
    #[serde(default)]
    pub readonly: Option<bool>,
    #[serde(default)]
    pub executable: Option<bool>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct SnapshotManifest {
    #[serde(default)]
    pub base_addr: Option<String>,
    #[serde(default)]
    pub init_regs: BTreeMap<String, String>,
    #[serde(default)]
    pub regions: Vec<SnapshotRegionSpec>,
    #[serde(default)]
    pub ro_ranges: Vec<[String; 2]>,
}

#[derive(Debug, Clone)]
pub struct LoadedSnapshot {
    pub overlays_loaded: usize,
    pub init_regs: Vec<(String, u64)>,
    pub base_addr: Option<u64>,
}

#[derive(Debug, Clone)]
pub struct BinaryImage {
    pub path: String,
    pub platform: Platform,
    pub arch: String,
    pub bits: u8,
    pub base_addr: u64,
    pub orig_base: u64,
    pub entry_point: Option<u64>,
    pub data: Vec<u8>,
    pub segments: Vec<Segment>,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub addr_to_sym: BTreeMap<u64, String>,
    pub extra_ro_ranges: Vec<(u64, u64)>,
    pub overlays: Vec<MemOverlay>,
    pub reloc_relative: Vec<(u64, i64)>,
}

impl BinaryImage {
    pub fn from_file(path: impl AsRef<Path>, raw_base_addr: Option<u64>) -> Result<Self, LoaderError> {
        let p = path.as_ref();
        let data = fs::read(p)?;
        let path_str = p.to_string_lossy().into_owned();
        Self::from_bytes(path_str, data, raw_base_addr)
    }

    pub fn from_bytes(path: String, data: Vec<u8>, raw_base_addr: Option<u64>) -> Result<Self, LoaderError> {
        if data.len() >= 4 && &data[..4] == b"\x7fELF" {
            return elf::load_elf64_arm64(path, data);
        }
        if data.len() >= 4 {
            let magic_le = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
            let magic_be = u32::from_be_bytes([data[0], data[1], data[2], data[3]]);
            if matches!(
                magic_le,
                0xFEEDFACF | 0xCFFAEDFE | 0xFEEDFACE | 0xCEFAEDFE
            ) || matches!(magic_be, 0xCAFEBABE | 0xBEBAFECA | 0xCAFEBABF)
            {
                return macho::load_macho_arm64(path, data);
            }
        }
        if let Some(base) = raw_base_addr {
            let size = data.len() as u64;
            let entropy = shannon_entropy(&data);
            return Ok(Self {
                path,
                platform: Platform::RawArm64,
                arch: "aarch64".to_string(),
                bits: 64,
                base_addr: base,
                orig_base: base,
                entry_point: Some(base),
                segments: vec![Segment {
                    name: "RAW".to_string(),
                    vaddr: base,
                    mem_size: size,
                    file_offset: 0,
                    file_size: data.len(),
                    readable: true,
                    writable: false,
                    executable: true,
                }],
                sections: vec![Section {
                    name: ".text".to_string(),
                    vaddr: base,
                    size,
                    file_offset: 0,
                    file_size: data.len(),
                    executable: true,
                    writable: false,
                    entropy,
                }],
                symbols: Vec::new(),
                addr_to_sym: BTreeMap::new(),
                extra_ro_ranges: Vec::new(),
                overlays: Vec::new(),
                reloc_relative: Vec::new(),
                data,
            });
        }
        Err(LoaderError::Unsupported(
            "Expected ELF64 AArch64, Mach-O ARM64, or raw ARM64 binary with --base-addr".to_string(),
        ))
    }

    pub fn vaddr_to_file_offset(&self, vaddr: u64) -> Option<(usize, usize)> {
        for seg in &self.segments {
            if vaddr >= seg.vaddr && vaddr < seg.vaddr.saturating_add(seg.file_size as u64) {
                let delta = (vaddr - seg.vaddr) as usize;
                let off = seg.file_offset.checked_add(delta)?;
                if off < self.data.len() {
                    let avail = (seg.file_size - delta).min(self.data.len() - off);
                    return Some((off, avail));
                }
            }
        }
        for sec in &self.sections {
            if sec.file_size > 0 && vaddr >= sec.vaddr && vaddr < sec.vaddr.saturating_add(sec.file_size as u64) {
                let delta = (vaddr - sec.vaddr) as usize;
                let off = sec.file_offset.checked_add(delta)?;
                if off < self.data.len() {
                    let avail = (sec.file_size - delta).min(self.data.len() - off);
                    return Some((off, avail));
                }
            }
        }
        None
    }

    pub fn parse_addr_u64(s: &str) -> Result<u64, LoaderError> {
        let trimmed = s.trim();
        let val = if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
            let clean = hex.replace('_', "");
            u64::from_str_radix(&clean, 16)
        } else {
            let clean = trimmed.replace('_', "");
            clean.parse::<u64>()
        };
        val.map_err(|e| LoaderError::Parse(format!("invalid address '{s}': {e}")))
    }

    pub fn rebase(&mut self, new_base: u64) {
        if new_base == self.base_addr {
            return;
        }
        let delta = new_base.wrapping_sub(self.base_addr);
        self.base_addr = new_base;
        if let Some(ref mut ep) = self.entry_point {
            *ep = ep.wrapping_add(delta);
        }
        for seg in &mut self.segments {
            seg.vaddr = seg.vaddr.wrapping_add(delta);
        }
        for sec in &mut self.sections {
            sec.vaddr = sec.vaddr.wrapping_add(delta);
        }
        for sym in &mut self.symbols {
            if sym.vaddr != 0 {
                sym.vaddr = sym.vaddr.wrapping_add(delta);
            }
        }
        for (lo, hi) in &mut self.extra_ro_ranges {
            *lo = lo.wrapping_add(delta);
            *hi = hi.wrapping_add(delta);
        }
        let shifted: BTreeMap<u64, String> = self
            .addr_to_sym
            .iter()
            .map(|(&k, v)| (k.wrapping_add(delta), v.clone()))
            .collect();
        self.addr_to_sym = shifted;
        self.apply_relative_relocations();
    }

    pub fn apply_relative_relocations(&mut self) {
        if self.reloc_relative.is_empty() {
            return;
        }
        let load_bias = self.base_addr.wrapping_sub(self.orig_base);
        let relocs = self.reloc_relative.clone();
        for (orig_off, addend) in relocs {
            let target_va = orig_off.wrapping_add(load_bias);
            let resolved = load_bias.wrapping_add_signed(addend);
            if let Some((file_off, avail)) = self.vaddr_to_file_offset(target_va) {
                if avail >= 8 && file_off + 8 <= self.data.len() {
                    self.data[file_off..file_off + 8].copy_from_slice(&resolved.to_le_bytes());
                }
            }
        }
    }

    pub fn mark_bytecode_regions(&mut self, min_entropy: f64, explicit_ranges: &[(u64, u64)]) {
        for &(lo, hi) in explicit_ranges {
            if hi > lo && !self.extra_ro_ranges.contains(&(lo, hi)) {
                self.extra_ro_ranges.push((lo, hi));
            }
        }
        for sec in &self.sections {
            if sec.size == 0 || sec.executable {
                continue;
            }
            if sec.entropy >= min_entropy {
                let lo = sec.vaddr;
                let hi = sec.vaddr.saturating_add(sec.size);
                if !self.extra_ro_ranges.contains(&(lo, hi)) {
                    self.extra_ro_ranges.push((lo, hi));
                }
            }
        }
    }

    pub fn add_overlay(&mut self, vaddr: u64, bytes: Vec<u8>, readonly: bool, executable: bool) {
        self.overlays.push(MemOverlay {
            vaddr,
            bytes,
            readonly,
            executable,
        });
    }

    pub fn load_overlay_file(
        &mut self,
        vaddr: u64,
        file_path: impl AsRef<Path>,
        readonly: bool,
        executable: bool,
    ) -> Result<(), LoaderError> {
        let bytes = fs::read(file_path)?;
        self.add_overlay(vaddr, bytes, readonly, executable);
        Ok(())
    }

    pub fn load_snapshot_manifest(
        &mut self,
        manifest_path: impl AsRef<Path>,
    ) -> Result<LoadedSnapshot, LoaderError> {
        let path = manifest_path.as_ref();
        let text = fs::read_to_string(path)?;
        let manifest: SnapshotManifest =
            serde_json::from_str(&text).map_err(|e| LoaderError::Parse(format!("invalid snapshot JSON: {e}")))?;

        let base_addr = match &manifest.base_addr {
            Some(s) if !s.trim().is_empty() => {
                let va = Self::parse_addr_u64(s)?;
                if self.platform != Platform::RawArm64 {
                    self.rebase(va);
                }
                Some(va)
            }
            _ => None,
        };

        for [lo_s, hi_s] in &manifest.ro_ranges {
            let lo = Self::parse_addr_u64(lo_s)?;
            let hi = Self::parse_addr_u64(hi_s)?;
            self.extra_ro_ranges.push((lo, hi));
        }

        let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
        let mut loaded = 0usize;
        for reg in &manifest.regions {
            let va = Self::parse_addr_u64(&reg.va)?;
            let p = Path::new(&reg.file);
            let full_path = if p.is_absolute() {
                p.to_path_buf()
            } else {
                base_dir.join(p)
            };
            let readonly = reg.readonly.unwrap_or(true);
            let executable = reg.executable.unwrap_or(true);
            self.load_overlay_file(va, &full_path, readonly, executable)?;
            loaded += 1;
        }

        let mut init_regs = Vec::with_capacity(manifest.init_regs.len());
        for (k, v) in &manifest.init_regs {
            init_regs.push((k.clone(), Self::parse_addr_u64(v)?));
        }

        Ok(LoadedSnapshot {
            overlays_loaded: loaded,
            init_regs,
            base_addr,
        })
    }

    pub fn read_bytes(&self, vaddr: u64, len: usize) -> Option<&[u8]> {
        for ov in self.overlays.iter().rev() {
            let end = ov.vaddr.saturating_add(ov.bytes.len() as u64);
            if vaddr >= ov.vaddr && vaddr.checked_add(len as u64).is_some_and(|e| e <= end) {
                let off = (vaddr - ov.vaddr) as usize;
                return Some(&ov.bytes[off..off + len]);
            }
        }
        let (off, avail) = self.vaddr_to_file_offset(vaddr)?;
        if avail < len {
            return None;
        }
        Some(&self.data[off..off + len])
    }

    pub fn read_u8(&self, vaddr: u64) -> Option<u8> {
        self.read_bytes(vaddr, 1).map(|b| b[0])
    }

    pub fn read_u16(&self, vaddr: u64) -> Option<u16> {
        self.read_bytes(vaddr, 2)
            .map(|b| u16::from_le_bytes([b[0], b[1]]))
    }

    pub fn read_u32(&self, vaddr: u64) -> Option<u32> {
        self.read_bytes(vaddr, 4)
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub fn read_u64(&self, vaddr: u64) -> Option<u64> {
        self.read_bytes(vaddr, 8)
            .map(|b| u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    pub fn is_readonly(&self, vaddr: u64) -> bool {
        for &(lo, hi) in &self.extra_ro_ranges {
            if vaddr >= lo && vaddr < hi {
                return true;
            }
        }
        for ov in self.overlays.iter().rev() {
            let end = ov.vaddr.saturating_add(ov.bytes.len() as u64);
            if vaddr >= ov.vaddr && vaddr < end {
                return ov.readonly;
            }
        }
        for seg in &self.segments {
            if vaddr >= seg.vaddr && vaddr < seg.vaddr.saturating_add(seg.mem_size) {
                return seg.readable && !seg.writable;
            }
        }
        false
    }

    pub fn is_executable(&self, vaddr: u64) -> bool {
        for ov in self.overlays.iter().rev() {
            let end = ov.vaddr.saturating_add(ov.bytes.len() as u64);
            if vaddr >= ov.vaddr && vaddr < end {
                return ov.executable;
            }
        }
        for seg in &self.segments {
            if vaddr >= seg.vaddr && vaddr < seg.vaddr.saturating_add(seg.mem_size) {
                return seg.executable;
            }
        }
        for sec in &self.sections {
            if sec.executable && vaddr >= sec.vaddr && vaddr < sec.vaddr.saturating_add(sec.size) {
                return true;
            }
        }
        false
    }

    pub fn symbol_at(&self, vaddr: u64) -> Option<&str> {
        self.addr_to_sym.get(&vaddr).map(String::as_str)
    }

    pub fn find_symbol(&self, name: &str) -> Option<u64> {
        self.symbols
            .iter()
            .find(|s| s.name == name && s.vaddr != 0)
            .map(|s| s.vaddr)
    }

    pub fn build_symbol_index(&mut self) {
        self.addr_to_sym.clear();
        for sym in &self.symbols {
            if sym.vaddr != 0 && !sym.name.is_empty() {
                self.addr_to_sym
                    .entry(sym.vaddr)
                    .or_insert_with(|| sym.name.clone());
            }
        }
    }

    pub fn inspect_report(&self, entropy_threshold: f64) -> InspectReport {
        let sections: Vec<SectionView> = self
            .sections
            .iter()
            .map(|s| SectionView {
                name: s.name.clone(),
                va_start: format!("{:#x}", s.vaddr),
                va_end: format!("{:#x}", s.vaddr.saturating_add(s.size)),
                size: s.size,
                executable: s.executable,
                writable: s.writable,
                entropy: s.entropy,
            })
            .collect();

        let high_entropy_regions: Vec<[String; 2]> = self
            .sections
            .iter()
            .filter(|s| s.size > 0 && s.entropy >= entropy_threshold)
            .map(|s| [format!("{:#x}", s.vaddr), format!("{:#x}", s.vaddr.saturating_add(s.size))])
            .collect();

        let top_exports: Vec<SymbolView> = self
            .symbols
            .iter()
            .filter(|s| s.is_export && s.vaddr != 0)
            .take(64)
            .map(|s| SymbolView {
                name: s.name.clone(),
                vaddr: format!("{:#x}", s.vaddr),
                size: s.size,
            })
            .collect();

        InspectReport {
            path: self.path.clone(),
            platform: self.platform,
            arch: self.arch.clone(),
            bits: self.bits,
            base_addr: format!("{:#x}", self.base_addr),
            entry_point: self.entry_point.map(|a| format!("{:#x}", a)),
            segment_count: self.segments.len(),
            section_count: self.sections.len(),
            symbol_count: self.symbols.len(),
            sections,
            high_entropy_regions,
            top_exports,
        }
    }
}

pub fn shannon_entropy(bytes: &[u8]) -> f64 {
    if bytes.is_empty() {
        return 0.0;
    }
    let mut counts = [0u64; 256];
    for &b in bytes {
        counts[b as usize] += 1;
    }
    let total = bytes.len() as f64;
    let mut entropy = 0.0_f64;
    for &c in &counts {
        if c > 0 {
            let p = (c as f64) / total;
            entropy -= p * p.log2();
        }
    }
    (entropy * 10_000.0).round() / 10_000.0
}
