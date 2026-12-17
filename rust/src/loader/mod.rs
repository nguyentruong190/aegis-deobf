use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use serde::Serialize;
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
pub struct BinaryImage {
    pub path: String,
    pub platform: Platform,
    pub arch: String,
    pub bits: u8,
    pub base_addr: u64,
    pub entry_point: Option<u64>,
    pub data: Vec<u8>,
    pub segments: Vec<Segment>,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub addr_to_sym: BTreeMap<u64, String>,
    pub extra_ro_ranges: Vec<(u64, u64)>,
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

    pub fn read_bytes(&self, vaddr: u64, len: usize) -> Option<&[u8]> {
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
        for seg in &self.segments {
            if vaddr >= seg.vaddr && vaddr < seg.vaddr.saturating_add(seg.mem_size) {
                return seg.readable && !seg.writable;
            }
        }
        false
    }

    pub fn is_executable(&self, vaddr: u64) -> bool {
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
