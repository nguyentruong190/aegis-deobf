use std::fs::File;
use std::io::Read;

use flate2::read::GzDecoder;
use pushan_arm64::arm64::decode::decode_bytes;
use pushan_arm64::engine::cfg_recovery::{deobfuscate_function, DeobfConfig};
use pushan_arm64::engine::recon::recon_binary;
use pushan_arm64::ir::export::write_deobf_dump_gz;
use pushan_arm64::ir::mba::simplify_mba_str;
use pushan_arm64::ir::Reg;
use pushan_arm64::loader::{BinaryImage, Platform};

// Minimal AArch64 instruction encoders for deterministic machine-code test construction.
fn enc_movz_x(rd: u32, imm16: u32, hw: u32) -> u32 {
    0xD280_0000 | ((hw & 3) << 21) | ((imm16 & 0xFFFF) << 5) | (rd & 31)
}
fn enc_movz_w(rd: u32, imm16: u32) -> u32 {
    0x5280_0000 | ((imm16 & 0xFFFF) << 5) | (rd & 31)
}
fn enc_add_imm_x(rd: u32, rn: u32, imm12: u32) -> u32 {
    0x9100_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_sub_imm_x(rd: u32, rn: u32, imm12: u32) -> u32 {
    0xD100_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_add_x_lsl(rd: u32, rn: u32, rm: u32, shift: u32) -> u32 {
    0x8B00_0000 | ((rm & 31) << 16) | ((shift & 63) << 10) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_and_x(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8A00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_eor_x(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCA00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_cmp_imm_x(rn: u32, imm12: u32) -> u32 {
    0xF100_001F | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5)
}
fn enc_cmp_imm_w(rn: u32, imm12: u32) -> u32 {
    0x7100_001F | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5)
}
fn enc_csel_w(rd: u32, rn: u32, rm: u32, cond: u32) -> u32 {
    0x1A80_0000 | ((rm & 31) << 16) | ((cond & 15) << 12) | ((rn & 31) << 5) | (rd & 31)
}
fn enc_b(imm_bytes: i32) -> u32 {
    let imm26 = ((imm_bytes >> 2) as u32) & 0x03FF_FFFF;
    0x1400_0000 | imm26
}
fn enc_bcc(cond: u32, imm_bytes: i32) -> u32 {
    let imm19 = ((imm_bytes >> 2) as u32) & 0x7FFFF;
    0x5400_0000 | (imm19 << 5) | (cond & 15)
}
fn enc_br(rn: u32) -> u32 {
    0xD61F_0000 | ((rn & 31) << 5)
}
fn enc_ldrb_post(rt: u32, rn: u32, imm9: i32) -> u32 {
    let uimm9 = (imm9 as u32) & 0x1FF;
    0x3840_0400 | (uimm9 << 12) | ((rn & 31) << 5) | (rt & 31)
}
fn enc_ldr_x_reg_lsl3(rt: u32, rn: u32, rm: u32) -> u32 {
    0xF860_7800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}
fn enc_ret() -> u32 {
    0xD65F_03C0
}

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for w in words {
        assert!(decode_bytes(&w.to_le_bytes()).is_some(), "invalid test insn {w:#x}");
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn build_elf64_arm64(code: &[u8], rodata: &[u8], code_va: u64, ro_va: u64, func_name: &str) -> Vec<u8> {
    let shstrtab = b"\x00.shstrtab\x00.text\x00.rodata\x00.dynsym\x00.dynstr\x00";
    let mut dynstr = Vec::from(&b"\x00"[..]);
    let name_off = dynstr.len() as u32;
    dynstr.extend_from_slice(func_name.as_bytes());
    dynstr.push(0);

    let ehdr_size = 64usize;
    let phdr_size = 56usize;
    let n_phdrs = 2usize;
    let headers_end = ehdr_size + phdr_size * n_phdrs;

    let code_off = 0x1000usize;
    let ro_off = code_off + ((code.len() + 0xFFF) & !0xFFF).max(0x1000);
    let dynsym_off = ro_off + ((rodata.len() + 0xFF) & !0xFF).max(0x200);
    let dynstr_off = dynsym_off + 2 * 24;
    let shstr_off = dynstr_off + dynstr.len();
    let shoff = (shstr_off + shstrtab.len() + 7) & !7;
    let total = shoff + 6 * 64;

    let mut buf = vec![0u8; total.max(headers_end)];
    // ELF header
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // 64-bit
    buf[5] = 1; // LE
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&code_va.to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&(ehdr_size as u64).to_le_bytes()); // e_phoff
    buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes()); // e_shoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&(n_phdrs as u16).to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    buf[60..62].copy_from_slice(&6u16.to_le_bytes()); // e_shnum
    buf[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx

    // PT_LOAD 0: RX (.text)
    let p0 = ehdr_size;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p0 + 8..p0 + 16].copy_from_slice(&(code_off as u64).to_le_bytes());
    buf[p0 + 16..p0 + 24].copy_from_slice(&code_va.to_le_bytes());
    buf[p0 + 24..p0 + 32].copy_from_slice(&code_va.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(code.len() as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // PT_LOAD 1: R (.rodata)
    let p1 = ehdr_size + phdr_size;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&ro_va.to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&ro_va.to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&(rodata.len() as u64).to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&(rodata.len() as u64).to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    buf[code_off..code_off + code.len()].copy_from_slice(code);
    buf[ro_off..ro_off + rodata.len()].copy_from_slice(rodata);

    // Sym 1 in .dynsym (24 bytes): exported function
    let s1 = dynsym_off + 24;
    buf[s1..s1 + 4].copy_from_slice(&name_off.to_le_bytes());
    buf[s1 + 4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
    buf[s1 + 6..s1 + 8].copy_from_slice(&2u16.to_le_bytes()); // shndx = .text
    buf[s1 + 8..s1 + 16].copy_from_slice(&code_va.to_le_bytes());
    buf[s1 + 16..s1 + 24].copy_from_slice(&(code.len() as u64).to_le_bytes());

    buf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    buf[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(shstrtab);

    let write_sh = |buf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u64, addr: u64, off: u64, sz: u64, link: u32, entsz: u64| {
        let base = shoff + idx * 64;
        buf[base..base + 4].copy_from_slice(&name.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&ty.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&flags.to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&addr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&off.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&sz.to_le_bytes());
        buf[base + 40..base + 44].copy_from_slice(&link.to_le_bytes());
        buf[base + 56..base + 64].copy_from_slice(&entsz.to_le_bytes());
    };
    write_sh(&mut buf, 1, 1, 3, 0, 0, shstr_off as u64, shstrtab.len() as u64, 0, 0); // .shstrtab
    write_sh(&mut buf, 2, 11, 1, 6, code_va, code_off as u64, code.len() as u64, 0, 0); // .text
    write_sh(&mut buf, 3, 17, 1, 2, ro_va, ro_off as u64, rodata.len() as u64, 0, 0); // .rodata
    write_sh(&mut buf, 4, 25, 11, 2, 0, dynsym_off as u64, 48, 5, 24); // .dynsym
    write_sh(&mut buf, 5, 33, 3, 2, 0, dynstr_off as u64, dynstr.len() as u64, 0, 0); // .dynstr
    buf
}

#[test]
fn test_mba_egraph_simplification() {
    let r1 = simplify_mba_str("(x ^ y) + 2 * (x & y)").unwrap();
    assert_eq!(r1.simplified, "x + y");

    let r2 = simplify_mba_str("(x ^ y) + ((x & y) << 1)").unwrap();
    assert_eq!(r2.simplified, "x + y");

    let r3 = simplify_mba_str("(x | y) - (x ^ y)").unwrap();
    assert_eq!(r3.simplified, "x & y");

    let r4 = simplify_mba_str("~(~x + y)").unwrap();
    assert_eq!(r4.simplified, "x - y");
}

#[test]
fn test_mba_and_opaque_predicate_in_arm64_binary() {
    let code_va = 0x10000u64;
    let insns = [
        enc_eor_x(8, 0, 1),          // x8 = x0 ^ x1
        enc_and_x(9, 0, 1),          // x9 = x0 & x1
        enc_add_x_lsl(0, 8, 9, 1),   // x0 = x8 + (x9 << 1) == x0 + x1
        enc_eor_x(10, 0, 0),         // x10 = 0
        enc_cmp_imm_x(10, 0),        // cmp x10, #0
        enc_bcc(1, 8),               // b.ne +8 (opaque dead branch!)
        enc_ret(),                   // real return
        enc_movz_x(0, 0xDEAD, 0),    // dead trap
        enc_ret(),
    ];
    let code = words_to_bytes(&insns);
    let elf = build_elf64_arm64(&code, &[0u8; 32], code_va, 0x20000, "mba_add");
    let img = BinaryImage::from_bytes("mba_test.so".into(), elf, None).unwrap();
    assert_eq!(img.platform, Platform::AndroidElfArm64);

    let out = deobfuscate_function(
        &img,
        &DeobfConfig {
            start_addr: code_va,
            ..Default::default()
        },
        Some("mermaid"),
    )
    .unwrap();

    assert!(out.report.opaque_predicates_folded >= 1);
    assert_eq!(out.report.blocks_recovered, 1);
    assert!(out.report.pseudocode.contains("(x0 + x1)"));
    assert!(!out.report.pseudocode.contains("0xdead"));
    assert!(out.report.graph.unwrap().contains("flowchart TD"));
}

#[test]
fn test_cff_deflattening_arm64() {
    let code_va = 0x10000u64;
    // Layout (4 bytes/insn):
    // 0:  mov w8, #1
    // 1:  b dispatch (idx 2)
    // 2:  cmp w8, #1         (dispatch)
    // 3:  b.eq case1 (idx 9)
    // 4:  cmp w8, #2
    // 5:  b.eq case2 (idx 15)
    // 6:  cmp w8, #3
    // 7:  b.eq case_exit (idx 18)
    // 8:  b case_exit (idx 18)
    // 9:  add x0, x0, #10    (case1)
    // 10: cmp x1, #0
    // 11: mov w9, #2
    // 12: mov w10, #3
    // 13: csel w8, w9, w10, ne
    // 14: b dispatch (idx 2)
    // 15: add x0, x0, #20    (case2)
    // 16: mov w8, #3
    // 17: b dispatch (idx 2)
    // 18: ret                (case_exit)
    let insns = [
        enc_movz_w(8, 1),          // 0
        enc_b(4),                  // 1 -> 2
        enc_cmp_imm_w(8, 1),       // 2
        enc_bcc(0, (9 - 3) * 4),   // 3 -> 9
        enc_cmp_imm_w(8, 2),       // 4
        enc_bcc(0, (15 - 5) * 4),  // 5 -> 15
        enc_cmp_imm_w(8, 3),       // 6
        enc_bcc(0, (18 - 7) * 4),  // 7 -> 18
        enc_b((18 - 8) * 4),       // 8 -> 18
        enc_add_imm_x(0, 0, 10),   // 9
        enc_cmp_imm_x(1, 0),       // 10
        enc_movz_w(9, 2),          // 11
        enc_movz_w(10, 3),         // 12
        enc_csel_w(8, 9, 10, 1),   // 13 (cond=ne=1)
        enc_b((2 - 14) * 4),       // 14 -> 2
        enc_add_imm_x(0, 0, 20),   // 15
        enc_movz_w(8, 3),          // 16
        enc_b((2 - 17) * 4),       // 17 -> 2
        enc_ret(),                 // 18
    ];
    let code = words_to_bytes(&insns);
    let elf = build_elf64_arm64(&code, &[0u8; 32], code_va, 0x20000, "cff_fn");
    let img = BinaryImage::from_bytes("cff.so".into(), elf, None).unwrap();

    let out = deobfuscate_function(
        &img,
        &DeobfConfig {
            start_addr: code_va,
            ..Default::default()
        },
        None,
    )
    .unwrap();

    // Only entry conditional block + 2 return leaves remain; w8 dispatcher variable is eliminated!
    assert_eq!(out.report.blocks_recovered, 3);
    assert!(out.report.pseudocode.contains("(x0 + 0x1e)") || out.report.pseudocode.contains("(x0 + 30)"));
    assert!(out.report.pseudocode.contains("(x0 + 0xa)") || out.report.pseudocode.contains("(x0 + 10)"));
    assert!(!out.report.pseudocode.contains("0xd2"));
    assert!(!out.report.pseudocode.contains("x8 ="));
}

#[test]
fn test_custom_arm64_bytecode_vm_elf64_and_dump() {
    let code_va = 0x10000u64;
    let ro_va = 0x20000u64;
    // Code layout:
    // 0:  movz x20, #0x0000          (bytecode base = 0x20000)
    // 1:  movz x20, #0x0002, lsl #16 -> actually encode 0x20000 via movz x20, #2, lsl #16!
    // Let's use movz x20, #2, hw=1 (= 0x20000) and movz x21, #2, hw=1 + add x21, x21, #0x20 (= 0x20020)!
    // 0:  movz x20, #2, lsl #16      (0x20000)
    // 1:  add x21, x20, #0x20        (0x20020 handler table)
    // 2:  ldrb w9, [x20], #1         (dispatch)
    // 3:  ldr x10, [x21, x9, lsl #3]
    // 4:  br x10
    // 5:  eor x0, x0, x1             (handler 0 @ idx 5 = 0x10014)
    // 6:  b dispatch (idx 2)
    // 7:  cmp x0, #42                (handler 1 @ idx 7 = 0x1001c: symbolic branch)
    // 8:  b.eq dispatch (idx 2)
    // 9:  add x20, x20, #2
    // 10: b dispatch (idx 2)
    // 11: add x0, x0, #5             (handler 2 @ idx 11 = 0x1002c)
    // 12: b dispatch (idx 2)
    // 13: ret                        (handler 3 @ idx 13 = 0x10034)
    // 14: sub x0, x0, #3             (handler 4 @ idx 14 = 0x10038)
    // 15: b dispatch (idx 2)
    let insns = [
        enc_movz_x(20, 2, 1),          // 0 -> x20 = 0x20000
        enc_add_imm_x(21, 20, 0x20),   // 1 -> x21 = 0x20020
        enc_ldrb_post(9, 20, 1),       // 2 -> dispatch
        enc_ldr_x_reg_lsl3(10, 21, 9), // 3
        enc_br(10),                    // 4
        enc_eor_x(0, 0, 1),            // 5 -> handler 0
        enc_b((2 - 6) * 4),            // 6
        enc_cmp_imm_x(0, 42),          // 7 -> handler 1
        enc_bcc(0, (2 - 8) * 4),       // 8
        enc_add_imm_x(20, 20, 2),      // 9
        enc_b((2 - 10) * 4),           // 10
        enc_add_imm_x(0, 0, 5),        // 11 -> handler 2
        enc_b((2 - 12) * 4),           // 12
        enc_ret(),                     // 13 -> handler 3
        enc_sub_imm_x(0, 0, 3),        // 14 -> handler 4
        enc_b((2 - 15) * 4),           // 15
    ];
    let code = words_to_bytes(&insns);

    let mut rodata = vec![0u8; 64];
    // Bytecode program at 0x20000: OP_XOR(0), OP_BR_SYM(1), OP_ADD1(2), OP_RET(3), OP_SUB1(4), OP_RET(3)
    rodata[0..6].copy_from_slice(&[0, 1, 2, 3, 4, 3]);
    // High-entropy padding for recon bytecode region test (after offset 0x40? wait keep table at 0x20..0x48!)
    rodata.resize(0x200, 0);
    let handlers = [
        code_va + 5 * 4,
        code_va + 7 * 4,
        code_va + 11 * 4,
        code_va + 13 * 4,
        code_va + 14 * 4,
    ];
    for (idx, h) in handlers.iter().enumerate() {
        let off = 0x20 + idx * 8;
        rodata[off..off + 8].copy_from_slice(&h.to_le_bytes());
    }
    for (i, b) in rodata[0x80..0x200].iter_mut().enumerate() {
        *b = ((i * 137 + 29) & 0xFF) as u8;
    }

    let elf = build_elf64_arm64(&code, &rodata, code_va, ro_va, "vm_handler_fn");
    let img = BinaryImage::from_bytes("libmetasec_mock.so".into(), elf, None).unwrap();

    // Verify parallel recon detects the VM dispatcher and high-entropy bytecode section.
    let recon = recon_binary(&img, 4.0, 10);
    assert_eq!(recon.candidates.len(), 1);
    assert_eq!(recon.candidates[0].br_count, 1);
    assert!(!recon.high_entropy_regions.is_empty());

    // Verify trace-free VM deobfuscation recovers BOTH branches and removes VM loop boilerplate!
    let out = deobfuscate_function(
        &img,
        &DeobfConfig {
            start_addr: code_va,
            vpc_reg: Some(Reg::X(20)),
            ..Default::default()
        },
        None,
    )
    .unwrap();

    assert!(out.report.indirect_branches_resolved >= 6);
    assert_eq!(out.report.indirect_branches_unresolved, 0);
    assert!(out.report.pseudocode.contains("(x0 ^ x1)"));
    assert!(!out.report.pseudocode.contains("x20 ="));
    assert!(!out.report.pseudocode.contains("x21 ="));

    // Verify deobf_schema-compatible .json.gz output.
    let tmp_gz = std::env::temp_dir().join("pushan_arm64_test_dump.json.gz");
    write_deobf_dump_gz(&out.cfg, &out.arena, &img, "vm_handler_fn", &tmp_gz).unwrap();
    let mut dec = GzDecoder::new(File::open(&tmp_gz).unwrap());
    let mut txt = String::new();
    dec.read_to_string(&mut txt).unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&txt).unwrap();
    assert_eq!(parsed["format_version"], 1);
    assert_eq!(parsed["producer"]["arch"], "AArch64");
    let _ = std::fs::remove_file(&tmp_gz);
}

#[test]
fn test_ios_macho_arm64_loader_and_deobf() {
    // Build minimal valid 64-bit Mach-O ARM64 binary (header 32 + LC_SEGMENT_64 72 + section_64 80 = 184 bytes)
    let code = words_to_bytes(&[
        enc_eor_x(8, 0, 1),
        enc_and_x(9, 0, 1),
        enc_add_x_lsl(0, 8, 9, 1),
        enc_ret(),
    ]);
    let code_off = 0x1000usize;
    let code_va = 0x1_0000_1000u64;
    let mut buf = vec![0u8; code_off + code.len()];

    // mach_header_64
    buf[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes()); // MH_MAGIC_64
    buf[4..8].copy_from_slice(&0x0100_000Cu32.to_le_bytes()); // CPU_TYPE_ARM64
    buf[8..12].copy_from_slice(&0u32.to_le_bytes()); // CPU_SUBTYPE_ARM64_ALL
    buf[12..16].copy_from_slice(&2u32.to_le_bytes()); // MH_EXECUTE
    buf[16..20].copy_from_slice(&1u32.to_le_bytes()); // ncmds = 1
    buf[20..24].copy_from_slice(&(72u32 + 80).to_le_bytes()); // sizeofcmds
    buf[24..28].copy_from_slice(&0x200000u32.to_le_bytes());

    // LC_SEGMENT_64 (cmd = 0x19, cmdsize = 152)
    let lc = 32usize;
    buf[lc..lc + 4].copy_from_slice(&0x19u32.to_le_bytes());
    buf[lc + 4..lc + 8].copy_from_slice(&152u32.to_le_bytes());
    buf[lc + 8..lc + 14].copy_from_slice(b"__TEXT");
    buf[lc + 24..lc + 32].copy_from_slice(&0x1_0000_0000u64.to_le_bytes()); // vmaddr
    buf[lc + 32..lc + 40].copy_from_slice(&((code_off + code.len()) as u64).to_le_bytes()); // vmsize
    buf[lc + 40..lc + 48].copy_from_slice(&0u64.to_le_bytes()); // fileoff
    buf[lc + 48..lc + 56].copy_from_slice(&((code_off + code.len()) as u64).to_le_bytes()); // filesize
    buf[lc + 56..lc + 60].copy_from_slice(&5u32.to_le_bytes()); // maxprot RX
    buf[lc + 60..lc + 64].copy_from_slice(&5u32.to_le_bytes()); // initprot RX
    buf[lc + 64..lc + 68].copy_from_slice(&1u32.to_le_bytes()); // nsects

    // section_64 (__text)
    let sec = lc + 72;
    buf[sec..sec + 6].copy_from_slice(b"__text");
    buf[sec + 16..sec + 22].copy_from_slice(b"__TEXT");
    buf[sec + 32..sec + 40].copy_from_slice(&code_va.to_le_bytes());
    buf[sec + 40..sec + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
    buf[sec + 48..sec + 52].copy_from_slice(&(code_off as u32).to_le_bytes());
    buf[sec + 64..sec + 68].copy_from_slice(&0x8000_0400u32.to_le_bytes()); // PURE_INSTRUCTIONS

    buf[code_off..code_off + code.len()].copy_from_slice(&code);

    let img = BinaryImage::from_bytes("ios_target".into(), buf, None).unwrap();
    assert_eq!(img.platform, Platform::IosMachOArm64);

    let out = deobfuscate_function(
        &img,
        &DeobfConfig {
            start_addr: code_va,
            ..Default::default()
        },
        None,
    )
    .unwrap();
    assert!(out.report.pseudocode.contains("(x0 + x1)"));
}
