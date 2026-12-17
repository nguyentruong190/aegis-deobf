use yaxpeax_arch::{Decoder, U8Reader};
use yaxpeax_arm::armv8::a64::{InstDecoder, Instruction};

use crate::loader::BinaryImage;

pub fn decode_bytes(bytes: &[u8]) -> Option<Instruction> {
    if bytes.len() < 4 {
        return None;
    }
    let decoder = InstDecoder::default();
    let mut reader = U8Reader::new(&bytes[..4]);
    decoder.decode(&mut reader).ok()
}

pub fn decode_at(image: &BinaryImage, vaddr: u64) -> Option<Instruction> {
    let bytes = image.read_bytes(vaddr, 4)?;
    decode_bytes(bytes)
}
