//! Helpers over binary wires that the statements with a static tree share.

use alloc::vec::Vec;
use core::array;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::message_bits;
use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::KEY_BYTES;

pub(super) const BYTE_BITS: usize = u8::BITS as usize;
/// The width of a word of ChaCha20.
const WORD_BITS: usize = u32::BITS as usize;
/// The words of the key of a note ciphertext.
pub(super) const KEY_WORDS: usize = KEY_BYTES / size_of::<u32>();

/// One 32-bit word.
pub(super) type Word = [BinaryWire; WORD_BITS];

/// The next `count` inputs of the circuit.
pub(super) fn inputs(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    (0..count).map(|_| circuit.input()).collect()
}

/// The bits of `bytes`, as constants.
pub(super) fn constants(bytes: &[u8]) -> Vec<BinaryWire> {
    message_bits(bytes).map(BinaryWire::constant).collect()
}

/// The words of a 32-byte string.
pub(super) fn words(bits: &[BinaryWire]) -> [Word; KEY_WORDS] {
    array::from_fn(|word| array::from_fn(|bit| bits[word * WORD_BITS + bit].clone()))
}
