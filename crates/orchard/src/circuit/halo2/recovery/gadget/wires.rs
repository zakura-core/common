//! Helpers over binary wires that the statements with a static tree share.

use alloc::vec::Vec;
use core::array;

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::message_bits;
use hinoki::{BinaryCircuitBuilder, BinaryWire};

use crate::hardware_wallet::KEY_BYTES;

pub(crate) const BYTE_BITS: usize = u8::BITS as usize;
/// The width of a word of ChaCha20.
const WORD_BITS: usize = u32::BITS as usize;
/// The words of the key of a note ciphertext.
pub(crate) const KEY_WORDS: usize = KEY_BYTES / size_of::<u32>();

/// One 32-bit word.
pub(crate) type Word = [BinaryWire; WORD_BITS];

/// The next `count` inputs of the circuit.
pub(crate) fn inputs(
    circuit: &mut BinaryCircuitBuilder,
    count: usize,
) -> Result<Vec<BinaryWire>, &'static str> {
    (0..count).map(|_| circuit.input()).collect()
}

/// The bits of `bytes`, as constants.
pub(crate) fn constants(bytes: &[u8]) -> Vec<BinaryWire> {
    message_bits(bytes).map(BinaryWire::constant).collect()
}

/// The words of a 32-byte string.
pub(crate) fn words(bits: &[BinaryWire]) -> [Word; KEY_WORDS] {
    array::from_fn(|word| array::from_fn(|bit| bits[word * WORD_BITS + bit].clone()))
}
