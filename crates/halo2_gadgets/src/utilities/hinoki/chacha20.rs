//! The ChaCha20 keystream ([RFC 8439]) over binary wires.
//!
//! [RFC 8439]: https://www.rfc-editor.org/rfc/rfc8439

use core::array;

use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::{
    binary_arx::{Word, add, constant_word, xor_rotated_right},
    blake2b::MIX_COLUMNS,
};

const WORD_BITS: usize = u32::BITS as usize;
const KEY_WORDS: usize = 8;
const BLOCK_WORDS: usize = 16;
/// "expand 32-byte k", as little-endian words.
const CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];
const COUNTER_WORD: usize = CONSTANTS.len() + KEY_WORDS;
const DOUBLE_ROUNDS: usize = 10;

/// The first `WORDS` words of the ChaCha20 block of `key` at `counter`, with an all-zero
/// nonce.
///
/// Key and keystream words are little-endian, with bits least significant first. The
/// keystream wires need not be allocated slots.
///
/// # Errors
///
/// Returns an error for more than one block of words, for wires from a different builder,
/// or if the builder reaches its capacity.
pub fn keystream<const WORDS: usize>(
    circuit: &mut BinaryCircuitBuilder,
    key: &[[BinaryWire; WORD_BITS]; KEY_WORDS],
    counter: u32,
) -> Result<[[BinaryWire; WORD_BITS]; WORDS], &'static str> {
    const { assert!(WORDS <= BLOCK_WORDS, "a ChaCha20 block has sixteen words") };
    for wire in key.iter().flatten() {
        circuit.validate(wire)?;
    }
    let initial: [Word<WORD_BITS>; BLOCK_WORDS] = array::from_fn(|i| match i {
        0..4 => constant_word(u64::from(CONSTANTS[i])),
        4..COUNTER_WORD => key[i - CONSTANTS.len()].clone(),
        COUNTER_WORD => constant_word(u64::from(counter)),
        _ => constant_word(0),
    });
    let mut state = initial.clone();
    for _ in 0..DOUBLE_ROUNDS {
        // The columns and then the diagonals of a double round are BLAKE's.
        for [a, b, c, d] in MIX_COLUMNS {
            // Left rotations by 16, 12, 8 and 7, written as right rotations.
            for (sum, addend, mixed, rotation) in
                [(a, b, d, 16), (c, d, b, 20), (a, b, d, 24), (c, d, b, 25)]
            {
                let left = state[sum].clone();
                state[sum] = add(circuit, &left, &mut state[addend], true)?;
                state[mixed] = xor_rotated_right(&state[mixed], &state[sum], rotation)?;
            }
        }
    }
    let mut output = array::from_fn(|_| constant_word(0));
    for ((output, word), initial) in output.iter_mut().zip(&mut state).zip(&initial) {
        *output = add(circuit, initial, word, false)?;
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// RFC 8439, appendix A.1, test vector 3: the key ends in one and the counter is one.
    #[test]
    fn matches_rfc_8439() {
        const KEYSTREAM: [u8; 4 * BLOCK_WORDS] = [
            0x3a, 0xeb, 0x52, 0x24, 0xec, 0xf8, 0x49, 0x92, 0x9b, 0x9d, 0x82, 0x8d, 0xb1, 0xce,
            0xd4, 0xdd, 0x83, 0x20, 0x25, 0xe8, 0x01, 0x8b, 0x81, 0x60, 0xb8, 0x22, 0x84, 0xf3,
            0xc9, 0x49, 0xaa, 0x5a, 0x8e, 0xca, 0x00, 0xbb, 0xb4, 0xa7, 0x3b, 0xda, 0xd1, 0x92,
            0xb5, 0xc4, 0x2f, 0x73, 0xf2, 0xfd, 0x4e, 0x27, 0x36, 0x44, 0xc8, 0xb3, 0x61, 0x25,
            0xa6, 0x4a, 0xdd, 0xeb, 0x00, 0x6c, 0x13, 0xa0,
        ];
        let mut key = [false; KEY_WORDS * WORD_BITS];
        key[(4 * KEY_WORDS - 1) * u8::BITS as usize] = true;
        for mut circuit in [
            BinaryCircuitBuilder::new(),
            BinaryCircuitBuilder::new().with_constant_folding(),
        ] {
            let wires = array::from_fn(|_| array::from_fn(|_| circuit.input().unwrap()));
            let output: [_; BLOCK_WORDS] = keystream(&mut circuit, &wires, 1).unwrap();
            let slots: Vec<_> = output
                .into_iter()
                .flatten()
                .map(|bit| {
                    let bit = circuit.assign(bit, None).unwrap();
                    circuit.wire_index(&bit).unwrap()
                })
                .collect();
            let bits = circuit.build().unwrap().evaluate(&key).unwrap();
            let expected = KEYSTREAM
                .iter()
                .flat_map(|byte| (0..u8::BITS).map(move |bit| byte >> bit & 1 != 0));
            assert!(slots.into_iter().map(|slot| bits[slot]).eq(expected));
        }
    }
}
