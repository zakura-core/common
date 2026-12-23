//! BLAKE3 over binary wires: the derive-key function of one block, and the keyed hash
//! of one chunk.

use core::array;

use hinoki::{BinaryCircuitBuilder, BinaryWire};

use crate::utilities::hinoki::{
    binary_arx::{Word, commit_word, constant_word, derive_word, mix, xor_rotated_right},
    blake2b::MIX_COLUMNS,
};

use super::{
    BLOCK_WORDS, CHUNK_END, CHUNK_START, CV_WORDS, DERIVE_KEY_MATERIAL, IV, KEYED_HASH,
    PERMUTATION, ROOT, ROTATIONS, ROUNDS, WORD_BITS,
};

const BLOCK_BITS: usize = BLOCK_WORDS * WORD_BITS;
/// The one set bit of a full block's length in bytes. Half a block sets the bit below it.
const FULL_BLOCK_BIT: usize = ::blake3::BLOCK_LEN.ilog2() as usize;

/// Hash one full block of material under a BLAKE3 derive-key context.
///
/// The block is sixteen 32-bit words in message order, with bits least
/// significant first within each word. The eight output words are in digest
/// order with contiguous committed bits in the same bit order.
///
/// # Errors
///
/// Returns an error for wires from a different builder or if the builder
/// reaches its capacity.
pub fn derive_key_block(
    circuit: &mut BinaryCircuitBuilder,
    context: &str,
    block: &[[BinaryWire; WORD_BITS]; BLOCK_WORDS],
) -> Result<[[BinaryWire; WORD_BITS]; CV_WORDS], &'static str> {
    if circuit.folds_constants() {
        for wire in block.iter().flatten() {
            circuit.validate(wire)?;
        }
    }
    let key = ::blake3::hazmat::hash_derive_key_context(context);
    let key_words = key.as_chunks::<{ size_of::<u32>() }>().0;
    let mut digest = compress(
        circuit,
        &array::from_fn(|i| constant_word(u64::from(u32::from_le_bytes(key_words[i])))),
        block,
        constant_word(::blake3::BLOCK_LEN as u64),
        CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_MATERIAL,
    )?;
    for word in &mut digest {
        *word = commit_word(circuit, word.clone())?;
    }
    Ok(digest)
}

/// The BLAKE3 keyed hash of a nonempty message of whole bytes, at most one chunk long.
///
/// Key, message and digest bits are least significant first within each word or byte.
/// The digest wires need not be allocated slots. [`BinaryCircuitBuilder::assign`] allocates
/// one before it is bound to a cell.
///
/// # Errors
///
/// Returns an error for a message of another length, for wires from a different
/// builder, or if the builder reaches its capacity.
pub fn keyed_hash(
    circuit: &mut BinaryCircuitBuilder,
    key: &[[BinaryWire; WORD_BITS]; CV_WORDS],
    message: &[BinaryWire],
) -> Result<[[BinaryWire; WORD_BITS]; CV_WORDS], &'static str> {
    let bytes = message.len() / u8::BITS as usize;
    if !message.len().is_multiple_of(u8::BITS as usize)
        || !(1..=::blake3::CHUNK_LEN).contains(&bytes)
    {
        return Err("BLAKE3 input must be one chunk of whole bytes");
    }
    for wire in key.iter().flatten().chain(message) {
        circuit.validate(wire)?;
    }
    let mut cv = key.clone();
    let last = message.len().div_ceil(BLOCK_BITS) - 1;
    for (index, bits) in message.chunks(BLOCK_BITS).enumerate() {
        let block = array::from_fn(|word| {
            array::from_fn(|bit| {
                bits.get(word * WORD_BITS + bit)
                    .cloned()
                    .unwrap_or_default()
            })
        });
        let mut flags = KEYED_HASH;
        if index == 0 {
            flags |= CHUNK_START;
        }
        if index == last {
            flags |= CHUNK_END | ROOT;
        }
        let length = constant_word((bits.len() / u8::BITS as usize) as u64);
        cv = compress(circuit, &cv, &block, length, flags)?;
        for word in &mut cv {
            *word = derive_word(circuit, word.clone())?;
        }
    }
    Ok(cv)
}

/// The BLAKE3 keyed hash of `left || right` if `has_right` is set, and of `left` alone
/// otherwise, when `right` is ignored.
///
/// Bit order and digest wires are as in [`keyed_hash`].
///
/// # Errors
///
/// Returns an error for wires from a different builder or if the builder reaches its
/// capacity.
pub fn keyed_hash_optional_right(
    circuit: &mut BinaryCircuitBuilder,
    key: &[[BinaryWire; WORD_BITS]; CV_WORDS],
    left: &[[BinaryWire; WORD_BITS]; CV_WORDS],
    right: &[[BinaryWire; WORD_BITS]; CV_WORDS],
    has_right: &BinaryWire,
) -> Result<[[BinaryWire; WORD_BITS]; CV_WORDS], &'static str> {
    for wire in key.iter().chain(left).flatten() {
        circuit.validate(wire)?;
    }
    let mut block: [Word<WORD_BITS>; BLOCK_WORDS] = array::from_fn(|_| constant_word(0));
    block[..CV_WORDS].clone_from_slice(left);
    // Bytes past the end of a block are zero, so an absent child must not reach the hash.
    for (word, right) in block[CV_WORDS..].iter_mut().zip(right) {
        for (bit, right) in word.iter_mut().zip(right) {
            *bit = circuit.and(right, has_right)?;
        }
    }
    let mut length = constant_word(0);
    length[FULL_BLOCK_BIT] = has_right.clone();
    length[FULL_BLOCK_BIT - 1] = has_right.clone().xor(&BinaryWire::constant(true))?;
    let mut digest = compress(
        circuit,
        key,
        &block,
        length,
        KEYED_HASH | CHUNK_START | CHUNK_END | ROOT,
    )?;
    for word in &mut digest {
        *word = derive_word(circuit, word.clone())?;
    }
    Ok(digest)
}

/// Compress one block of the first chunk, and return the next chaining value as XOR forms
/// that have no slot yet.
fn compress(
    circuit: &mut BinaryCircuitBuilder,
    cv: &[Word<WORD_BITS>; CV_WORDS],
    block: &[Word<WORD_BITS>; BLOCK_WORDS],
    length: Word<WORD_BITS>,
    flags: u32,
) -> Result<[Word<WORD_BITS>; CV_WORDS], &'static str> {
    let mut state: [Word<WORD_BITS>; BLOCK_WORDS] = array::from_fn(|i| match i {
        0..CV_WORDS => cv[i].clone(),
        8..12 => constant_word(u64::from(IV[i - CV_WORDS])),
        // The counter of the first chunk is zero.
        12 | 13 => constant_word(0),
        14 => length.clone(),
        _ => constant_word(u64::from(flags)),
    });
    let mut schedule: [usize; BLOCK_WORDS] = array::from_fn(|i| i);
    for _ in 0..ROUNDS {
        for (positions, [x, y]) in MIX_COLUMNS.into_iter().zip(schedule.as_chunks::<2>().0) {
            mix(
                circuit, &mut state, positions, &block[*x], &block[*y], ROTATIONS,
            )?;
        }
        schedule = PERMUTATION.map(|i| schedule[i]);
    }
    let mut next = array::from_fn(|_| constant_word(0));
    for (i, word) in next.iter_mut().enumerate() {
        *word = xor_rotated_right(&state[i], &state[i + CV_WORDS], 0)?;
    }
    Ok(next)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::utilities::hinoki::blake2b::binary::message_bits;

    #[test]
    fn word_additions_match_native_blake3() {
        const CONTEXT: &str = "halo2 word-addition BLAKE3 test";
        let material: [u8; ::blake3::BLOCK_LEN] = array::from_fn(|i| (i as u8).wrapping_mul(7));
        let input = material
            .iter()
            .flat_map(|&byte| (0..u8::BITS).map(move |i| (byte >> i) & 1 != 0));
        let mut builder = BinaryCircuitBuilder::new()
            .with_constant_folding()
            .with_word_additions(usize::MAX, usize::MAX);
        let block = array::from_fn(|_| array::from_fn(|_| builder.input().unwrap()));
        let digest = derive_key_block(&mut builder, CONTEXT, &block).unwrap();
        let output: Vec<_> = digest
            .iter()
            .flatten()
            .map(|bit| builder.wire_index(bit).unwrap())
            .collect();
        let bits = builder
            .build()
            .evaluate(&input.collect::<Vec<_>>())
            .unwrap();
        let actual: Vec<_> = output
            .chunks_exact(u8::BITS as usize)
            .map(|slots| {
                slots
                    .iter()
                    .enumerate()
                    .fold(0u8, |value, (i, &slot)| value | (u8::from(bits[slot]) << i))
            })
            .collect();
        assert_eq!(actual, ::blake3::derive_key(CONTEXT, &material));
    }

    /// Evaluate a digest that `hash` computes from the bits of `input`.
    fn digest(
        input: &[u8],
        hash: impl FnOnce(
            &mut BinaryCircuitBuilder,
            &[BinaryWire],
        ) -> Result<[Word<WORD_BITS>; CV_WORDS], &'static str>,
    ) -> [u8; ::blake3::OUT_LEN] {
        let input: Vec<_> = message_bits(input).collect();
        let mut builder = BinaryCircuitBuilder::new().with_constant_folding();
        let wires: Vec<_> = input.iter().map(|_| builder.input().unwrap()).collect();
        let slots = hash(&mut builder, &wires).unwrap().map(|word| {
            let word = commit_word(&mut builder, word).unwrap();
            builder.wire_index(&word[0]).unwrap()
        });
        let bits = builder.build().evaluate(&input).unwrap();
        let bit = |i: usize| bits[slots[i / WORD_BITS] + i % WORD_BITS];
        array::from_fn(|byte| (0..8).fold(0, |value, i| value | u8::from(bit(8 * byte + i)) << i))
    }

    /// The words of consecutive wires.
    fn words(wires: &[BinaryWire]) -> [Word<WORD_BITS>; CV_WORDS] {
        array::from_fn(|word| array::from_fn(|bit| wires[word * WORD_BITS + bit].clone()))
    }

    const KEY: [u8; ::blake3::KEY_LEN] = *b"halo2 keyed BLAKE3 gadget test 1";

    #[test]
    fn keyed_hash_matches_native_blake3() {
        for length in [1, 64, 65, 116, 1024] {
            let message: Vec<_> = (0..length).map(|i| (i as u8).wrapping_mul(13)).collect();
            let actual = digest(&[&KEY[..], &message].concat(), |circuit, wires| {
                let (key, message) = wires.split_at(CV_WORDS * WORD_BITS);
                keyed_hash(circuit, &words(key), message)
            });
            assert_eq!(actual, *::blake3::keyed_hash(&KEY, &message).as_bytes());
        }
    }

    #[test]
    fn an_absent_right_child_does_not_reach_the_hash() {
        let children: [u8; ::blake3::BLOCK_LEN] = array::from_fn(|i| (i as u8).wrapping_mul(29));
        for (has_right, hashed) in [(0, &children[..::blake3::OUT_LEN]), (1, &children[..])] {
            let input = [&KEY[..], &children, &[has_right]].concat();
            let actual = digest(&input, |circuit, wires| {
                let [key, left, right] =
                    array::from_fn(|i| words(&wires[i * CV_WORDS * WORD_BITS..]));
                keyed_hash_optional_right(circuit, &key, &left, &right, &wires[3 * 256])
            });
            assert_eq!(actual, *::blake3::keyed_hash(&KEY, hashed).as_bytes());
        }
    }
}
