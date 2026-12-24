//! `hash_to_field` of [RFC 9380] with `expand_message_xmd` over BLAKE2b-512, as the Pasta
//! curves use it.
//!
//! [RFC 9380]: https://www.rfc-editor.org/rfc/rfc9380

use core::array;

use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::{
    binary_arx::{commit_word, constant_word},
    blake2b::{
        DIGEST_WORDS, PERSONALIZATION_BYTES,
        binary::{hash_unassigned, message_bits},
    },
};

const WORD_BITS: usize = u64::BITS as usize;
const BYTE_BITS: usize = u8::BITS as usize;
const DIGEST_BYTES: usize = DIGEST_WORDS * WORD_BITS / BYTE_BITS;
/// BLAKE2b's input block, which `expand_message_xmd` puts before the message as zeros.
const BLOCK_BYTES: usize = 128;
/// The Pasta curves always expand a message to two field elements.
const ELEMENTS: usize = 2;
/// The length of the expansion in two bytes, then the index of the first digest.
const LENGTH_AND_INDEX: [u8; 3] = [0, (ELEMENTS * DIGEST_BYTES) as u8, 0];
const PERSONALIZATION: [u8; PERSONALIZATION_BYTES] = [0; PERSONALIZATION_BYTES];

/// The separator of a hash to the base field of `curve_id` under the group hash's
/// `domain_prefix`, followed by its length, which has to fit in a byte.
fn domain_separator(domain_prefix: &str, curve_id: &str) -> Result<Vec<u8>, &'static str> {
    let mut domain = format!("{domain_prefix}-{curve_id}_XMD:BLAKE2b_SSWU_RO_").into_bytes();
    let length =
        u8::try_from(domain.len()).map_err(|_| "a domain separator is longer than 255 bytes")?;
    domain.push(length);
    Ok(domain)
}

/// The two 512-bit integers that hashing `message` to the base field of `curve_id` reduces,
/// under the group hash's `domain_prefix`, as little-endian words.
///
/// # Errors
///
/// Returns an error if the domain separator is longer than 255 bytes.
pub fn integers(
    domain_prefix: &str,
    curve_id: &str,
    message: &[u8],
) -> Result<[[u64; DIGEST_WORDS]; ELEMENTS], &'static str> {
    let domain = domain_separator(domain_prefix, curve_id)?;
    let hash = |parts: &[&[u8]]| {
        let mut state = blake2b_simd::Params::new()
            .personal(&PERSONALIZATION)
            .to_state();
        for part in parts {
            state.update(part);
        }
        *state.update(&domain).finalize().as_array()
    };
    let first = hash(&[&[0; BLOCK_BYTES], message, &LENGTH_AND_INDEX]);
    let mut previous = [0; DIGEST_BYTES];
    let mut index = 0;
    Ok([(); ELEMENTS].map(|()| {
        index += 1;
        let mixed: [u8; DIGEST_BYTES] = array::from_fn(|i| first[i] ^ previous[i]);
        previous = hash(&[&mixed, &[index]]);
        let words = previous.as_chunks::<{ size_of::<u64>() }>().0;
        array::from_fn(|i| u64::from_be_bytes(words[DIGEST_WORDS - 1 - i]))
    }))
}

/// Compute the first `COUNT` of the [`integers`] of a message.
///
/// Message bits are least significant first within each byte. Each word of an integer is
/// contiguous committed bits, least significant first. Bind the words to cells and reduce
/// those with [`ReductionConfig::reduce`].
///
/// # Errors
///
/// Returns an error for an incomplete message byte, wires from a different builder, a
/// domain separator longer than 255 bytes, or if the builder reaches its capacity.
///
/// [`ReductionConfig::reduce`]: super::reduction::ReductionConfig::reduce
pub fn hash_to_field<const COUNT: usize>(
    circuit: &mut BinaryCircuitBuilder,
    domain_prefix: &str,
    curve_id: &str,
    message: &[BinaryWire],
) -> Result<[[[BinaryWire; WORD_BITS]; DIGEST_WORDS]; COUNT], &'static str> {
    const { assert!(1 <= COUNT && COUNT <= ELEMENTS) };
    let constants = |bytes: &[u8]| {
        message_bits(bytes)
            .map(BinaryWire::constant)
            .collect::<Vec<_>>()
    };
    let domain = constants(&domain_separator(domain_prefix, curve_id)?);

    let first = [
        &constants(&[0; BLOCK_BYTES]),
        message,
        &constants(&LENGTH_AND_INDEX),
        &domain,
    ]
    .concat();
    let first: [_; DIGEST_WORDS] = hash_unassigned(circuit, &PERSONALIZATION, &first)?;

    let mut integers = array::from_fn(|_| array::from_fn(|_| constant_word(0)));
    let mut previous: [[BinaryWire; WORD_BITS]; DIGEST_WORDS] =
        array::from_fn(|_| constant_word(0));
    for (index, integer) in (1..).zip(&mut integers) {
        let mut block = Vec::with_capacity(DIGEST_WORDS * WORD_BITS + BYTE_BITS + domain.len());
        for (first, previous) in first.iter().flatten().zip(previous.iter().flatten()) {
            block.push(circuit.derive(first.clone().xor(previous)?)?);
        }
        block.extend(constants(&[index]));
        block.extend_from_slice(&domain);
        previous = hash_unassigned(circuit, &PERSONALIZATION, &block)?;
        // A digest is a big-endian integer, but BLAKE2b's words are little-endian.
        for (word, digest) in integer.iter_mut().rev().zip(&previous) {
            let bits = array::from_fn(|bit| {
                let byte = size_of::<u64>() - 1 - bit / BYTE_BITS;
                digest[byte * BYTE_BITS + bit % BYTE_BITS].clone()
            });
            *word = commit_word(circuit, bits)?;
        }
    }
    Ok(integers)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_the_native_integers() {
        for message in [&b""[..], b"an 11 byte!", &[0xa7; 40]] {
            let mut circuit = BinaryCircuitBuilder::new().with_constant_folding();
            let input: Vec<_> = message_bits(message).collect();
            let wires: Vec<_> = input.iter().map(|_| circuit.input().unwrap()).collect();
            let slots: [_; ELEMENTS] = hash_to_field(&mut circuit, "z.cash:test", "pallas", &wires)
                .unwrap()
                .map(|words| words.map(|word| circuit.wire_index(&word[0]).unwrap()));
            let bits = circuit.build().unwrap().evaluate(&input).unwrap();
            let actual = slots.map(|words| {
                words.map(|slot| {
                    (0..WORD_BITS).fold(0, |word, bit| word | u64::from(bits[slot + bit]) << bit)
                })
            });
            assert_eq!(actual, integers("z.cash:test", "pallas", message).unwrap());
        }
    }

    #[test]
    fn a_domain_separator_has_at_most_255_bytes() {
        for (prefix_bytes, fits) in [(227, true), (228, false)] {
            let prefix = "a".repeat(prefix_bytes);
            let mut circuit = BinaryCircuitBuilder::new();
            assert_eq!(integers(&prefix, "pallas", b"").is_ok(), fits);
            assert_eq!(
                hash_to_field::<1>(&mut circuit, &prefix, "pallas", &[]).is_ok(),
                fits
            );
        }
    }
}
