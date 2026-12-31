//! Original byte-at-a-time implementation for compatibility and timing comparisons.
use super::super::{
    BLOCK_LEN, BLOCKS, ENCODED_LEN, N, Q, RAW_LEN, bits, compress, sample_preimage, unpack,
};
use alloc::{vec, vec::Vec};
use rand::{CryptoRng, RngExt};

pub(super) fn pack(d: u32, coefficients: &[u32]) -> Vec<u8> {
    let d = d as usize;
    let mut bytes = vec![0; N * d / 8];
    for (n, coefficient) in coefficients.iter().enumerate() {
        for i in 0..d {
            let at = n * d + i;
            bytes[at / 8] |= ((coefficient >> i & 1) as u8) << (at % 8);
        }
    }
    bytes
}

/// A random integer below 2^3072 whose remainder modulo `Q^N` has these digits in base `Q`.
fn encode_block(residues: &[u32], rng: &mut impl CryptoRng) -> [u8; BLOCK_LEN] {
    // 2^3072 / Q^N is less than 2^77. Trying again when the integer is too large leaves each
    // possible multiple of Q^N equally likely.
    loop {
        let multiple = rng.random::<u128>() >> (128 - 77);
        let mut block = [0; BLOCK_LEN];
        block[BLOCK_LEN - 16..].copy_from_slice(&multiple.to_be_bytes());
        let fits = residues.iter().rev().all(|residue| {
            let mut carry = *residue;
            for byte in block.iter_mut().rev() {
                carry += u32::from(*byte) * Q;
                *byte = carry as u8;
                carry >>= 8;
            }
            carry == 0
        });
        if fits {
            return block;
        }
    }
}

fn decode_block(block: &[u8]) -> Vec<u32> {
    let mut block = block.to_vec();
    (0..N)
        .map(|_| {
            block.iter_mut().fold(0, |remainder, byte| {
                let dividend = remainder << 8 | u32::from(*byte);
                *byte = (dividend / Q) as u8;
                dividend % Q
            })
        })
        .collect()
}

pub(super) fn encode(ciphertext: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> Vec<u8> {
    let mut rest = &ciphertext[..];
    let mut encoded = Vec::with_capacity(ENCODED_LEN);
    for d in (0..BLOCKS).map(bits) {
        let (polynomial, others) = rest.split_at(N * d as usize / 8);
        rest = others;
        let residues: Vec<_> = unpack(d, polynomial)
            .into_iter()
            .map(|y| sample_preimage(d, y, rng))
            .collect();
        encoded.extend(encode_block(&residues, rng));
    }
    assert!(rest.is_empty());
    encoded
}

/// Every string of this length decodes to a ciphertext, as random filler must.
pub fn decode(encoded: &[u8; ENCODED_LEN]) -> [u8; RAW_LEN] {
    let polynomials = encoded.chunks(BLOCK_LEN).enumerate();
    let ciphertext: Vec<_> = polynomials
        .flat_map(|(block, bytes)| {
            let d = bits(block);
            let residues = decode_block(bytes);
            let compressed: Vec<_> = residues.into_iter().map(|x| compress(d, x)).collect();
            pack(d, &compressed)
        })
        .collect();
    ciphertext.try_into().unwrap()
}
