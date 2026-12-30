//! The Kemeleon encoding of an ML-KEM-1024 ciphertext, which looks like random bytes.
//!
//! This follows sections 4.1 and 4.3 of draft-irtf-cfrg-kemeleon-02. The draft gives no byte
//! order for the integers of section 4.1, so this takes the big-endian order of its section 5.1.
//! It is test code that takes variable time, and not for use in a wallet.
use alloc::{vec, vec::Vec};
use rand::{CryptoRng, RngExt};

/// The length of an ML-KEM-1024 ciphertext.
pub(super) const RAW_LEN: usize = 1568;
/// The length of its encoding.
pub(super) const ENCODED_LEN: usize = BLOCKS * BLOCK_LEN;

/// The ML-KEM modulus, and the number of coefficients of a polynomial.
const Q: u32 = 3329;
const N: usize = 256;

/// Each polynomial of a ciphertext takes one block, an integer below 2^3072.
const BLOCK_LEN: usize = 384;
const BLOCKS: usize = 5;
/// The bits per compressed coefficient, in the four polynomials of the first part of a
/// ciphertext and in the last one.
const DU: u32 = 11;
const DV: u32 = 5;

fn bits(block: usize) -> u32 {
    if block + 1 < BLOCKS { DU } else { DV }
}

/// `Compress_d` of FIPS 203. No quotient ends in a half, since `Q` is odd.
fn compress(d: u32, x: u32) -> u32 {
    (((x << d) + Q / 2) / Q) % (1 << d)
}

/// `Decompress_d` of FIPS 203.
fn decompress(d: u32, y: u32) -> u32 {
    (y * Q + (1 << (d - 1))) >> d
}

/// The most that compression to `d` bits moves a residue.
fn rounding(d: u32) -> u32 {
    if d == DU { 1 } else { 52 }
}

/// A random residue among those that compress to `y`.
fn sample_preimage(d: u32, y: u32, rng: &mut impl CryptoRng) -> u32 {
    let most = rounding(d);
    loop {
        let x = (decompress(d, y) + Q - most + rng.random_range(0..=2 * most)) % Q;
        if compress(d, x) == y {
            return x;
        }
    }
}

/// The coefficients that `bytes` packs at `d` bits each, the lowest bit first.
fn unpack(d: u32, bytes: &[u8]) -> Vec<u32> {
    let bit = |i: usize| u32::from(bytes[i / 8] >> (i % 8) & 1);
    let d = d as usize;
    (0..N)
        .map(|n| (0..d).map(|i| bit(n * d + i) << i).sum())
        .collect()
}

fn pack(d: u32, coefficients: &[u32]) -> Vec<u8> {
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

#[test]
fn preimages_cover_every_residue() {
    for d in [DU, DV] {
        for x in 0..Q {
            let moved = (x + Q - decompress(d, compress(d, x)) % Q) % Q;
            assert!(moved.min(Q - moved) <= rounding(d));
        }
    }
}

#[cfg(test)]
#[test]
fn kemeleon_round_trips() {
    use libcrux_ml_kem::mlkem1024;
    use rand::SeedableRng;
    let mut rng = rand_chacha::ChaCha12Rng::seed_from_u64(9);
    let kem = mlkem1024::generate_key_pair([9; 64]);
    for _ in 0..16 {
        let (ciphertext, _) = mlkem1024::encapsulate(kem.public_key(), rng.random());
        let [one, two] = [(); 2].map(|()| encode(ciphertext.as_slice(), &mut rng));
        assert_ne!(one, two);
        for encoded in [one, two] {
            let decoded = decode(&encoded.try_into().unwrap());
            assert_eq!(&decoded, ciphertext.as_slice());
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod benchmark;
