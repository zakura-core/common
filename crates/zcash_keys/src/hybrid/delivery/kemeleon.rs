//! The Kemeleon encoding of an ML-KEM-1024 ciphertext, which looks like random bytes.
//!
//! This follows sections 4.1 and 4.3 of draft-irtf-cfrg-kemeleon-02. The draft gives no byte
//! order for the integers of section 4.1, so this takes the big-endian order of its section 5.1.
//! Both formats take variable time and are for interoperability experiments only.
//! Delivery uses compact (section 5.1), which requires a distinct payload length
//! and a fresh encapsulation on rejection. Never infer the format from the bytes.
//!
//! Use fresh randomness for each encoding. Keep the randomness and its seed secret
//! (Kemeleon draft 02 §6.2). The doctest uses a fixed seed only for reproducibility.
//!
//! ```
//! use zcash_keys::hybrid::delivery::kemeleon::{
//!     RAW_LEN, decode_compact, decode_standard, encode_compact, encode_standard,
//! };
//! # use rand::SeedableRng;
//! # let mut rng = rand_chacha::ChaCha12Rng::seed_from_u64(42);
//! # let ciphertext = [42; RAW_LEN];
//! let standard = encode_standard(&ciphertext, &mut rng);
//! assert_eq!(decode_standard(&standard), ciphertext);
//! if let Some(compact) = encode_compact(&ciphertext, &mut rng) {
//!     assert_eq!(decode_compact(&compact), ciphertext);
//! } else {
//!     // Discard this encapsulation and its shared secret before retrying.
//! }
//! ```
use alloc::vec::Vec;
use rand::{CryptoRng, RngExt};

/// The length of an ML-KEM-1024 ciphertext.
pub const RAW_LEN: usize = 1568;
/// The length of the standard encoding, before the delivery tag.
pub const ENCODED_LEN: usize = BLOCKS * BLOCK_LEN;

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

mod radix;
pub use radix::{decode_compact, decode_standard};

// Compact encodes the first four polynomials together and copies the last unchanged.
const VECTOR_POLYS: usize = BLOCKS - 1;
const RAW_VECTOR_LEN: usize = VECTOR_POLYS * N * DU as usize / 8;
const COMPACT_VECTOR_LEN: usize = 1498;
/// Length in bytes of a compact ciphertext, before any delivery tag.
pub const COMPACT_LEN: usize = COMPACT_VECTOR_LEN + RAW_LEN - RAW_VECTOR_LEN;

fn sample_polynomial(ct: &[u8; RAW_LEN], i: usize, rng: &mut impl CryptoRng) -> Vec<u32> {
    let d = bits(i);
    unpack(d, &ct[i * N * DU as usize / 8..])
        .into_iter()
        .map(|y| sample_preimage(d, y, rng))
        .collect()
}

/// Encode a ciphertext for standard delivery. The result always has [ENCODED_LEN] bytes.
/// Each polynomial retries its random multiple independently until the block fits.
pub fn encode_standard(ct: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> [u8; ENCODED_LEN] {
    let mut result = [0; ENCODED_LEN];
    for (i, block) in result.as_chunks_mut::<BLOCK_LEN>().0.iter_mut().enumerate() {
        let residues = sample_polynomial(ct, i, rng);
        loop {
            // 2^3072 / Q^N is less than 2^77.
            let multiple = rng.random::<u128>() >> (128 - 77);
            if radix::encode(&residues, block, multiple).is_some() {
                break;
            }
        }
    }
    result
}

// Eight d-bit coefficients occupy exactly d bytes, in little-endian order.
fn coefficients<const D: usize>(bytes: &[u8]) -> impl Iterator<Item = u32> {
    let (groups, rest) = bytes.as_chunks::<D>();
    debug_assert!(rest.is_empty());
    groups.iter().flat_map(|group| {
        let mut buf = [0; 16];
        buf[..D].copy_from_slice(group);
        let packed = u128::from_le_bytes(buf);
        (0..8).map(move |i| (packed >> (i * D)) as u32 & ((1 << D) - 1))
    })
}

/// Attempt one compact encoding without padding, returning [COMPACT_LEN] bytes on success.
///
/// On `None`, discard both the ciphertext and its shared secret. Encapsulate again
/// with fresh randomness before retrying.
pub fn encode_compact(ct: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> Option<[u8; COMPACT_LEN]> {
    let mut residues = [0; VECTOR_POLYS * N];
    for (dst, y) in residues
        .iter_mut()
        .zip(coefficients::<{ DU as usize }>(&ct[..RAW_VECTOR_LEN]))
    {
        *dst = sample_preimage(DU, y, rng);
    }
    let mut b = [0; COMPACT_LEN];
    radix::encode(&residues, &mut b[..COMPACT_VECTOR_LEN], 0)?;
    // Keep 11,981 bits, then randomize the three unused bits.
    if b[0] >= 32 {
        return None;
    }
    b[0] |= rng.random::<u8>() & 224;
    for y in coefficients::<{ DV as usize }>(&ct[RAW_VECTOR_LEN..]) {
        if y == 0 && rng.random_range(0..Q.div_ceil(1 << DV)) == 0 {
            return None;
        }
    }
    b[COMPACT_VECTOR_LEN..].copy_from_slice(&ct[RAW_VECTOR_LEN..]);
    Some(b)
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
        let [one, two] = [(); 2].map(|()| encode_standard(ciphertext.as_slice(), &mut rng));
        assert_ne!(one, two);
        for encoded in [one, two] {
            let decoded = decode_standard(&encoded);
            assert_eq!(&decoded, ciphertext.as_slice());
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod benchmark;
