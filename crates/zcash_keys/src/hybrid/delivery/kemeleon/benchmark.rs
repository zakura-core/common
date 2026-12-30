//! Run the ignored test in release mode. See docs/kemeleon-benchmark.md.
use super::{
    COMPACT_LEN, COMPACT_VECTOR_LEN, DU, DV, ENCODED_LEN, N, Q, RAW_LEN, RAW_VECTOR_LEN,
    VECTOR_POLYS, compress, decode_compact, decode_standard, encode_compact, encode_standard,
};
use alloc::vec::Vec;
use baseline::pack;
use num_bigint::BigUint;
use rand::{CryptoRng, RngExt, SeedableRng};
use rand_chacha::ChaCha12Rng;

mod baseline;
mod delivery;

#[derive(Clone, Copy, Debug)]
enum Format {
    Baseline,
    Standard,
    Compact,
}

impl Format {
    fn decode(self, b: &[u8; ENCODED_LEN]) -> [u8; RAW_LEN] {
        match self {
            Self::Baseline => baseline::decode(b),
            Self::Standard => decode_standard(b),
            Self::Compact => decode_compact(b.first_chunk().unwrap()),
        }
    }

    fn attempt(self, ct: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> Option<Vec<u8>> {
        match self {
            Self::Baseline => Some(baseline::encode(ct, rng)),
            Self::Standard => Some(encode_standard(ct, rng).to_vec()),
            Self::Compact => encode_compact(ct, rng).map(Vec::from),
        }
    }
}

// Independent exact-integer reference for the compact radix conversion.
fn reference(bytes: &[u8; COMPACT_LEN]) -> Vec<u8> {
    let mut b = bytes[..COMPACT_VECTOR_LEN].to_vec();
    b[0] &= 31;
    let mut x = BigUint::from_bytes_be(&b);
    let mut out = Vec::new();
    for _ in 0..VECTOR_POLYS {
        let digits: Vec<_> = (0..N)
            .map(|_| {
                let r = u32::try_from(&x % Q).unwrap();
                x /= Q;
                compress(DU, r)
            })
            .collect();
        out.extend(pack(DU, &digits));
    }
    out.extend_from_slice(&bytes[COMPACT_VECTOR_LEN..COMPACT_LEN]);
    out
}

#[test]
fn compare_codecs() {
    let mut rng = ChaCha12Rng::seed_from_u64(937);
    let mut b = [0; ENCODED_LEN];
    let mut accepted = 0;
    for i in 0..32 {
        rng.fill(&mut b[..]);
        if i < 2 {
            b.fill(if i == 0 { 0 } else { 255 });
        }
        let raw = baseline::decode(&b);
        assert_eq!(Format::Standard.decode(&b), raw);
        assert_eq!(
            Format::Compact.decode(&b).as_slice(),
            reference(b.first_chunk().unwrap())
        );
        let mut other = rng.clone();
        assert_eq!(
            encode_standard(&raw, &mut other).as_slice(),
            baseline::encode(&raw, &mut rng)
        );
        if let Some(encoded) = encode_compact(&raw, &mut rng) {
            accepted += 1;
            assert_eq!(reference(&encoded), raw);
            assert_eq!(decode_compact(&encoded), raw);
        }
    }
    assert!(accepted > 0, "no compact round trips were exercised");
    assert!(accepted < 32, "no compact retries were exercised");
}

#[test]
fn compact_carry_boundaries() {
    // Exercise each split just below, at and above a base-Q carry.
    for n in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1023] {
        let power = BigUint::from(Q).pow(n);
        for x in [&power - 1u8, power.clone(), &power + 1u8] {
            let bytes = x.to_bytes_be();
            let mut b = [0; ENCODED_LEN];
            b[COMPACT_VECTOR_LEN - bytes.len()..COMPACT_VECTOR_LEN].copy_from_slice(&bytes);
            assert_eq!(
                Format::Compact.decode(&b).as_slice(),
                reference(b.first_chunk().unwrap())
            );
        }
    }
}

#[test]
fn standard_carry_boundaries() {
    for n in [1, 2, 4, 8, 16, 32, 64, 128, 255, 256] {
        let power = BigUint::from(Q).pow(n);
        for x in [&power - 1u8, power.clone(), &power + 1u8] {
            let bytes = x.to_bytes_be();
            let mut encoded = [0; ENCODED_LEN];
            for block in encoded.as_chunks_mut::<{ super::BLOCK_LEN }>().0 {
                block[super::BLOCK_LEN - bytes.len()..].copy_from_slice(&bytes);
            }
            assert_eq!(decode_standard(&encoded), baseline::decode(&encoded));
        }
    }
}

#[test]
fn compact_ignores_only_the_filler_bits_in_the_first_byte() {
    let mut encoded = [0; COMPACT_LEN];
    let expected = decode_compact(&encoded);
    for filler in 0..8 {
        encoded[0] = filler << 5;
        assert_eq!(decode_compact(&encoded), expected);
    }
    encoded[0] = 1;
    assert_ne!(decode_compact(&encoded), expected);
}

#[test]
fn compact_decodes_a_known_ciphertext() {
    // Local fixture calculated separately with Python integers. Keep the low
    // 11,981 bits of the big-endian prefix, then use divmod(x, 3329) 1,024 times.
    // Pack round(2048 * residue / 3329) mod 2048 low bits first and append the suffix.
    let encoded = core::array::from_fn(|i| (73 * i + 197) as u8);
    let raw = decode_compact(&encoded);
    assert_eq!(
        hex::encode(crate::hybrid::tests::sha256(&raw)),
        "826c185e853750985f967ddc4a641dc3584e51fd3d9d1761a7bd8248bb955ccb"
    );
}

#[test]
fn compact_rejects_an_oversized_vector() {
    // Every suffix coefficient is nonzero, so only the vector can cause rejection.
    let mut ct = [0xff; RAW_LEN];
    let mut rng = ChaCha12Rng::seed_from_u64(0);
    assert!(encode_compact(&ct, &mut rng.clone()).is_none());
    ct[..RAW_VECTOR_LEN].fill(0);
    assert!(encode_compact(&ct, &mut rng).is_some());
}

#[test]
fn compact_rejects_a_zero_suffix_coefficient() {
    // A zero vector always fits. Seed 35 selects rejection at the first zero
    // coefficient in the suffix, while seed 0 accepts the same ciphertext.
    let mut ct = [0; RAW_LEN];
    ct[RAW_VECTOR_LEN..].fill(0xff);
    let mut rng = ChaCha12Rng::seed_from_u64(35);
    assert!(encode_compact(&ct, &mut rng.clone()).is_some());

    // Clear just the first five-bit coefficient, keeping the same random draws.
    ct[RAW_VECTOR_LEN] &= !((1 << DV) - 1);
    assert!(encode_compact(&ct, &mut rng).is_none());
    assert!(encode_compact(&ct, &mut ChaCha12Rng::seed_from_u64(0)).is_some());
}
