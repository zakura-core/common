//! Experimental variable-time codecs for comparing the two Kemeleon formats.
//! Run the ignored test in release mode. See crates/zcash_keys/KEMELEON.md.
use super::{
    BLOCK_LEN, BLOCKS, DU, DV, ENCODED_LEN, N, Q, RAW_LEN, bits, compress, pack, sample_preimage,
    unpack,
};
use alloc::vec::Vec;
use num_bigint::BigUint;
use rand::{CryptoRng, RngExt, SeedableRng};
use rand_chacha::ChaCha12Rng;

mod delivery;
mod radix;

// Compact encodes the first four polynomials together and copies the last unchanged.
const VECTOR_POLYS: usize = BLOCKS - 1;
const RAW_VECTOR_LEN: usize = VECTOR_POLYS * N * DU as usize / 8;
const COMPACT_VECTOR_LEN: usize = 1498;
const COMPACT_LEN: usize = COMPACT_VECTOR_LEN + RAW_LEN - RAW_VECTOR_LEN;

#[derive(Clone, Copy, Debug)]
enum Format {
    Standard,
    Compact,
}

impl Format {
    fn decode(self, b: &[u8; ENCODED_LEN]) -> [u8; RAW_LEN] {
        radix::decode(b, self)
    }

    // Sections 4.3 and 5.1 of draft-irtf-cfrg-kemeleon-02.
    // None requires a fresh encapsulation, including a new shared secret.
    fn attempt(self, ct: &[u8; RAW_LEN], rng: &mut impl CryptoRng) -> Option<Vec<u8>> {
        let sample = |i: usize, rng: &mut _| {
            let d = bits(i);
            unpack(d, &ct[i * N * DU as usize / 8..])
                .into_iter()
                .map(|y| sample_preimage(d, y, rng))
                .collect::<Vec<_>>()
        };
        match self {
            Self::Standard => {
                let mut result = Vec::with_capacity(ENCODED_LEN);
                for i in 0..BLOCKS {
                    let residues = sample(i, rng);
                    loop {
                        let m = rng.random::<u128>() >> (128 - 77);
                        if let Some(block) = radix::encode(&residues, BLOCK_LEN, m) {
                            result.extend(block);
                            break;
                        }
                    }
                }
                Some(result)
            }
            Self::Compact => {
                let residues: Vec<_> = (0..VECTOR_POLYS).flat_map(|i| sample(i, rng)).collect();
                let mut b = radix::encode(&residues, COMPACT_VECTOR_LEN, 0)?;
                // Keep 11,981 bits, then randomize the three unused bits.
                if b[0] >= 32 {
                    return None;
                }
                b[0] |= rng.random::<u8>() & 224;
                for y in unpack(DV, &ct[RAW_VECTOR_LEN..]) {
                    if y == 0 && rng.random_range(0..Q.div_ceil(1 << DV)) == 0 {
                        return None;
                    }
                }
                b.extend_from_slice(&ct[RAW_VECTOR_LEN..]);
                assert_eq!(b.len(), COMPACT_LEN);
                // The existing note API hashes a fixed-length payload, including this padding.
                b.resize(ENCODED_LEN, 0);
                Some(b)
            }
        }
    }
}

// Independent exact-integer reference for the compact radix conversion.
fn reference(bytes: &[u8; ENCODED_LEN]) -> Vec<u8> {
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
        let raw = super::decode(&b);
        assert_eq!(Format::Standard.decode(&b), raw);
        assert_eq!(Format::Compact.decode(&b).as_slice(), reference(&b));
        let mut other = rng.clone();
        assert_eq!(
            Format::Standard.attempt(&raw, &mut other).unwrap(),
            super::encode(&raw, &mut rng)
        );
        if let Some(encoded) = Format::Compact.attempt(&raw, &mut rng) {
            accepted += 1;
            let encoded = encoded.try_into().unwrap();
            assert_eq!(reference(&encoded), raw);
            assert_eq!(Format::Compact.decode(&encoded), raw);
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
            assert_eq!(Format::Compact.decode(&b).as_slice(), reference(&b));
        }
    }
}
