//! Apply a binary linear map to 32 field elements at once using eight-bit
//! matrix products. Their basis is the same one used by the lookup tables.

use super::F;
use alloc::vec::Vec;
use core::arch::x86_64::*;

const BYTES: usize = size_of::<u128>();
const BITS: usize = u128::BITS as usize;
const LANES: usize = 2 * BYTES;

struct Matrices([[i64; BYTES]; BYTES]);

impl Matrices {
    fn new(map: &[F; BITS]) -> Self {
        let basis: [[[u8; BYTES]; 8]; BYTES] =
            core::array::from_fn(|i| core::array::from_fn(|bit| map[i * 8 + bit].to_bytes()));
        Self(core::array::from_fn(|output| {
            core::array::from_fn(|input| {
                let columns = &basis[input];
                // GFNI reads the lowest output bit's row from the high byte.
                let mut matrix = 0u64;
                for output_bit in 0..8 {
                    for (input_bit, column) in columns.iter().enumerate() {
                        let bit = u64::from((column[output] >> output_bit) & 1);
                        matrix |= bit << (8 * (7 - output_bit) + input_bit);
                    }
                }
                matrix as i64
            })
        }))
    }
}

#[allow(unsafe_code)]
pub(super) fn apply(map: &[F; BITS], input: &[F]) -> Vec<F> {
    let matrices = Matrices::new(map);
    let (batches, tail) = input.as_chunks::<LANES>();
    let mut out = Vec::with_capacity(input.len());
    // SAFETY: This module is compiled only with AVX2 and GFNI enabled.
    unsafe {
        for batch in batches {
            let rows = core::array::from_fn(|i| {
                let low = batch[i].bits();
                let high = batch[i + BYTES].bits();
                _mm256_set_epi64x(
                    (high >> 64) as i64,
                    high as i64,
                    (low >> 64) as i64,
                    low as i64,
                )
            });
            let columns = transpose(rows);
            let mapped = matrices.0.map(|row| {
                let mut sum = _mm256_setzero_si256();
                for (&value, matrix) in columns.iter().zip(row) {
                    let part =
                        _mm256_gf2p8affine_epi64_epi8::<0>(value, _mm256_set1_epi64x(matrix));
                    sum = _mm256_xor_si256(sum, part);
                }
                sum
            });
            let values = transpose(mapped);
            let mut first = [F::ZERO; BYTES];
            let mut second = [F::ZERO; BYTES];
            for ((low, high), &value) in first.iter_mut().zip(&mut second).zip(&values) {
                let low_lane = _mm256_castsi256_si128(value);
                let high_lane = _mm256_extracti128_si256::<1>(value);
                let bits = |lane| {
                    u128::from(_mm_cvtsi128_si64(lane) as u64)
                        | (u128::from(_mm_extract_epi64::<1>(lane) as u64) << 64)
                };
                *low = F::from_bits(bits(low_lane));
                *high = F::from_bits(bits(high_lane));
            }
            out.extend(first);
            out.extend(second);
        }
    }
    out.extend(tail.iter().map(|word| {
        let mut bits = word.bits();
        let mut sum = F::ZERO;
        while bits != 0 {
            sum += map[bits.trailing_zeros() as usize];
            bits &= bits - 1;
        }
        sum
    }));
    out
}

/// Transpose two independent 16 by 16 byte matrices, one per 128-bit lane.
#[allow(unsafe_code)]
#[inline]
unsafe fn transpose(mut rows: [__m256i; BYTES]) -> [__m256i; BYTES] {
    // SAFETY: The caller is compiled with AVX2 enabled.
    unsafe {
        let mut interleave = |stride, low: unsafe fn(_, _) -> _, high: unsafe fn(_, _) -> _| {
            let source = rows;
            for base in (0..BYTES).step_by(2 * stride) {
                for i in 0..stride {
                    let a = source[base + i];
                    let b = source[base + stride + i];
                    rows[base + 2 * i] = low(a, b);
                    rows[base + 2 * i + 1] = high(a, b);
                }
            }
        };
        interleave(1, _mm256_unpacklo_epi8, _mm256_unpackhi_epi8);
        interleave(2, _mm256_unpacklo_epi16, _mm256_unpackhi_epi16);
        interleave(4, _mm256_unpacklo_epi32, _mm256_unpackhi_epi32);
        interleave(8, _mm256_unpacklo_epi64, _mm256_unpackhi_epi64);
    }
    rows
}

#[test]
fn matches_lookup_tables_at_each_basis_bit_and_across_batches() {
    use super::BitLinearMap;

    let mut sample = 0x8319_74e5_e71c_c2f1_u128;
    let mut next = || {
        sample ^= sample << 11;
        sample ^= sample >> 53;
        sample ^= sample << 11;
        F::from_bits(sample)
    };
    let coefficients = core::array::from_fn(|_| next());
    let map = BitLinearMap::new(&coefficients);
    let inputs: Vec<_> = (0..BITS)
        .map(|bit| F::from_bits(1 << bit))
        .chain((0..BITS + 1).map(|_| next()))
        .collect();
    let values = apply(&coefficients, &inputs);
    assert_eq!(&values[..BITS], &coefficients);
    for (&word, &value) in inputs.iter().zip(&values) {
        assert_eq!(map.at(0, &word.to_bytes()), value);
    }
}
