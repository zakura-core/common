//! Advance four prime residues using word-sized comparison thresholds.

#![allow(unsafe_code)]

use core::arch::x86_64::*;

use super::residue_thresholds;

pub(super) const WIDTH: usize = 4;

#[derive(Clone, Copy)]
pub(super) struct Step {
    modulus: __m256i,
    correction: __m256i,
    first: [__m256i; 2],
    second: [__m256i; 2],
}

impl Step {
    pub(super) fn new(q: u64, qp: u64) -> Self {
        let [[a, b], [c, d]] = residue_thresholds(q, qp);
        let sign = 1u64 << (u64::BITS - 1);
        // SAFETY: this module is compiled only when AVX2 is enabled.
        unsafe {
            Self {
                modulus: _mm256_set1_epi64x(q as i64),
                correction: _mm256_set1_epi64x(qp as i64),
                first: [a, c].map(|threshold| _mm256_set1_epi64x((threshold ^ sign) as i64)),
                second: [b, d].map(|threshold| _mm256_set1_epi64x((threshold ^ sign) as i64)),
            }
        }
    }

    /// Return the index of the correction factor for each new residue.
    #[inline]
    pub(super) fn advance(
        &self,
        residues: &mut [u64; WIDTH],
        flags: &[u64; WIDTH],
        bit: usize,
    ) -> [u64; WIDTH] {
        // SAFETY: this module is compiled only when AVX2 is enabled.
        // The unaligned loads and stores cover the complete arrays.
        unsafe {
            let zero = _mm256_setzero_si256();
            let one = _mm256_set1_epi64x(1);
            let sign = _mm256_set1_epi64x(i64::MIN);
            let r = _mm256_loadu_si256(residues.as_ptr().cast());
            let flags = _mm256_loadu_si256(flags.as_ptr().cast());
            let sub = _mm256_and_si256(
                _mm256_srlv_epi64(flags, _mm256_set1_epi64x(bit as i64)),
                one,
            );
            let mask = _mm256_sub_epi64(zero, sub);
            let first = _mm256_blendv_epi8(self.first[0], self.first[1], mask);
            let second = _mm256_blendv_epi8(self.second[0], self.second[1], mask);
            let signed = _mm256_xor_si256(r, sign);
            let below_first = _mm256_cmpgt_epi64(first, signed);
            let below_second = _mm256_cmpgt_epi64(second, signed);
            let removed = _mm256_add_epi64(
                _mm256_andnot_si256(below_first, self.modulus),
                _mm256_andnot_si256(below_second, self.modulus),
            );
            let uncorrected = _mm256_add_epi64(
                _mm256_add_epi64(r, r),
                _mm256_and_si256(mask, self.correction),
            );
            let next = _mm256_sub_epi64(uncorrected, removed);
            _mm256_storeu_si256(residues.as_mut_ptr().cast(), next);

            let quotient = _mm256_add_epi64(
                _mm256_set1_epi64x(2),
                _mm256_add_epi64(below_first, below_second),
            );
            let three_sub = _mm256_add_epi64(sub, _mm256_slli_epi64::<1>(sub));
            let indices = _mm256_add_epi64(three_sub, quotient);
            let mut out = [0; WIDTH];
            _mm256_storeu_si256(out.as_mut_ptr().cast(), indices);
            out
        }
    }
}

#[cfg(test)]
#[test]
fn avx2_residue_step_matches_scalar() {
    use super::step_residue_mod_q;

    let mut state = 0x7d57_75c7_5790_a7a3u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for (q, qp) in (0..4096).map(|_| {
        let q = next() | (1 << 63);
        (q, next() % q)
    }) {
        let tests = residue_thresholds(q, qp);
        let step = Step::new(q, qp);
        for bit in [0, 17, 63] {
            let mut residues = [tests[0][0] - 1, tests[0][0], tests[1][1] - 1, tests[1][1]];
            let flags = [0, 0, 1 << bit, 1 << bit];
            let expected = core::array::from_fn::<_, WIDTH, _>(|i| {
                let sub = (flags[i] >> bit) as usize;
                let (r, times) = step_residue_mod_q(residues[i], sub, q, qp, tests[sub]);
                (r, (3 * sub + times) as u64)
            });
            let indices = step.advance(&mut residues, &flags, bit);
            assert_eq!(residues, expected.map(|(r, _)| r));
            assert_eq!(indices, expected.map(|(_, i)| i));
        }
    }
}
