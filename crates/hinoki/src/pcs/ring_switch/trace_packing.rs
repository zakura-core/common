//! Trace packing with additive Hilbert 90 masks.
//!
//! This is the linear-commitment reduction of Frigo and shelat,
//! <https://eprint.iacr.org/2026/2770>, Figure 2, with all 128 trace seeds
//! stored explicitly. The inputs to the final opening include the sumcheck
//! mask and the trace masks under the original witness commitment.

use crate::LazyLock;
use alloc::{vec, vec::Vec};

use super::super::{BitLinearMap, Exchange, F, PACKING_LOG, dot};
use crate::multicore::prelude::*;

const LANES: usize = 1 << PACKING_LOG;
pub(in crate::pcs) const MASK_WORDS: usize = LANES + 2;

static BASIS: LazyLock<TraceBasis> = LazyLock::new(TraceBasis::new);

struct TraceBasis {
    trace: u128,
    dual: [F; LANES],
}

impl TraceBasis {
    fn new() -> Self {
        let mut trace = 0;
        for i in 0..LANES {
            let mut power = F::from_bits(1 << i);
            let mut sum = power;
            for _ in 1..LANES {
                power *= power;
                sum += power;
            }
            // Any other value would set stray bits in the trace mask. This
            // runs once, when the basis is first used.
            assert!(sum == F::ZERO || sum == F::ONE, "trace outside GF(2)");
            trace |= sum.bits() << i;
        }
        let basis = core::array::from_fn::<_, LANES, _>(|i| F::from_bits(1 << i));
        let mut gram = basis.map(|left| {
            basis.iter().enumerate().fold(0, |row, (i, &right)| {
                let bit = (trace & (left * right).bits()).count_ones() & 1;
                row | (u128::from(bit) << i)
            })
        });
        let mut inverse = basis.map(F::bits);
        for i in 0..LANES {
            let pivot = (i..LANES)
                .find(|&row| gram[row] >> i & 1 != 0)
                .expect("nondegenerate trace pairing");
            gram.swap(i, pivot);
            inverse.swap(i, pivot);
            for row in 0..LANES {
                if row != i && gram[row] >> i & 1 != 0 {
                    gram[row] ^= gram[i];
                    inverse[row] ^= inverse[i];
                }
            }
        }
        // The trace Gram matrix is symmetric, as is its inverse.
        Self {
            trace,
            dual: inverse.map(F::from_bits),
        }
    }

    fn trace_zero(&self, word: F) -> bool {
        (word.bits() & self.trace).count_ones() & 1 == 0
    }
}

/// The claim is a tensor-weighted sum of the witness bits plus an ordinary
/// field-linear form in the auxiliary sumcheck masks.
pub(super) struct Claim<'a> {
    pub(super) target: F,
    pub(super) word_weights: &'a [F],
    pub(super) lane_weights: &'a [F; LANES],
    pub(super) sumcheck_weights: &'a [F],
}

/// `D[m] = sum_j bit_m(lane_weights[j]) * dual[j]`.
fn bit_dual_transposed(lane_weights: &[F; LANES], dual: &[F; LANES]) -> [F; LANES] {
    let mut d = [F::ZERO; LANES];
    for (&w, &basis_dual) in lane_weights.iter().zip(dual) {
        let mut bits = w.bits();
        while bits != 0 {
            d[bits.trailing_zeros() as usize] += basis_dual;
            bits &= bits - 1;
        }
    }
    d
}

/// Evaluate `sum_k bit_k(word) * coeffs[k]` for a single word without building a 64 KiB table.
fn bit_linear_single(coeffs: &[F], word: F) -> F {
    let mut acc = F::ZERO;
    let mut bits = word.bits();
    while bits != 0 {
        acc += coeffs[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    acc
}

/// Compute `packed_map[i] = sum_j dual[j] * B(X^i * lane_weights[j])` via the
/// Hankel identity `packed_map[i] = dot(B_ext[i..i+128], D)` where
/// `B_ext[s] = B(X^s mod (X^128 + X^7 + X^2 + X + 1))`.
fn packed_map_hankel(gamma: &[F], lane_weights: &[F; LANES], dual: &[F; LANES]) -> Vec<F> {
    let mut b_ext = [F::ZERO; 2 * LANES - 1];
    b_ext[..LANES].copy_from_slice(gamma);
    for s in LANES..2 * LANES - 1 {
        b_ext[s] = b_ext[s - 128] + b_ext[s - 127] + b_ext[s - 126] + b_ext[s - 121];
    }
    let d = bit_dual_transposed(lane_weights, dual);
    (0..LANES).map(|i| dot(&b_ext[i..i + LANES], &d)).collect()
}

/// Prover dual of `packed_map_hankel`: accumulate
/// `values[k] += sum_{i,j} bit_k(X^i * lane_weights[j]) * dual[j] * slices[i]`
/// as a length-128 convolution followed by polynomial reduction mod `X^128 + X^7 + X^2 + X + 1`.
fn prover_slice_values_hankel(
    slices: &[F; LANES],
    lane_weights: &[F; LANES],
    dual: &[F; LANES],
    values: &mut [F; LANES],
) {
    let d = bit_dual_transposed(lane_weights, dual);
    let d_rev: [F; LANES] = core::array::from_fn(|k| d[LANES - 1 - k]);
    let mut conv = [F::ZERO; 2 * LANES - 1];
    for (s, dst) in conv.iter_mut().enumerate() {
        let i_lo = s.saturating_sub(LANES - 1);
        let i_hi = s.min(LANES - 1) + 1;
        let len = i_hi - i_lo;
        let d_start = (LANES - 1) - (s - i_lo);
        *dst = dot(&slices[i_lo..i_hi], &d_rev[d_start..d_start + len]);
    }
    for s in (LANES..2 * LANES - 1).rev() {
        let c = conv[s];
        conv[s - 128] += c;
        conv[s - 127] += c;
        conv[s - 126] += c;
        conv[s - 121] += c;
    }
    for (v, &c) in values.iter_mut().zip(&conv[..LANES]) {
        *v += c;
    }
}

pub(super) fn reduce(
    exchange: &mut Exchange<'_>,
    claim: Claim<'_>,
    prover: Option<(&[F; LANES], &[F])>,
) -> Option<(Vec<F>, F)> {
    let basis = &*BASIS;
    let rho = F::from_bits(1 << basis.trace.trailing_zeros());
    let prover = prover.map(|(slices, masks)| {
        let (sumcheck, trace) = masks.split_at(claim.sumcheck_weights.len());
        let (seeds, blind) = trace.split_at(LANES);
        let mask_eval = dot(sumcheck, claim.sumcheck_weights);
        let mut values = core::array::from_fn::<_, LANES, _>(|i| {
            let seed = seeds[i];
            let bit = claim.target.bits() >> i & 1;
            let sq = if crate::binary_field::opt_f_enabled() {
                seed.square()
            } else {
                seed * seed
            };
            sq + seed
                + basis.dual[i] * mask_eval
                + F::from_bits(rho.bits() & 0u128.wrapping_sub(bit))
        });

        // Q_{word,k} is a bit-linear map of the word weight. Evaluate it
        // against the existing tensor slices locally. None of those slices
        // are sent to the verifier.
        if cfg!(feature = "experimental-circuit") || crate::binary_field::opt_f_enabled() {
            prover_slice_values_hankel(slices, claim.lane_weights, &basis.dual, &mut values);
        } else {
            for (i, &slice) in slices.iter().enumerate() {
                let beta = F::from_bits(1 << i);
                for (&weight, &dual) in claim.lane_weights.iter().zip(&basis.dual) {
                    let contribution = dual * slice;
                    let mut coordinates = (beta * weight).bits();
                    while coordinates != 0 {
                        values[coordinates.trailing_zeros() as usize] += contribution;
                        coordinates &= coordinates - 1;
                    }
                }
            }
        }
        (values, seeds, blind[0])
    });
    let mut values = [F::ZERO; LANES];
    for (i, value) in values.iter_mut().enumerate() {
        *value = exchange.field(|| prover.as_ref().unwrap().0[i])?;
        if !basis.trace_zero(*value) {
            return None;
        }
    }

    let delta = exchange.challenge(LANES)?;
    let gamma: Vec<_> = if crate::binary_field::opt_f_enabled() {
        let mut g = vec![F::ZERO; delta.len()];
        crate::binary_field::square_slice(&delta, &mut g);
        g
    } else {
        delta.iter().map(|&d| d * d).collect()
    };
    let a = exchange.field(|| {
        let (_, seeds, blind) = prover.as_ref().unwrap();
        *blind + dot(seeds, &delta)
    })?;
    let eta = exchange.scalar()?;

    // Batch both linear checks after A has been absorbed. Squaring A
    // cancels the quadratic seed terms without an extra product proof.
    let a_sq = if crate::binary_field::opt_f_enabled() {
        a.square()
    } else {
        a * a
    };
    let (target, packed_map) = if cfg!(feature = "experimental-circuit")
        || crate::binary_field::opt_f_enabled()
    {
        let target =
            dot(&gamma, &values) + rho * bit_linear_single(&gamma, claim.target) + a_sq + eta * a;
        let packed_map = packed_map_hankel(&gamma, claim.lane_weights, &basis.dual);
        (target, packed_map)
    } else {
        let batch = BitLinearMap::new(&gamma);
        let target =
            dot(&gamma, &values) + rho * batch.at(0, &claim.target.to_bytes()) + a_sq + eta * a;
        let packed_map = (0..LANES)
            .map(|i| {
                let beta = F::from_bits(1 << i);
                claim
                    .lane_weights
                    .iter()
                    .zip(&basis.dual)
                    .fold(F::ZERO, |sum, (&weight, &dual)| {
                        sum + dual * batch.at(0, &(beta * weight).to_bytes())
                    })
            })
            .collect::<Vec<_>>();
        (target, packed_map)
    };
    let packed_map = BitLinearMap::new(&packed_map);
    let mask_multiplier = dot(&basis.dual, &gamma);
    let weights = if crate::binary_field::opt_f_enabled() {
        let word_len = claim.word_weights.len();
        let sumcheck_len = claim.sumcheck_weights.len();
        let mut weights = vec![F::ZERO; word_len + sumcheck_len + LANES + 2];
        packed_map.apply_into(claim.word_weights, &mut weights[..word_len]);
        crate::binary_field::mul_scalar_into(
            claim.sumcheck_weights,
            &mut weights[word_len..word_len + sumcheck_len],
            mask_multiplier,
        );
        let tail = &mut weights[word_len + sumcheck_len..];
        for (dst, (&d, &g)) in tail[..LANES].iter_mut().zip(delta.iter().zip(&gamma)) {
            *dst = g + eta * d;
        }
        tail[LANES] = eta;
        tail[LANES + 1] = F::ONE;
        weights
    } else {
        let mut weights = claim
            .word_weights
            .into_par_iter()
            .map(|word| packed_map.at(0, &word.to_bytes()))
            .collect::<Vec<_>>();
        weights.reserve_exact(claim.sumcheck_weights.len() + LANES + 2);
        weights.extend(claim.sumcheck_weights.iter().map(|&w| w * mask_multiplier));
        weights.extend(delta.iter().zip(&gamma).map(|(&d, &g)| g + eta * d));
        weights.extend([eta, F::ONE]);
        weights
    };
    Some((weights, target))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_dual_extracts_each_coordinate() {
        for i in 0..LANES {
            for (j, &dual) in BASIS.dual.iter().enumerate() {
                assert_eq!(BASIS.trace_zero(F::from_bits(1 << i) * dual), i != j);
            }
        }
    }

    #[test]
    fn hankel_packed_map_and_prover_values_match_direct_reference() {
        let basis = &*BASIS;
        let gamma: Vec<F> = (0..LANES)
            .map(|i| {
                F::from_bits(
                    (i as u128 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15_0123_4567_89ab_cdef),
                )
            })
            .collect();
        let lane_weights: [F; LANES] = std::array::from_fn(|i| {
            F::from_bits((i as u128 + 13).wrapping_mul(0xfedc_ba98_7654_3210_1122_3344_5566_7789))
        });
        let slices: [F; LANES] = std::array::from_fn(|i| {
            F::from_bits((i as u128 + 29).wrapping_mul(0x0102_0304_0506_0708_090a_0b0c_0d0e_0f11))
        });
        let target = F::from_bits(0xdead_beef_cafe_babe_1357_2468_9ace_bdf1);

        let batch = BitLinearMap::new(&gamma);
        assert_eq!(
            bit_linear_single(&gamma, target),
            batch.at(0, &target.to_bytes())
        );

        let expected_map: Vec<F> = (0..LANES)
            .map(|i| {
                let beta = F::from_bits(1 << i);
                lane_weights
                    .iter()
                    .zip(&basis.dual)
                    .fold(F::ZERO, |sum, (&weight, &dual)| {
                        sum + dual * batch.at(0, &(beta * weight).to_bytes())
                    })
            })
            .collect();
        assert_eq!(
            packed_map_hankel(&gamma, &lane_weights, &basis.dual),
            expected_map
        );

        let mut expected_values = [F::ZERO; LANES];
        for (i, &slice) in slices.iter().enumerate() {
            let beta = F::from_bits(1 << i);
            for (&weight, &dual) in lane_weights.iter().zip(&basis.dual) {
                let contribution = dual * slice;
                let mut coordinates = (beta * weight).bits();
                while coordinates != 0 {
                    expected_values[coordinates.trailing_zeros() as usize] += contribution;
                    coordinates &= coordinates - 1;
                }
            }
        }
        let mut actual_values = [F::ZERO; LANES];
        prover_slice_values_hankel(&slices, &lane_weights, &basis.dual, &mut actual_values);
        assert_eq!(actual_values, expected_values);
    }
}
