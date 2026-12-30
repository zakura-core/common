//! Trace packing with additive Hilbert 90 masks.
//!
//! This is the linear-commitment reduction of Frigo and shelat,
//! <https://eprint.iacr.org/2026/2770>, Figure 2, with all 128 trace seeds
//! stored explicitly. The inputs to the final opening include the sumcheck
//! mask and the trace masks under the original witness commitment.

use crate::LazyLock;
use alloc::{vec, vec::Vec};

use super::super::{BitLinearMap, Exchange, F, PACKING_LOG, dot};
use super::{PackedPoint, PackedWeights};
use crate::binary_field::ProductSum;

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
    pub(super) point: PackedPoint,
    pub(super) lane_weights: &'a [F; LANES],
    pub(super) sumcheck_weights: &'a [F],
}

pub(super) fn reduce(
    exchange: &mut Exchange<'_>,
    claim: Claim<'_>,
    prover: Option<(&[F; LANES], &[F])>,
) -> Option<(PackedWeights, F)> {
    let basis = &*BASIS;
    let rho = F::from_bits(1 << basis.trace.trailing_zeros());
    let prover = prover.map(|(slices, masks)| {
        let (sumcheck, trace) = masks.split_at(claim.sumcheck_weights.len());
        let (seeds, blind) = trace.split_at(LANES);
        let mask_eval = dot(sumcheck, claim.sumcheck_weights);
        let mut values = core::array::from_fn::<_, LANES, _>(|i| {
            let seed = seeds[i];
            let bit = claim.target.bits() >> i & 1;
            seed.square()
                + seed
                + basis.dual[i] * mask_eval
                + F::from_bits(rho.bits() & 0u128.wrapping_sub(bit))
        });

        // Q_{word,k} is a bit-linear map of the word weight. Evaluate it
        // against the existing tensor slices locally. None of those slices
        // are sent to the verifier.
        accumulate_shifted(&mut values, claim.lane_weights, &basis.dual, slices);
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
    let mut gamma = vec![F::ZERO; delta.len()];
    crate::binary_field::square_slice(&delta, &mut gamma);
    let a = exchange.field(|| {
        let (_, seeds, blind) = prover.as_ref().unwrap();
        *blind + dot(seeds, &delta)
    })?;
    let eta = exchange.scalar()?;

    // Batch both linear checks after A has been absorbed. Squaring A
    // cancels the quadratic seed terms without an extra product proof.
    let batch = BitLinearMap::new(&gamma);
    let target =
        dot(&gamma, &values) + rho * batch.at(0, &claim.target.to_bytes()) + a.square() + eta * a;
    let mut sums: Vec<ProductSum> = (0..LANES).map(|_| ProductSum::default()).collect();
    for (&weight, &dual) in claim.lane_weights.iter().zip(&basis.dual) {
        let mut cur = weight;
        for dst in &mut sums {
            dst.add(dual, batch.at(0, &cur.to_bytes()));
            cur = cur.mul_by_x();
        }
    }
    let packed_map: Vec<F> = sums.into_iter().map(ProductSum::sum).collect();
    let mask_multiplier = dot(&basis.dual, &gamma);
    let mut masks = vec![F::ZERO; claim.sumcheck_weights.len()];
    crate::binary_field::mul_scalar_into(claim.sumcheck_weights, &mut masks, mask_multiplier);
    masks.extend(delta.iter().zip(&gamma).map(|(&d, &g)| g + eta * d));
    masks.extend([eta, F::ONE]);
    Some((
        PackedWeights::new(
            claim.point,
            packed_map,
            masks,
            crate::multicore::current_num_threads() > 1,
        ),
        target,
    ))
}

/// Add the slice contributions with one rolling row of shifted weights.
// Keep the prover's row out of the verifier's frame.
#[inline(never)]
fn accumulate_shifted(
    values: &mut [F; LANES],
    lane_weights: &[F; LANES],
    dual: &[F; LANES],
    slices: &[F; LANES],
) {
    // Accumulate contributions by byte of the 128-bit shifted weight into
    // 16 byte-indexed tables (64 KiB, matching `BitLinearMap`), replacing
    // ~1M branchy per-bit loops with 262K branchless XORs.
    let mut shifted = *lane_weights;
    let mut contribs = [F::ZERO; LANES];
    let mut buckets = vec![[F::ZERO; 256]; LANES / 8];
    for &slice in slices {
        crate::binary_field::mul_scalar_into(dual, &mut contribs, slice);
        for (weight, &contribution) in shifted.iter_mut().zip(&contribs) {
            let bits = weight.bits();
            let lo = bits as u64;
            let hi = (bits >> 64) as u64;
            buckets[0][(lo & 0xff) as usize] += contribution;
            buckets[1][((lo >> 8) & 0xff) as usize] += contribution;
            buckets[2][((lo >> 16) & 0xff) as usize] += contribution;
            buckets[3][((lo >> 24) & 0xff) as usize] += contribution;
            buckets[4][((lo >> 32) & 0xff) as usize] += contribution;
            buckets[5][((lo >> 40) & 0xff) as usize] += contribution;
            buckets[6][((lo >> 48) & 0xff) as usize] += contribution;
            buckets[7][(lo >> 56) as usize] += contribution;
            buckets[8][(hi & 0xff) as usize] += contribution;
            buckets[9][((hi >> 8) & 0xff) as usize] += contribution;
            buckets[10][((hi >> 16) & 0xff) as usize] += contribution;
            buckets[11][((hi >> 24) & 0xff) as usize] += contribution;
            buckets[12][((hi >> 32) & 0xff) as usize] += contribution;
            buckets[13][((hi >> 40) & 0xff) as usize] += contribution;
            buckets[14][((hi >> 48) & 0xff) as usize] += contribution;
            buckets[15][(hi >> 56) as usize] += contribution;
            *weight = weight.mul_by_x();
        }
    }
    for (byte_idx, table) in buckets.iter().enumerate() {
        let base = byte_idx * 8;
        for (pattern, &sum) in table.iter().enumerate().skip(1) {
            let mut bits = pattern;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                values[base + bit] += sum;
                bits &= bits - 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shifted_row_matches_direct_polynomial_products() {
        let weights = core::array::from_fn(|i| {
            let bit = 1u128 << i;
            F::from_bits(bit | bit.rotate_left(17))
        });
        let slices = core::array::from_fn(|i| F::from_bits((i as u128).rotate_left(123)));
        let mut expected = [F::ONE; LANES];
        for (i, &slice) in slices.iter().enumerate() {
            let beta = F::from_bits(1 << i);
            for (&weight, &dual) in weights.iter().zip(&BASIS.dual) {
                let contribution = dual * slice;
                let coordinates = (beta * weight).bits();
                for (j, value) in expected.iter_mut().enumerate() {
                    if (coordinates >> j) & 1 != 0 {
                        *value += contribution;
                    }
                }
            }
        }
        let mut actual = [F::ONE; LANES];
        accumulate_shifted(&mut actual, &weights, &BASIS.dual, &slices);
        assert_eq!(actual, expected);
    }

    #[test]
    fn trace_dual_extracts_each_coordinate() {
        for i in 0..LANES {
            for (j, &dual) in BASIS.dual.iter().enumerate() {
                assert_eq!(BASIS.trace_zero(F::from_bits(1 << i) * dual), i != j);
            }
        }
    }
}
