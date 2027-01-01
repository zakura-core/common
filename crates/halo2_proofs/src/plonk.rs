//! This module provides an implementation of a variant of (Turbo)[PLONK][plonk]
//! that is designed specifically for the polynomial commitment scheme described
//! in the [Halo][halo] paper.
//!
//! [halo]: https://eprint.iacr.org/2019/1021
//! [plonk]: https://eprint.iacr.org/2019/953

#[cfg(feature = "std")]
use blake2b_simd::Params as Blake2bParams;
#[cfg(feature = "batch")]
use ff::WithSmallOrderMulGroup;
#[cfg(feature = "std")]
use group::ff::{Field, FromUniformBytes, PrimeField};

#[cfg(feature = "batch")]
use crate::PREPARED_INSTANCE_ROWS;
#[cfg(feature = "std")]
use crate::arithmetic::{CurveAffine, best_multiexp};
#[cfg(feature = "std")]
use crate::poly::{
    Coeff, EvaluationDomain, ExtendedLagrangeCoeff, LagrangeCoeff, PinnedEvaluationDomain,
    Polynomial, ProvingKeyTwiddles, commitment::Params,
};
#[cfg(feature = "std")]
use crate::transcript::{ChallengeScalar, EncodedChallenge, Transcript};

mod assigned;
mod circuit;
mod error;
#[cfg(feature = "std")]
mod evaluation;
#[cfg(feature = "std")]
mod evaluator_schedule;
#[cfg(feature = "std")]
mod keygen;
mod lookup;
pub(crate) mod permutation;
#[cfg(feature = "std")]
mod vanishing;
#[cfg(feature = "unstable-hinoki")]
mod witness;

#[cfg(feature = "std")]
mod prover;
#[cfg(feature = "std")]
mod synthesis_backend;
#[cfg(feature = "std")]
mod verifier;

#[cfg(feature = "unstable-hinoki")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-hinoki")))]
pub mod backend;

#[cfg(any(
    feature = "unstable-verifier-fingerprint",
    feature = "unstable-prover-fingerprint"
))]
pub mod fingerprints;

// Preserve the existing paths for downstream fixture exporters.
#[cfg(feature = "unstable-prover-fingerprint")]
pub use fingerprints::prover as prover_fingerprint;
#[cfg(feature = "unstable-verifier-fingerprint")]
pub use fingerprints::verifier as fingerprint;

pub use assigned::*;
pub use circuit::*;
pub use error::*;
#[cfg(feature = "std")]
pub use keygen::*;
#[cfg(feature = "std")]
pub use prover::*;
#[cfg(feature = "std")]
pub use verifier::*;

#[cfg(feature = "std")]
use std::{
    any::{Any as StdAny, TypeId},
    collections::HashMap,
    io,
    sync::Arc,
};

#[cfg(feature = "std")]
fn commit_instance<C: CurveAffine>(params: &Params<C>, instance: &[C::Scalar]) -> C::Curve {
    let mut commitment = C::Curve::from(params.w);
    commitment += best_multiexp::<C>(instance, &params.g_lagrange[..instance.len()]);
    commitment
}

#[cfg(feature = "std")]
/// Builds the prefix products of `numerators[i] / denominators[i]`.
///
/// The common nonzero-denominator path uses one field inversion. A zero
/// denominator causes one failed aggregate inversion and at most one
/// successful inversion of the nonempty prefix before the first zero.
fn prefix_products_of_fractions<F: Field>(
    mut numerators: Vec<F>,
    mut denominators: Vec<F>,
    fraction_rows: usize,
    initial: F,
) -> Vec<F> {
    prefix_products_of_fractions_in_place(
        &mut numerators,
        &mut denominators,
        fraction_rows,
        initial,
    );
    numerators
}

#[cfg(feature = "std")]
/// Builds the prefix products in the numerator buffer.
///
/// Entries after `fraction_rows` are left unchanged. The denominator buffer is
/// scratch space and may be modified.
fn prefix_products_of_fractions_in_place<F: Field>(
    numerators: &mut [F],
    denominators: &mut [F],
    fraction_rows: usize,
    initial: F,
) {
    prefix_products_of_fractions_in_place_inner::<F, false>(
        numerators,
        denominators,
        fraction_rows,
        initial,
    );
}

#[cfg(feature = "std")]
/// Builds prefix products when the total numerator and denominator products
/// are equal, including when both are zero.
///
/// This specialization is valid only when the caller structurally guarantees
/// that the numerator and denominator factors are the same multiset. It must
/// not be selected from an observed equality of their products.
fn prefix_products_of_equal_product_fractions_in_place<F: Field>(
    numerators: &mut [F],
    denominators: &mut [F],
    fraction_rows: usize,
) {
    prefix_products_of_fractions_in_place_inner::<F, true>(
        numerators,
        denominators,
        fraction_rows,
        F::ONE,
    );
}

#[cfg(feature = "std")]
fn prefix_products_of_fractions_in_place_inner<F: Field, const EQUAL_PRODUCTS: bool>(
    numerators: &mut [F],
    denominators: &mut [F],
    fraction_rows: usize,
    initial: F,
) {
    assert_eq!(numerators.len(), denominators.len());
    assert!(fraction_rows < numerators.len());

    if fraction_rows == 0 {
        numerators[0] = initial;
        return;
    }

    // Build numerator prefixes while the independent denominator product
    // chains are in flight. Starting at row one, store each denominator pair
    // as `[d_low * d_high, d_high]`; this is sufficient to process both rows
    // independently during the reverse walk below.
    let mut numerator_prefix = initial;
    let first_numerator = numerators[0];
    numerators[0] = numerator_prefix;
    numerator_prefix *= first_numerator;

    let mut denominator_even = denominators[0];
    let mut denominator_odd = None;
    let mut pair_count = 0;
    let mut low_row = 1;
    while low_row + 1 < fraction_rows {
        let high_row = low_row + 1;
        let low = denominators[low_row];
        let high = denominators[high_row];
        let pair = low * high;
        pair_count += 1;

        // These challenge-blinded denominators already enter the variable-time
        // inversion below. Retaining `low` when `high` is zero makes this
        // encoding recoverable without any backup allocation.
        if !high.is_zero_vartime() {
            denominators[low_row] = pair;
        }

        let low_numerator = numerators[low_row];
        numerators[low_row] = numerator_prefix;
        numerator_prefix *= low_numerator;
        let high_numerator = numerators[high_row];
        numerators[high_row] = numerator_prefix;
        numerator_prefix *= high_numerator;

        if !EQUAL_PRODUCTS {
            if let Some(denominator_odd) = denominator_odd.as_mut() {
                if pair_count % 2 == 0 {
                    denominator_even *= pair;
                } else {
                    *denominator_odd *= pair;
                }
            } else {
                denominator_odd = Some(pair);
            }
        }
        low_row += 2;
    }
    if low_row < fraction_rows {
        let numerator = numerators[low_row];
        numerators[low_row] = numerator_prefix;
        numerator_prefix *= numerator;

        if !EQUAL_PRODUCTS {
            if let Some(denominator_odd) = denominator_odd.as_mut() {
                if pair_count % 2 == 0 {
                    *denominator_odd *= denominators[low_row];
                } else {
                    denominator_even *= denominators[low_row];
                }
            } else {
                denominator_odd = Some(denominators[low_row]);
            }
        }
    }
    // Lookup fractions enter the equal-products route. Their numerator and
    // denominator factors are the same two multisets in different orders, so
    // the numerator prefix is also the denominator total. This remains true
    // when both products are zero; the existing fallback below then locates
    // the first zero denominator from the pair encoding.
    let denominator_product = if EQUAL_PRODUCTS {
        numerator_prefix
    } else {
        denominator_odd
            .map(|denominator_odd| denominator_even * denominator_odd)
            .unwrap_or(denominator_even)
    };

    if let Some(denominator_inverse) = Option::<F>::from(denominator_product.invert()) {
        if EQUAL_PRODUCTS {
            numerators[fraction_rows] = F::ONE;
        } else {
            numerators[fraction_rows] = numerator_prefix;
        }
        apply_denominator_prefixes::<F, EQUAL_PRODUCTS>(
            numerators,
            denominators,
            fraction_rows,
            denominator_inverse,
        );
    } else {
        // Find the first original zero while multiplying the encoded factors
        // strictly before it. If a high denominator is zero, its low partner
        // was deliberately retained rather than encoded as a pair product.
        let mut denominator_prefix = F::ONE;
        let mut first_zero = None;
        if denominators[0].is_zero_vartime() {
            first_zero = Some(0);
        } else {
            denominator_prefix = denominators[0];
            for pair_index in 0..pair_count {
                let low_row = 1 + 2 * pair_index;
                let high_row = low_row + 1;
                let low_or_pair = denominators[low_row];
                let high = denominators[high_row];
                if low_or_pair.is_zero_vartime() {
                    first_zero = Some(low_row);
                    break;
                }
                denominator_prefix *= low_or_pair;
                if high.is_zero_vartime() {
                    first_zero = Some(high_row);
                    break;
                }
            }
        }

        let remainder_row = 1 + 2 * pair_count;
        if first_zero.is_none() && remainder_row < fraction_rows {
            if denominators[remainder_row].is_zero_vartime() {
                first_zero = Some(remainder_row);
            } else {
                denominator_prefix *= denominators[remainder_row];
            }
        }

        let first_zero = first_zero.expect("a zero product has a zero factor");
        if first_zero > 0 {
            apply_denominator_prefixes::<F, false>(
                numerators,
                denominators,
                first_zero,
                denominator_prefix.invert().unwrap(),
            );
        }
        numerators[first_zero + 1..=fraction_rows].fill(F::ZERO);
    }
}

#[cfg(feature = "std")]
fn apply_denominator_prefixes<F: Field, const EQUAL_ENDPOINT: bool>(
    numerators: &mut [F],
    denominators: &[F],
    fraction_rows: usize,
    mut denominator_inverse: F,
) {
    debug_assert!(fraction_rows > 0);
    if !EQUAL_ENDPOINT {
        numerators[fraction_rows] *= denominator_inverse;
    }

    // Handle an unpaired final denominator before walking pairs backward.
    let pair_count = (fraction_rows - 1) / 2;
    let remainder_row = 1 + 2 * pair_count;
    if remainder_row < fraction_rows {
        denominator_inverse *= denominators[remainder_row];
        numerators[remainder_row] *= denominator_inverse;
    }

    for pair_index in (0..pair_count).rev() {
        let low_row = 1 + 2 * pair_index;
        let high_row = low_row + 1;
        let high_inverse = denominator_inverse * denominators[high_row];
        let next_inverse = denominator_inverse * denominators[low_row];
        numerators[high_row] *= high_inverse;
        numerators[low_row] *= next_inverse;
        denominator_inverse = next_inverse;
    }
}

#[cfg(test)]
mod prefix_products_of_fractions_tests {
    use super::{
        prefix_products_of_equal_product_fractions_in_place, prefix_products_of_fractions,
        prefix_products_of_fractions_in_place,
    };
    use group::ff::Field;
    use pasta_curves::Fp;

    const TEST_LCG_MULTIPLIER: u64 = 6_364_136_223_846_793_005;
    const TEST_LCG_INCREMENT: u64 = 1_442_695_040_888_963_407;
    const FULL_FRACTION_ROWS: usize = 2_042;

    fn pseudo_random_values(len: usize, mut state: u64) -> Vec<Fp> {
        (0..len)
            .map(|_| {
                state = state
                    .wrapping_mul(TEST_LCG_MULTIPLIER)
                    .wrapping_add(TEST_LCG_INCREMENT);
                Fp::from(state)
            })
            .collect()
    }

    fn reference_prefix_products(
        mut numerators: Vec<Fp>,
        mut denominators: Vec<Fp>,
        fraction_rows: usize,
        initial: Fp,
    ) -> Vec<Fp> {
        crate::arithmetic::batch_invert_multi(&mut denominators[..fraction_rows]);

        let mut state = initial;
        for (numerator, denominator_inverse) in numerators[..fraction_rows]
            .iter_mut()
            .zip(&denominators[..fraction_rows])
        {
            let ratio = *numerator * denominator_inverse;
            *numerator = state;
            state *= ratio;
        }
        numerators[fraction_rows] = state;
        numerators
    }

    fn assert_zero_denominators_match_reference(fraction_rows: usize, zero_rows: &[usize]) {
        let len = fraction_rows + 6;
        let numerators = pseudo_random_values(len, 0x3141_5926_5358_9793);
        let mut denominators = pseudo_random_values(len, 0x2718_2818_2845_9045);
        for row in zero_rows {
            denominators[*row] = Fp::ZERO;
        }
        let initial = Fp::from(42);

        let expected = reference_prefix_products(
            numerators.clone(),
            denominators.clone(),
            fraction_rows,
            initial,
        );
        let actual = prefix_products_of_fractions(numerators, denominators, fraction_rows, initial);

        assert_eq!(actual, expected, "zero rows: {zero_rows:?}");
    }

    #[test]
    fn matches_batch_inversion_for_random_nonzero_products() {
        for fraction_rows in [0, 1, 2, 31, 32, 33, FULL_FRACTION_ROWS] {
            let len = fraction_rows + 6;
            let numerators = pseudo_random_values(len, 0x1234_5678_9abc_def0);
            let mut denominators = pseudo_random_values(len, 0xfedc_ba98_7654_3210);
            for denominator in &mut denominators[..fraction_rows] {
                if bool::from(denominator.is_zero()) {
                    *denominator = Fp::ONE;
                }
            }
            let initial = Fp::from(0x0123_4567_89ab_cdef);

            let expected = reference_prefix_products(
                numerators.clone(),
                denominators.clone(),
                fraction_rows,
                initial,
            );
            let actual =
                prefix_products_of_fractions(numerators, denominators, fraction_rows, initial);

            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn equal_product_route_matches_permuted_factors_and_displaced_zeros() {
        for (fraction_rows, shift, zero_rows) in [
            (0, 0, &[][..]),
            (1, 0, &[]),
            (2, 1, &[]),
            (65, 17, &[0, 32, 64]),
            (FULL_FRACTION_ROWS, 713, &[1, 1_023, 2_041]),
        ] {
            let len = fraction_rows + 6;
            let mut numerators = pseudo_random_values(len, 0x1234_5678_9abc_def0);
            for numerator in &mut numerators[..fraction_rows] {
                if bool::from(numerator.is_zero()) {
                    *numerator = Fp::ONE;
                }
            }
            for &row in zero_rows {
                numerators[row] = Fp::ZERO;
            }
            let mut denominators = pseudo_random_values(len, 0xfedc_ba98_7654_3210);
            denominators[..fraction_rows].copy_from_slice(&numerators[..fraction_rows]);
            denominators[..fraction_rows].rotate_left(shift);

            let expected = reference_prefix_products(
                numerators.clone(),
                denominators.clone(),
                fraction_rows,
                Fp::ONE,
            );
            let mut actual = numerators;
            prefix_products_of_equal_product_fractions_in_place(
                &mut actual,
                &mut denominators,
                fraction_rows,
            );

            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn zero_denominators_match_zero_skipping_batch_inversion() {
        const FRACTION_ROWS: usize = 65;

        for row in 0..FRACTION_ROWS {
            assert_zero_denominators_match_reference(FRACTION_ROWS, &[row]);
        }

        // Exercise adjacent zeros and cases where the first zero is in the
        // low or high half of a pair.
        for zero_rows in [
            &[1, 2][..],
            &[1, 18, 33],
            &[2, 3],
            &[2, 17, 34],
            &[0, 17, 64],
        ] {
            assert_zero_denominators_match_reference(FRACTION_ROWS, zero_rows);
        }

        // An even number of fraction rows leaves the final denominator
        // unpaired.
        assert_zero_denominators_match_reference(FRACTION_ROWS + 1, &[FRACTION_ROWS]);
    }

    #[test]
    fn zero_denominator_bitmasks_match_zero_skipping_batch_inversion() {
        for fraction_rows in 0..=8 {
            for zero_mask in 0..(1_usize << fraction_rows) {
                let zero_rows = (0..fraction_rows)
                    .filter(|row| zero_mask & (1 << row) != 0)
                    .collect::<Vec<_>>();
                assert_zero_denominators_match_reference(fraction_rows, &zero_rows);
            }
        }
    }

    #[test]
    fn random_and_full_length_zero_patterns_match_the_reference() {
        let mut state = 0x6a09_e667_f3bc_c909_u64;
        let mut next = || {
            state = state
                .wrapping_mul(TEST_LCG_MULTIPLIER)
                .wrapping_add(TEST_LCG_INCREMENT);
            state
        };

        for _ in 0..32 {
            let fraction_rows = next() as usize % (FULL_FRACTION_ROWS + 1);
            let mut zero_rows = (0..4)
                .filter_map(|_| (fraction_rows > 0).then(|| next() as usize % fraction_rows))
                .collect::<Vec<_>>();
            zero_rows.sort_unstable();
            zero_rows.dedup();
            assert_zero_denominators_match_reference(fraction_rows, &zero_rows);
        }

        for zero_rows in [&[0][..], &[1], &[2], &[1_023, 1_500], &[2_040], &[2_041]] {
            assert_zero_denominators_match_reference(FULL_FRACTION_ROWS, zero_rows);
        }
    }

    #[test]
    fn zero_numerators_match_the_reference_prefix_chain() {
        let fraction_rows = 65;
        let mut numerators = pseudo_random_values(fraction_rows + 6, 0x0123_4567_89ab_cdef);
        let denominators = pseudo_random_values(fraction_rows + 6, 0xfedc_ba98_7654_3210);
        numerators[0] = Fp::ZERO;
        numerators[32] = Fp::ZERO;
        numerators[64] = Fp::ZERO;
        let initial = Fp::from(42);

        let expected = reference_prefix_products(
            numerators.clone(),
            denominators.clone(),
            fraction_rows,
            initial,
        );
        let actual = prefix_products_of_fractions(numerators, denominators, fraction_rows, initial);

        assert_eq!(actual, expected);
    }

    #[test]
    fn in_place_leaves_blinding_rows_untouched() {
        const DOMAIN_ROWS: usize = 2_048;
        const BLINDING_FACTORS: usize = 5;
        const FRACTION_ROWS: usize = DOMAIN_ROWS - (BLINDING_FACTORS + 1);

        let mut numerators = pseudo_random_values(DOMAIN_ROWS, 0xa5a5_a5a5_5a5a_5a5a);
        let mut denominators = pseudo_random_values(DOMAIN_ROWS, 0x5a5a_5a5a_a5a5_a5a5);
        denominators[DOMAIN_ROWS - 1] = Fp::ZERO;
        let numerator_tail = numerators[FRACTION_ROWS + 1..].to_vec();
        prefix_products_of_fractions_in_place(
            &mut numerators,
            &mut denominators,
            FRACTION_ROWS,
            Fp::ONE,
        );

        assert_eq!(&numerators[FRACTION_ROWS + 1..], &numerator_tail);
    }
}

#[cfg(feature = "std")]
/// Computes `base^(2^exponent)` using the public exponent directly.
fn pow_by_power_of_two<F: Field + 'static>(base: F, exponent: u32) -> F {
    if TypeId::of::<F>() == TypeId::of::<pasta_curves::Fp>() {
        let value = (&base as &dyn StdAny)
            .downcast_ref::<pasta_curves::Fp>()
            .expect("the field type was checked");
        let result = pasta_curves::arithmetic::square_fp_n(value, exponent);
        return *(&result as &dyn StdAny)
            .downcast_ref::<F>()
            .expect("the field type was checked");
    }
    if TypeId::of::<F>() == TypeId::of::<pasta_curves::Fq>() {
        let value = (&base as &dyn StdAny)
            .downcast_ref::<pasta_curves::Fq>()
            .expect("the field type was checked");
        let result = pasta_curves::arithmetic::square_fq_n(value, exponent);
        return *(&result as &dyn StdAny)
            .downcast_ref::<F>()
            .expect("the field type was checked");
    }

    let mut base = base;
    for _ in 0..exponent {
        base = base.square();
    }
    base
}

#[cfg(test)]
mod power_of_two_tests {
    use super::pow_by_power_of_two;
    use pasta_curves::{Fp, Fq};

    #[test]
    fn matches_repeated_field_squaring() {
        let fp = Fp::from(0x9e37_79b9_7f4a_7c15);
        let fq = Fq::from(0x0123_4567_89ab_cdef);

        for exponent in [0, 1, 2, 11, 64] {
            let expected_fp = (0..exponent).fold(fp, |value, _| value.square());
            let expected_fq = (0..exponent).fold(fq, |value, _| value.square());
            assert_eq!(pow_by_power_of_two(fp, exponent), expected_fp);
            assert_eq!(pow_by_power_of_two(fq, exponent), expected_fq);
        }
    }
}

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum VerifierExpressionOp {
    Constant(usize),
    Fixed(usize),
    Advice(usize),
    Instance(usize),
    Negated(usize),
    Sum(usize, usize),
    Product(usize, usize),
    Scaled(usize, usize),
    Selector,
}

// This plan is excluded from the pinned VK and transcript representative.
// Interning preserves every root's order and each operation's operand order;
// only identical pure field expressions share an evaluation slot.
#[cfg(feature = "std")]
struct VerifierExpressions<F> {
    operations: Vec<VerifierExpressionOp>,
    constants: Vec<F>,
    common: Vec<usize>,
    per_proof: Vec<usize>,
    roots: Vec<usize>,
}

#[cfg(feature = "std")]
impl<F> std::fmt::Debug for VerifierExpressions<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VerifierExpressions")
            .field("operations", &self.operations.len())
            .field("common", &self.common.len())
            .field("per_proof", &self.per_proof.len())
            .field("roots", &self.roots.len())
            .field("payload_bytes", &self.payload_bytes())
            .finish()
    }
}

#[cfg(feature = "std")]
impl<F> VerifierExpressions<F> {
    // Accounted vector payload, excluding object/allocator overhead and
    // transient compilation maps or per-verification field scratch space.
    fn payload_bytes(&self) -> usize {
        self.operations.capacity() * std::mem::size_of::<VerifierExpressionOp>()
            + self.constants.capacity() * std::mem::size_of::<F>()
            + (self.common.capacity() + self.per_proof.capacity() + self.roots.capacity())
                * std::mem::size_of::<usize>()
    }
}

#[cfg(feature = "std")]
impl<F: PrimeField> VerifierExpressions<F> {
    fn compile<'a>(expressions: impl IntoIterator<Item = &'a Expression<F>>) -> Self {
        struct Compiler<F: PrimeField> {
            plan: VerifierExpressions<F>,
            constants: HashMap<Vec<u8>, usize>,
            operations: HashMap<VerifierExpressionOp, usize>,
            common: Vec<bool>,
        }

        impl<F: PrimeField> Compiler<F> {
            fn constant(&mut self, scalar: F) -> usize {
                let repr = scalar.to_repr().as_ref().to_vec();
                *self.constants.entry(repr).or_insert_with(|| {
                    let index = self.plan.constants.len();
                    self.plan.constants.push(scalar);
                    index
                })
            }

            fn expression(&mut self, expression: &Expression<F>) -> usize {
                let (operation, common) = match expression {
                    Expression::Constant(scalar) => {
                        (VerifierExpressionOp::Constant(self.constant(*scalar)), true)
                    }
                    Expression::Fixed(query) => (VerifierExpressionOp::Fixed(query.index), true),
                    Expression::Advice(query) => (VerifierExpressionOp::Advice(query.index), false),
                    Expression::Instance(query) => {
                        (VerifierExpressionOp::Instance(query.index), false)
                    }
                    Expression::Negated(a) => {
                        let a = self.expression(a);
                        (VerifierExpressionOp::Negated(a), self.common[a])
                    }
                    Expression::Sum(a, b) | Expression::Product(a, b) => {
                        let left = self.expression(a);
                        let right = self.expression(b);
                        let operation = if matches!(expression, Expression::Sum(_, _)) {
                            VerifierExpressionOp::Sum(left, right)
                        } else {
                            VerifierExpressionOp::Product(left, right)
                        };
                        (operation, self.common[left] && self.common[right])
                    }
                    Expression::Scaled(a, scalar) => {
                        let a = self.expression(a);
                        let scalar = self.constant(*scalar);
                        (VerifierExpressionOp::Scaled(a, scalar), self.common[a])
                    }
                    // Valid VK construction removes virtual selectors. Keep
                    // the old evaluation-time panic for a malformed internal
                    // expression rather than changing it into a scalar.
                    Expression::Selector(_) => (VerifierExpressionOp::Selector, true),
                };
                *self.operations.entry(operation).or_insert_with(|| {
                    let index = self.plan.operations.len();
                    self.plan.operations.push(operation);
                    self.common.push(common);
                    index
                })
            }
        }

        let mut compiler = Compiler {
            plan: Self {
                operations: Vec::new(),
                constants: Vec::new(),
                common: Vec::new(),
                per_proof: Vec::new(),
                roots: Vec::new(),
            },
            constants: HashMap::new(),
            operations: HashMap::new(),
            common: Vec::new(),
        };
        for expression in expressions {
            let root = compiler.expression(expression);
            compiler.plan.roots.push(root);
        }
        for (index, common) in compiler.common.into_iter().enumerate() {
            if common {
                compiler.plan.common.push(index);
            } else {
                compiler.plan.per_proof.push(index);
            }
        }
        compiler.plan
    }

    fn operation(
        &self,
        index: usize,
        values: &[F],
        fixed: &[F],
        advice: &[F],
        instance: &[F],
    ) -> F {
        match self.operations[index] {
            VerifierExpressionOp::Constant(index) => self.constants[index],
            VerifierExpressionOp::Fixed(index) => fixed[index],
            VerifierExpressionOp::Advice(index) => advice[index],
            VerifierExpressionOp::Instance(index) => instance[index],
            VerifierExpressionOp::Negated(a) => -values[a],
            VerifierExpressionOp::Sum(a, b) => values[a] + values[b],
            VerifierExpressionOp::Product(a, b) => values[a] * values[b],
            VerifierExpressionOp::Scaled(a, scalar) => values[a] * self.constants[scalar],
            VerifierExpressionOp::Selector => {
                panic!("virtual selectors are removed during optimization")
            }
        }
    }

    fn common_values(&self, fixed: &[F]) -> Vec<F> {
        let mut values = vec![F::ZERO; self.operations.len()];
        for &index in &self.common {
            values[index] = self.operation(index, &values, fixed, &[], &[]);
        }
        values
    }

    /// Evaluates every circuit's gate roots, interpreting two circuits per
    /// pass so each operation is decoded once for both and their field
    /// multiplications are independent.
    fn evaluate_all(
        &self,
        common: &[F],
        fixed: &[F],
        advice: &[&[F]],
        instance: &[&[F]],
    ) -> Vec<Vec<F>> {
        assert_eq!(advice.len(), instance.len());
        let mut out = Vec::with_capacity(advice.len());
        let mut pair: Vec<[F; 2]> = Vec::new();
        let mut i = 0;
        while i + 1 < advice.len() {
            pair.clear();
            pair.extend(common.iter().map(|v| [*v, *v]));
            let (a0, a1, i0, i1) = (advice[i], advice[i + 1], instance[i], instance[i + 1]);
            for &index in &self.per_proof {
                let value = match self.operations[index] {
                    VerifierExpressionOp::Constant(c) => [self.constants[c]; 2],
                    VerifierExpressionOp::Fixed(f) => [fixed[f]; 2],
                    VerifierExpressionOp::Advice(a) => [a0[a], a1[a]],
                    VerifierExpressionOp::Instance(q) => [i0[q], i1[q]],
                    VerifierExpressionOp::Negated(a) => [-pair[a][0], -pair[a][1]],
                    VerifierExpressionOp::Sum(a, b) => {
                        [pair[a][0] + pair[b][0], pair[a][1] + pair[b][1]]
                    }
                    VerifierExpressionOp::Product(a, b) => {
                        [pair[a][0] * pair[b][0], pair[a][1] * pair[b][1]]
                    }
                    VerifierExpressionOp::Scaled(a, c) => {
                        let c = self.constants[c];
                        [pair[a][0] * c, pair[a][1] * c]
                    }
                    VerifierExpressionOp::Selector => {
                        panic!("virtual selectors are removed during optimization")
                    }
                };
                pair[index] = value;
            }
            out.push(self.roots.iter().map(|&root| pair[root][0]).collect());
            out.push(self.roots.iter().map(|&root| pair[root][1]).collect());
            i += 2;
        }
        if i < advice.len() {
            let mut values = common.to_vec();
            out.push(self.evaluate(&mut values, fixed, advice[i], instance[i]));
        }
        out
    }

    fn evaluate(&self, values: &mut [F], fixed: &[F], advice: &[F], instance: &[F]) -> Vec<F> {
        assert_eq!(values.len(), self.operations.len());
        for &index in &self.per_proof {
            values[index] = self.operation(index, values, fixed, advice, instance);
        }
        self.roots.iter().map(|&root| values[root]).collect()
    }
}

#[cfg(test)]
mod verifier_expression_tests {
    use super::{AdviceQuery, Expression, FixedQuery, InstanceQuery, VerifierExpressions};
    use crate::poly::Rotation;
    use ff::PrimeField;

    fn check<F: PrimeField>() {
        let fixed = Expression::Fixed(FixedQuery {
            index: 0,
            column_index: 0,
            rotation: Rotation::cur(),
        });
        let advice = Expression::Advice(AdviceQuery {
            index: 1,
            column_index: 0,
            rotation: Rotation::next(),
        });
        let instance = Expression::Instance(InstanceQuery {
            index: 2,
            column_index: 0,
            rotation: Rotation::prev(),
        });
        let common = fixed.clone() * (Expression::Constant(F::ONE) - fixed.clone());
        let dynamic = advice.clone() + instance.clone();
        let expressions = [
            common.clone() * dynamic.clone(),
            common.clone() * dynamic.clone(),
            -dynamic.clone(),
            dynamic.clone() * -F::from(7),
            Expression::Constant(F::ZERO),
            Expression::Constant(F::ONE),
            Expression::Constant(-F::ONE),
            common,
            dynamic * F::ZERO,
        ];
        let plan = VerifierExpressions::compile(&expressions);
        assert_eq!(plan.roots[0], plan.roots[1]);
        assert!(!plan.common.is_empty());
        assert!(!plan.per_proof.is_empty());

        for fixed_seed in 0_u64..8 {
            let fixed_evals = [F::from(fixed_seed).square()];
            let mut scratch = plan.common_values(&fixed_evals);
            for proof_seed in 0_u64..16 {
                let advice_evals = [F::ZERO, F::from(proof_seed + 3).square()];
                let instance_evals = [F::ZERO, F::ZERO, -F::from(proof_seed + 11).square()];
                let expected = expressions
                    .iter()
                    .map(|expression| {
                        expression.evaluate(
                            &|scalar| scalar,
                            &|_| panic!("no virtual selectors in the test expressions"),
                            &|query| fixed_evals[query.index],
                            &|query| advice_evals[query.index],
                            &|query| instance_evals[query.index],
                            &|a| -a,
                            &|a, b| a + b,
                            &|a, b| a * b,
                            &|a, scalar| a * scalar,
                        )
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    plan.evaluate(&mut scratch, &fixed_evals, &advice_evals, &instance_evals),
                    expected,
                );
            }

            // Paired evaluation matches one circuit at a time, for even and
            // odd circuit counts.
            let advice = (0_u64..5)
                .map(|seed| [F::from(seed + 5), F::from(seed + 3).square()])
                .collect::<Vec<_>>();
            let instance = (0_u64..5)
                .map(|seed| [F::ONE, F::ZERO, -F::from(seed + 11).square()])
                .collect::<Vec<_>>();
            let common = plan.common_values(&fixed_evals);
            for circuits in 0..=advice.len() {
                let advice = advice[..circuits]
                    .iter()
                    .map(|a| &a[..])
                    .collect::<Vec<_>>();
                let instance = instance[..circuits]
                    .iter()
                    .map(|i| &i[..])
                    .collect::<Vec<_>>();
                let expected = advice
                    .iter()
                    .zip(&instance)
                    .map(|(advice, instance)| {
                        plan.evaluate(&mut common.clone(), &fixed_evals, advice, instance)
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    plan.evaluate_all(&common, &fixed_evals, &advice, &instance),
                    expected,
                );
            }
        }

        let empty = VerifierExpressions::<F>::compile([]);
        assert_eq!(empty.payload_bytes(), 0);
        assert!(
            empty
                .evaluate(&mut empty.common_values(&[]), &[], &[], &[])
                .is_empty()
        );
    }

    #[test]
    fn compiled_gate_expressions_match_recursive_evaluation() {
        check::<crate::pasta::Fp>();
        check::<crate::pasta::Fq>();
    }
}

#[cfg(feature = "std")]
/// This is a verifying key which allows for the verification of proofs for a
/// particular circuit.
#[derive(Clone, Debug)]
pub struct VerifyingKey<C: CurveAffine> {
    domain: EvaluationDomain<C::Scalar>,
    fixed_commitments: Vec<C>,
    permutation: permutation::VerifyingKey<C>,
    cs: ConstraintSystem<C::Scalar>,
    /// Cached maximum degree of `cs` (which doesn't change after construction).
    cs_degree: usize,
    /// The representative of this `VerifyingKey` in transcripts.
    transcript_repr: C::Scalar,
    /// Shared pure-field gate schedule; not part of [`Self::pinned`].
    verifier_expressions: Arc<VerifierExpressions<C::Scalar>>,
    /// Where proofs' points are, learned by the batch verifier; shared by
    /// clones and not part of [`Self::pinned`].
    #[cfg(feature = "batch")]
    proof_point_layouts: Arc<ProofPointLayouts>,
}

/// The byte ranges of a proof's point runs, by the number of circuit instances
/// the proof covers.
///
/// A proof's sequence of point and scalar reads is fixed by the verifying key
/// and its circuit-instance count, so the runs recorded while one proof of
/// a shape is read completely hold for every proof of that shape, valid or
/// not (validity is decided later, by the batch's final check). The batch
/// verifier uses them to decode a proof's points together before reading it;
/// a wrong layout would only cost speed, since a point read at an offset that
/// was not decoded ahead decodes as usual.
#[cfg(feature = "batch")]
#[derive(Debug, Default)]
pub(crate) struct ProofPointLayouts(std::sync::Mutex<ProofPointLayoutCache>);

/// Fixed slots replaced in insertion order, so early shapes cannot pin the
/// cache for the verifying key's lifetime.
#[cfg(feature = "batch")]
#[derive(Debug)]
struct ProofPointLayoutCache {
    layouts: [Option<ProofPointLayout>; ProofPointLayouts::MAX_SHAPES],
    next: usize,
}

#[cfg(feature = "batch")]
#[derive(Debug)]
struct ProofPointLayout {
    circuits: usize,
    ranges: Arc<[std::ops::Range<usize>]>,
}

#[cfg(feature = "batch")]
impl Default for ProofPointLayoutCache {
    fn default() -> Self {
        Self {
            layouts: [const { None }; ProofPointLayouts::MAX_SHAPES],
            next: 0,
        }
    }
}

#[cfg(feature = "batch")]
impl<C: CurveAffine> VerifyingKey<C> {
    pub(crate) fn proof_point_layouts(&self) -> &ProofPointLayouts {
        &self.proof_point_layouts
    }
}

#[cfg(feature = "batch")]
impl ProofPointLayouts {
    /// At most this many shapes are kept; each has at most
    /// [`crate::MAX_CACHED_PROOF_POINT_RUNS`] runs. Orchard proofs differ only
    /// in their action count.
    const MAX_SHAPES: usize = 256;

    pub(crate) fn get(&self, circuits: usize) -> Option<Arc<[std::ops::Range<usize>]>> {
        let layouts = self
            .0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        layouts
            .layouts
            .iter()
            .flatten()
            .find(|layout| layout.circuits == circuits)
            .map(|layout| Arc::clone(&layout.ranges))
    }

    pub(crate) fn insert(&self, circuits: usize, ranges: Vec<std::ops::Range<usize>>) {
        if ranges.len() > crate::MAX_CACHED_PROOF_POINT_RUNS {
            return;
        }
        let mut layouts = self
            .0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if layouts
            .layouts
            .iter()
            .flatten()
            .any(|layout| layout.circuits == circuits)
        {
            return;
        }
        let next = layouts.next;
        layouts.layouts[next] = Some(ProofPointLayout {
            circuits,
            ranges: ranges.into(),
        });
        layouts.next = (next + 1) % Self::MAX_SHAPES;
    }
}

#[cfg(all(test, feature = "batch"))]
mod proof_point_layout_tests {
    use super::ProofPointLayouts;

    #[test]
    fn replacement_does_not_change_in_flight_layouts() {
        let layouts = ProofPointLayouts::default();
        layouts.insert(0, vec![0..32, 64..96]);
        let in_flight = layouts.get(0).unwrap();
        // Re-learning the same shape must neither replace it nor advance
        // the replacement cursor.
        layouts.insert(0, std::iter::once(32..64).collect());
        for shape in 1..ProofPointLayouts::MAX_SHAPES {
            layouts.insert(shape, std::iter::once(shape..shape + 1).collect());
        }
        assert_eq!(&*layouts.get(0).unwrap(), &[0..32, 64..96]);
        layouts.insert(
            ProofPointLayouts::MAX_SHAPES,
            std::iter::once(128..160).collect(),
        );
        assert!(layouts.get(0).is_none());
        assert_eq!(&*in_flight, &[0..32, 64..96]);
        let replacement = layouts.get(ProofPointLayouts::MAX_SHAPES).unwrap();
        assert_eq!(replacement.len(), 1);
        assert_eq!(replacement[0], 128..160);
        assert!(layouts.get(1).is_some());
    }

    #[test]
    fn oversized_layouts_do_not_displace_cached_shapes() {
        let layouts = ProofPointLayouts::default();
        let limit = crate::MAX_CACHED_PROOF_POINT_RUNS;
        let ranges = |len| (0..len).map(|i| i * 64..i * 64 + 32).collect();
        layouts.insert(0, ranges(limit));
        assert_eq!(layouts.get(0).unwrap().len(), limit);
        for shape in 1..=ProofPointLayouts::MAX_SHAPES {
            layouts.insert(shape, ranges(limit + 1));
            assert!(layouts.get(shape).is_none());
        }
        assert_eq!(layouts.get(0).unwrap().len(), limit);
    }
}

#[cfg(feature = "std")]
impl<C: CurveAffine> VerifyingKey<C>
where
    C::Scalar: FromUniformBytes<64>,
{
    fn from_parts(
        domain: EvaluationDomain<C::Scalar>,
        fixed_commitments: Vec<C>,
        permutation: permutation::VerifyingKey<C>,
        cs: ConstraintSystem<C::Scalar>,
    ) -> Self {
        // Compute cached values.
        let cs_degree = cs.degree();
        let verifier_expressions = Arc::new(VerifierExpressions::compile(
            cs.gates.iter().flat_map(|gate| gate.polynomials()),
        ));

        let mut vk = Self {
            domain,
            fixed_commitments,
            permutation,
            cs,
            cs_degree,
            // Temporary, this is not pinned.
            transcript_repr: C::Scalar::ZERO,
            verifier_expressions,
            #[cfg(feature = "batch")]
            proof_point_layouts: Arc::default(),
        };

        let mut hasher = Blake2bParams::new()
            .hash_length(64)
            .personal(b"Halo2-Verify-Key")
            .to_state();

        let s = format!("{:?}", vk.pinned());

        hasher.update(&(s.len() as u64).to_le_bytes());
        hasher.update(s.as_bytes());

        // Hash in final Blake2bState
        vk.transcript_repr = C::Scalar::from_uniform_bytes(hasher.finalize().as_array());

        vk
    }
}

#[cfg(feature = "std")]
impl<C: CurveAffine> VerifyingKey<C> {
    /// Hashes a verification key into a transcript.
    pub fn hash_into<E: EncodedChallenge<C>, T: Transcript<C, E>>(
        &self,
        transcript: &mut T,
    ) -> io::Result<()> {
        transcript.common_scalar(self.transcript_repr)?;

        Ok(())
    }

    /// Obtains a pinned representation of this verification key that contains
    /// the minimal information necessary to reconstruct the verification key.
    pub fn pinned(&self) -> PinnedVerificationKey<'_, C> {
        PinnedVerificationKey {
            base_modulus: C::Base::MODULUS,
            scalar_modulus: C::Scalar::MODULUS,
            domain: self.domain.pinned(),
            fixed_commitments: &self.fixed_commitments,
            permutation: &self.permutation,
            cs: self.cs.pinned(),
        }
    }
}

#[cfg(feature = "std")]
/// Minimal representation of a verification key that can be used to identify
/// its active contents.
#[allow(dead_code)]
#[derive(Debug)]
pub struct PinnedVerificationKey<'a, C: CurveAffine> {
    base_modulus: &'static str,
    scalar_modulus: &'static str,
    domain: PinnedEvaluationDomain<'a, C::Scalar>,
    cs: PinnedConstraintSystem<'a, C::Scalar>,
    fixed_commitments: &'a Vec<C>,
    permutation: &'a permutation::VerifyingKey<C>,
}
#[cfg(feature = "std")]
/// This is a proving key which allows for the creation of proofs for a
/// particular circuit.
#[derive(Clone, Debug)]
pub struct ProvingKey<C: CurveAffine> {
    vk: VerifyingKey<C>,
    l0: Polynomial<C::Scalar, ExtendedLagrangeCoeff>,
    l_blind: Polynomial<C::Scalar, ExtendedLagrangeCoeff>,
    l_last: Polynomial<C::Scalar, ExtendedLagrangeCoeff>,
    fixed_values: Vec<Polynomial<C::Scalar, LagrangeCoeff>>,
    fixed_polys: Vec<Polynomial<C::Scalar, Coeff>>,
    fixed_cosets: Vec<Polynomial<C::Scalar, ExtendedLagrangeCoeff>>,
    cached_selector_families: Arc<[CachedSelectorFamily<C::Scalar>]>,
    permutation: permutation::ProvingKey<C>,
    /// Kept out of [`VerifyingKey`] so verifier-only users do not pay its
    /// memory cost.
    fft_twiddles: ProvingKeyTwiddles<C::Scalar>,
    /// Circuit-type-erased floor-planning data produced during key generation.
    floor_plan: Option<FloorPlan>,
    /// Circuit configuration retained by an opted-in circuit.
    circuit_config: Option<CircuitConfigCache>,
    /// Orchard's public-instance interpolation and extended-coset factor.
    #[cfg(feature = "batch")]
    prepared_instance_coset: Option<Arc<PreparedInstanceCoset<C::Scalar>>>,
    /// Bounded, prover-only compiled quotient plans prepared during keygen and
    /// replaced lazily if evaluator-shape validation rejects them.
    quotient_plans: Arc<evaluator_schedule::QuotientPlans<C::Scalar>>,
}

#[cfg(feature = "batch")]
#[derive(Debug)]
struct PreparedInstanceCoset<F> {
    // Coefficient-major basis for q(X), where the zero-padded instance
    // polynomial is S(X)q(X).
    interpolation: [[F; PREPARED_INSTANCE_ROWS]; PREPARED_INSTANCE_ROWS],
    // Extended-coset evaluations of
    // S(X) = (X^n - 1) / product_{i=0}^{9}(X - omega^i).
    support: Polynomial<F, ExtendedLagrangeCoeff>,
}

#[cfg(feature = "batch")]
impl<F: Field + From<u64>> PreparedInstanceCoset<F> {
    fn new(domain: &EvaluationDomain<F>, twiddles: &ProvingKeyTwiddles<F>, n: u64) -> Self
    where
        F: WithSmallOrderMulGroup<3>,
    {
        let omega = domain.get_omega();
        let roots: [F; PREPARED_INSTANCE_ROWS] =
            std::array::from_fn(|index| omega.pow_vartime([index as u64]));
        let support_divisor = roots.iter().fold(vec![F::ONE], |coefficients, root| {
            multiply_by_linear_factor(&coefficients, *root)
        });

        // The support is independent of instance values, so key generation
        // pays for its full transform once.
        let mut vanishing = vec![F::ZERO; n as usize + 1];
        vanishing[0] = -F::ONE;
        vanishing[n as usize] = F::ONE;
        let mut support = divide_by_monic(&vanishing, &support_divisor);
        support.resize(n as usize, F::ZERO);
        let support =
            domain.coeff_to_extended_with_twiddles(domain.coeff_from_vec(support), twiddles);

        let n_inverse = F::from(n).invert().unwrap();
        let mut interpolation = [[F::ZERO; PREPARED_INSTANCE_ROWS]; PREPARED_INSTANCE_ROWS];
        for (row, root) in roots.iter().enumerate() {
            // The full-domain Lagrange basis is
            //
            // L_i(X) = (root_i / n) (X^n - 1) / (X - root_i).
            //
            // Dividing out the shared support leaves this degree-nine basis
            // for q(X).
            let basis = divide_by_monic_linear(&support_divisor, *root);
            let scale = *root * n_inverse;
            for (coefficient, basis) in interpolation.iter_mut().zip(basis) {
                coefficient[row] = basis * scale;
            }
        }

        Self {
            interpolation,
            support,
        }
    }

    fn evaluate(
        &self,
        values: &[F],
        domain: &EvaluationDomain<F>,
        twiddles: &ProvingKeyTwiddles<F>,
    ) -> Polynomial<F, ExtendedLagrangeCoeff>
    where
        F: WithSmallOrderMulGroup<3>,
    {
        assert_eq!(values.len(), PREPARED_INSTANCE_ROWS);
        let coefficients = self
            .interpolation
            .iter()
            .map(|basis| {
                basis
                    .iter()
                    .zip(values)
                    .fold(F::ZERO, |sum, (basis, value)| sum + *basis * value)
            })
            .collect();
        domain.coeff_prefix_to_extended_with_factor(coefficients, &self.support, twiddles)
    }
}

#[cfg(feature = "batch")]
fn multiply_by_linear_factor<F: Field>(coefficients: &[F], root: F) -> Vec<F> {
    let mut product = vec![F::ZERO; coefficients.len() + 1];
    for (index, coefficient) in coefficients.iter().enumerate() {
        product[index] -= *coefficient * root;
        product[index + 1] += coefficient;
    }
    product
}

#[cfg(feature = "batch")]
fn divide_by_monic<F: Field>(dividend: &[F], divisor: &[F]) -> Vec<F> {
    assert!(!divisor.is_empty());
    assert_eq!(divisor.last(), Some(&F::ONE));
    assert!(dividend.len() >= divisor.len());

    let divisor_degree = divisor.len() - 1;
    let mut remainder = dividend.to_vec();
    let mut quotient = vec![F::ZERO; dividend.len() - divisor_degree];
    for degree in (divisor_degree..dividend.len()).rev() {
        let coefficient = remainder[degree];
        let quotient_index = degree - divisor_degree;
        quotient[quotient_index] = coefficient;
        for (index, divisor) in divisor.iter().enumerate() {
            remainder[quotient_index + index] -= coefficient * divisor;
        }
    }
    debug_assert!(
        remainder[..divisor_degree]
            .iter()
            .all(|coefficient| bool::from(coefficient.is_zero()))
    );
    quotient
}

#[cfg(feature = "batch")]
fn divide_by_monic_linear<F: Field>(dividend: &[F], root: F) -> Vec<F> {
    divide_by_monic(dividend, &[-root, F::ONE])
}

#[cfg(all(test, feature = "batch"))]
mod prepared_instance_coset_tests {
    use std::fmt::Debug;

    use ff::WithSmallOrderMulGroup;
    use pasta_curves::{Fp, Fq};

    use super::{EvaluationDomain, PREPARED_INSTANCE_ROWS, PreparedInstanceCoset};

    const ORCHARD_DEGREE: u32 = 9;

    fn check<F>()
    where
        F: WithSmallOrderMulGroup<3> + From<u64> + Debug + Eq,
    {
        let n = 1 << crate::ORCHARD_K;
        let domain = EvaluationDomain::<F>::new(ORCHARD_DEGREE, crate::ORCHARD_K);
        let twiddles = domain.proving_key_twiddles();
        let prepared = PreparedInstanceCoset::new(&domain, &twiddles, n);
        let pools = [1, 2, 6].map(|threads| {
            maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
        });

        let check_values = |values: [F; PREPARED_INSTANCE_ROWS]| {
            let mut lagrange = domain.empty_lagrange();
            lagrange[..][..PREPARED_INSTANCE_ROWS].copy_from_slice(&values);
            let coefficients = domain.lagrange_prefix_to_coeff_with_twiddles(
                lagrange,
                PREPARED_INSTANCE_ROWS,
                &twiddles,
            );
            let expected = domain.coeff_to_extended_with_twiddles(coefficients, &twiddles);
            for pool in &pools {
                let actual = pool.install(|| prepared.evaluate(&values, &domain, &twiddles));
                assert_eq!(actual[..], expected[..]);
            }
        };

        for row in 0..PREPARED_INSTANCE_ROWS {
            let mut values = [F::ZERO; PREPARED_INSTANCE_ROWS];
            values[row] = F::ONE;
            check_values(values);
        }
        check_values(std::array::from_fn(|row| F::from(row as u64 + 1)));
    }

    #[test]
    fn prepared_instance_coset_matches_full_transform() {
        check::<Fp>();
        check::<Fq>();
    }
}

#[cfg(feature = "std")]
#[derive(Debug)]
struct CachedSelectorFamily<F> {
    // The source entry in `fixed_cosets` stores the selector for root one.
    column_index: usize,
    // The remaining entries correspond to roots two through the family size.
    selectors: Box<[Polynomial<F, ExtendedLagrangeCoeff>]>,
}

#[cfg(feature = "std")]
impl<C: CurveAffine> ProvingKey<C> {
    /// Get the underlying [`VerifyingKey`].
    pub fn get_vk(&self) -> &VerifyingKey<C> {
        &self.vk
    }
}

#[cfg(feature = "std")]
impl<C: CurveAffine> VerifyingKey<C> {
    /// Get the underlying [`EvaluationDomain`].
    pub fn get_domain(&self) -> &EvaluationDomain<C::Scalar> {
        &self.domain
    }
}

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct Theta;
#[cfg(feature = "std")]
type ChallengeTheta<F> = ChallengeScalar<F, Theta>;

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct Beta;
#[cfg(feature = "std")]
type ChallengeBeta<F> = ChallengeScalar<F, Beta>;

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct Gamma;
#[cfg(feature = "std")]
type ChallengeGamma<F> = ChallengeScalar<F, Gamma>;

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct Y;
#[cfg(feature = "std")]
type ChallengeY<F> = ChallengeScalar<F, Y>;

#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug)]
struct X;
#[cfg(feature = "std")]
type ChallengeX<F> = ChallengeScalar<F, X>;
