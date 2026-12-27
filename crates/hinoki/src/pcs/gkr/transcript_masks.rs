//! Additive masks for the GKR transcript. Product checks use a committed
//! multiplication triple and an independent sacrificial triple. Everything
//! the final PCS authenticates is linear in the committed words.

use super::{Exchange, F, FOLD_LOG, Shape};
use alloc::{vec, vec::Vec};

const TRIPLE_WORDS: usize = 6;
const PRODUCT_CHECKS: usize = 4;

#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Layout {
    round_words: usize,
    layers: usize,
}

impl Layout {
    pub(in crate::pcs) fn new(shape: Shape) -> Self {
        let layers = shape.rows_log;
        let first_arity = shape.columns_log + FOLD_LOG;
        let round_words = (0..layers).map(|depth| 2 * (first_arity + depth)).sum();
        Self {
            round_words,
            layers,
        }
    }

    pub(in crate::pcs) fn with_tree(mut self, lane_log: usize, tree_log: usize) -> Self {
        self.round_words += (0..tree_log).map(|d| 2 * (lane_log + d)).sum::<usize>();
        self.layers += tree_log;
        self
    }

    pub(in crate::pcs) fn words(self) -> usize {
        self.round_words + TRIPLE_WORDS * self.layers
    }

    pub(in crate::pcs) fn extend_circuit(&mut self, arity: usize) {
        self.round_words += 1 + 2 * arity;
        self.layers += 1;
    }

    /// Coordinates of the challenge that batches every product check.
    pub(in crate::pcs) fn checks(self) -> usize {
        PRODUCT_CHECKS * self.layers
    }

    // Each circuit layer starts with a scalar without a nonce. The generic
    // layout pairs round messages across layers, so undo its extra pairs.
    pub(in crate::pcs) fn circuit_proof_len(self, work_bytes: usize) -> usize {
        self.proof_len(work_bytes) - (self.layers / 2) * work_bytes
    }

    pub(in crate::pcs) fn proof_len(self, work_bytes: usize) -> usize {
        // Each layer sends two children and two sacrifice differences.
        // Each pair of round fields costs one nonce. The circuit's initial
        // linear term has no nonce. Each layer also samples the sacrifice
        // and interpolation challenges, then finish batches all checks.
        let fields = self.round_words + 4 * self.layers;
        let nonces = self.round_words / 2 + 2 * self.layers + 1;
        fields * size_of::<F>() + nonces * work_bytes
    }

    pub(crate) fn for_circuit(arity: usize) -> Self {
        Self {
            round_words: 1 + 2 * arity,
            layers: 1,
        }
    }

    pub(in crate::pcs) fn prepare(self, words: &mut [F]) {
        let triples = &mut words[self.round_words..self.words()];
        for triple in triples.as_chunks_mut::<TRIPLE_WORDS>().0 {
            triple[2] = triple[0] * triple[1];
            triple[5] = triple[3] * triple[4];
        }
    }

    fn product(self, depth: usize) -> usize {
        self.round_words + depth * TRIPLE_WORDS
    }
}

/// The represented value is the announced field element plus this form in
/// the mask words. The verifier builds the form without reading the words.
#[derive(Clone)]
pub(crate) struct Affine {
    pub(super) announced: F,
    coefficients: Vec<(usize, F)>,
}

impl Affine {
    pub(in crate::pcs) fn public(value: F) -> Self {
        Self {
            announced: value,
            coefficients: Vec::new(),
        }
    }

    pub(crate) fn scale(&mut self, weight: F) {
        self.announced *= weight;
        for (_, coefficient) in &mut self.coefficients {
            *coefficient *= weight;
        }
    }

    pub(crate) fn add_scaled(&mut self, value: &Self, weight: F) {
        self.announced += weight * value.announced;
        self.coefficients
            .extend(value.coefficients.iter().map(|&(i, w)| (i, w * weight)));
    }

    fn check(value: F, coefficients: impl IntoIterator<Item = (usize, F)>) -> Self {
        Self {
            announced: value,
            coefficients: coefficients.into_iter().collect(),
        }
    }
}

pub(crate) struct State<'a> {
    layout: Layout,
    pads: Option<&'a [F]>,
    next_word: usize,
    checks: Vec<Affine>,
}

impl<'a> State<'a> {
    /// Only the prover has the pads.
    pub(crate) fn new(layout: Layout, pads: Option<&'a [F]>) -> Self {
        Self {
            layout,
            pads,
            next_word: 0,
            checks: Vec::new(),
        }
    }

    fn read(
        &self,
        exchange: &mut Exchange<'_>,
        mask: usize,
        clear: impl FnOnce() -> F,
    ) -> Option<Affine> {
        let announced = exchange.field(|| clear() + self.pads.unwrap()[mask])?;
        Some(Affine::check(announced, [(mask, F::ONE)]))
    }

    pub(crate) fn round_field(
        &mut self,
        exchange: &mut Exchange<'_>,
        clear: impl FnOnce() -> F,
    ) -> Option<Affine> {
        let i = self.next_word;
        self.next_word += 1;
        self.read(exchange, i, clear)
    }

    pub(crate) fn children(
        &self,
        exchange: &mut Exchange<'_>,
        depth: usize,
        clear: Option<[F; 2]>,
    ) -> Option<[Affine; 2]> {
        let start = self.layout.product(depth);
        let left = self.read(exchange, start, || clear.unwrap()[0])?;
        let right = self.read(exchange, start + 1, || clear.unwrap()[1])?;
        Some([left, right])
    }

    pub(crate) fn product(
        &mut self,
        exchange: &mut Exchange<'_>,
        depth: usize,
        left: &Affine,
        right: &Affine,
        required: &Affine,
    ) -> Option<()> {
        let start = self.layout.product(depth);
        let [a, b, c, a_alt, b_alt, c_alt] = core::array::from_fn(|i| start + i);
        let mut product_check = Affine::check(
            left.announced * right.announced,
            [(a, right.announced), (b, left.announced), (c, F::ONE)],
        );
        product_check.add_scaled(required, F::ONE);
        self.checks.push(product_check);

        // If the two triples have errors e and e_alt, the comparison
        // holds only when e = tau * e_alt.
        let tau = exchange.scalar()?;
        if tau == F::ZERO {
            return exchange
                .transcript
                .abort(crate::PublicAbort::ZeroSacrificeChallenge);
        }
        let d = exchange.field(|| {
            let pads = self.pads.unwrap();
            pads[a] + tau * pads[a_alt]
        })?;
        let e = exchange.field(|| {
            let pads = self.pads.unwrap();
            pads[b] + pads[b_alt]
        })?;
        self.checks.extend([
            Affine::check(d, [(a, F::ONE), (a_alt, tau)]),
            Affine::check(e, [(b, F::ONE), (b_alt, F::ONE)]),
            Affine::check(
                d * e,
                [(c, F::ONE), (c_alt, tau), (a_alt, tau * e), (b_alt, d)],
            ),
        ]);
        Some(())
    }

    pub(crate) fn finish(
        self,
        exchange: &mut Exchange<'_>,
        mut claim: Affine,
    ) -> Option<(F, Vec<F>)> {
        let layout = self.layout;
        if self.next_word != layout.round_words || self.checks.len() != layout.checks() {
            return None;
        }
        let batch = exchange.challenge(self.checks.len())?;
        for (check, weight) in self.checks.iter().zip(batch) {
            claim.add_scaled(check, weight);
        }
        let mut weights = vec![F::ZERO; layout.words()];
        for (i, w) in claim.coefficients {
            weights[i] += w;
        }
        Some((claim.announced, weights))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{binary_field::dot, pcs::Wire, transcript::Blake2sTranscript};

    fn accepts(pads: &[F], incorrect_product: bool) -> bool {
        let layout = Layout {
            round_words: 0,
            layers: 1,
        };
        let left = F::from_bits(19);
        let right = F::from_bits(37);
        let product = left * right + F::from_bits(u128::from(incorrect_product));
        let run = |wire, secrets| {
            let mut exchange = Exchange {
                transcript: Blake2sTranscript::with_domain("GKR mask checks test"),
                wire,
                compact_work: false,
            };
            let mut state = State::new(layout, secrets);
            let [left, right] = state
                .children(&mut exchange, 0, Some([left, right]))
                .unwrap();
            state
                .product(&mut exchange, 0, &left, &right, &Affine::public(product))
                .unwrap();
            let (target, weights) = state
                .finish(&mut exchange, Affine::public(F::ZERO))
                .unwrap();
            (exchange, target, weights)
        };
        let (prover, _, _) = run(Wire::new(), Some(pads));
        let bytes = prover.into_bytes();
        let (verifier, target, weights) = run(Wire::Verify(&bytes), None);
        assert!(verifier.remaining().is_empty());
        target == dot(pads, &weights)
    }

    #[test]
    fn sacrifice_checks_the_product_and_binds_the_pad_triples() {
        let layout = Layout {
            round_words: 0,
            layers: 1,
        };
        let mut pads = [7, 13, 0, 23, 31, 0].map(F::from_bits);
        layout.prepare(&mut pads);
        assert!(accepts(&pads, false));
        assert!(!accepts(&pads, true));
        pads[2] += F::ONE;
        assert!(!accepts(&pads, false));
        pads[5] += F::ONE;
        assert!(!accepts(&pads, true));
    }

    fn exchange(wire: Wire<'_>) -> Exchange<'_> {
        Exchange {
            transcript: Blake2sTranscript::with_domain("GKR mask checks test"),
            wire,
            compact_work: false,
        }
    }

    /// A prover can shift the first difference, or hold a triple with a wrong
    /// product, and still solve the second difference so that the opened
    /// product holds. Only the equations that link the differences to the
    /// committed pads then reject.
    #[test]
    fn sacrifice_links_the_differences_to_the_pads() {
        let layout = Layout {
            round_words: 0,
            layers: 1,
        };
        let left = F::from_bits(19);
        let right = F::from_bits(37);
        let value = |check: &Affine, pads: &[F]| {
            check
                .coefficients
                .iter()
                .fold(check.announced, |sum, &(i, weight)| sum + weight * pads[i])
        };
        for (shift, triple_error) in [(5, 0), (0, 1), (5, 1)] {
            let (shift, triple_error) = (F::from_bits(shift), F::from_bits(triple_error));
            let mut pads = [7, 13, 0, 23, 31, 0].map(F::from_bits);
            layout.prepare(&mut pads);
            pads[2] += triple_error;
            let [a, _, c, a_alt, b_alt, c_alt] = pads;
            // With a wrong triple the masked product check passes for a
            // product that is wrong by the same error.
            let product = Affine::public(left * right + triple_error);

            let mut prover = exchange(Wire::new());
            State::new(layout, Some(pads.as_slice()))
                .children(&mut prover, 0, Some([left, right]))
                .unwrap();
            let tau = prover.scalar().unwrap();
            let d = a + tau * a_alt + shift;
            // Solve d e + c + tau c_alt + tau e a_alt + d b_alt = 0 for e.
            let e = (c + tau * c_alt + d * b_alt) * (d + tau * a_alt).inverse();
            prover.field(|| d).unwrap();
            prover.field(|| e).unwrap();
            prover.challenge(PRODUCT_CHECKS).unwrap();
            let bytes = prover.into_bytes();

            let mut verifier = exchange(Wire::Verify(&bytes));
            let mut state = State::new(layout, None);
            let [left, right] = state.children(&mut verifier, 0, None).unwrap();
            state
                .product(&mut verifier, 0, &left, &right, &product)
                .unwrap();
            let [product_check, first_link, second_link, opened_product] =
                std::array::from_fn(|i| value(&state.checks[i], &pads));
            assert_eq!(product_check, F::ZERO);
            assert_eq!(opened_product, F::ZERO);
            assert_eq!(first_link, shift);
            assert_ne!(second_link, F::ZERO);
            let (target, weights) = state
                .finish(&mut verifier, Affine::public(F::ZERO))
                .unwrap();
            assert!(verifier.remaining().is_empty());
            assert_ne!(target, dot(&pads, &weights));
        }
    }
}
