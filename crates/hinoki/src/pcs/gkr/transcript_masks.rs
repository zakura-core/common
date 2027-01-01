//! Additive masks for the GKR transcript. Single-layer product checks use a
//! committed multiplication triple and a sacrificial triple. Multi-layer
//! product checks batch all `M >= 2` committed triples with one BBCGI19
//! polynomial-interpolation check (two opened field evaluations at a single
//! out-of-domain challenge), keeping everything the final PCS authenticates
//! linear in the committed words.

use super::{Exchange, F, FOLD_LOG, Shape};
use crate::binary_field::dot;
use alloc::{vec, vec::Vec};

const SINGLE_TRIPLE_WORDS: usize = 6;
const SINGLE_PRODUCT_CHECKS: usize = 4;

/// Precompute barycentric denominators `1 / prod_{k != j} (omega_j + omega_k)`
/// for the fixed domain `omega_j = F::from_bits(j)` (`0 <= j < n`).
fn barycentric_weights(n: usize) -> Option<Vec<F>> {
    let nodes: Vec<F> = (0..n).map(|j| F::from_bits(j as u128)).collect();
    let mut denoms = Vec::with_capacity(n);
    for (j, &wj) in nodes.iter().enumerate() {
        let mut d = F::ONE;
        for (k, &wk) in nodes.iter().enumerate() {
            if k != j {
                d *= wj + wk;
            }
        }
        denoms.push(d);
    }
    batch_inverse(&denoms)
}

/// Evaluate the `bary.len()` Lagrange basis polynomials for
/// `omega_j = F::from_bits(j)` at `point` (returns `None` if `point` is in
/// the domain).
fn lagrange_weights_with_bary(bary: &[F], point: F) -> Option<Vec<F>> {
    let n = bary.len();
    let mut diffs = Vec::with_capacity(n);
    let mut full_prod = F::ONE;
    for j in 0..n {
        let diff = point + F::from_bits(j as u128);
        full_prod *= diff;
        diffs.push(diff);
    }
    let inv_diffs = batch_inverse(&diffs)?;
    Some((0..n).map(|j| full_prod * inv_diffs[j] * bary[j]).collect())
}

/// Evaluate the `n` Lagrange basis polynomials for the fixed domain
/// `omega_j = F::from_bits(j)` (`0 <= j < n`) at `point` (returns `None` if
/// `point` lies in the domain).
fn lagrange_weights(n: usize, point: F) -> Option<Vec<F>> {
    let bary = barycentric_weights(n)?;
    lagrange_weights_with_bary(&bary, point)
}

fn batch_inverse(values: &[F]) -> Option<Vec<F>> {
    let n = values.len();
    if n == 0 {
        return Some(Vec::new());
    }
    let mut prefix = Vec::with_capacity(n);
    let mut acc = F::ONE;
    for &v in values {
        prefix.push(acc);
        acc *= v;
    }
    if acc == F::ZERO {
        return None;
    }
    let mut inv_acc = acc.inverse();
    let mut out = vec![F::ZERO; n];
    for i in (0..n).rev() {
        out[i] = prefix[i] * inv_acc;
        inv_acc *= values[i];
    }
    Some(out)
}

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

    fn batch_triples(self) -> bool {
        self.layers >= 2
    }

    pub(in crate::pcs) fn words(self) -> usize {
        if self.batch_triples() {
            // a[0..=M], b[0..=M], c[0..=2M] => 4*M + 3 words.
            self.round_words + 4 * self.layers + 3
        } else {
            self.round_words + SINGLE_TRIPLE_WORDS * self.layers
        }
    }

    pub(in crate::pcs) fn extend_circuit(&mut self, arity: usize) {
        self.round_words += 1 + 2 * arity;
        self.layers += 1;
    }

    /// Coordinates of the challenge that batches every product check.
    fn checks(self) -> usize {
        if self.batch_triples() {
            self.layers + 3
        } else {
            SINGLE_PRODUCT_CHECKS * self.layers
        }
    }

    /// Largest work-degree parameter used by any challenge in this layout.
    pub(in crate::pcs) fn max_work_degree(self) -> usize {
        if self.batch_triples() {
            self.checks().max(2 * self.layers)
        } else {
            self.checks()
        }
    }

    // Each circuit layer starts with a scalar without a nonce. The generic
    // layout pairs round messages across layers, so undo its extra pairs.
    pub(in crate::pcs) fn circuit_proof_len(self, work_bytes: usize) -> usize {
        self.proof_len(work_bytes) - (self.layers / 2) * work_bytes
    }

    pub(in crate::pcs) fn proof_len(self, work_bytes: usize) -> usize {
        let (fields, nonces) = if self.batch_triples() {
            // Each layer sends two children and samples one interpolation
            // challenge. Finish samples one BBCGI19 point `rho`, sends two
            // evaluations `(u, v)`, and batches all checks.
            let fields = self.round_words + 2 * self.layers + 2;
            let nonces = self.round_words / 2 + self.layers + 2;
            (fields, nonces)
        } else {
            // Single layer sends two children and two sacrifice differences,
            // plus sacrifice, interpolation, and final batch challenges.
            let fields = self.round_words + 4 * self.layers;
            let nonces = self.round_words / 2 + 2 * self.layers + 1;
            (fields, nonces)
        };
        fields * size_of::<F>() + nonces * work_bytes
    }

    pub(crate) fn for_circuit(arity: usize) -> Self {
        Self {
            round_words: 1 + 2 * arity,
            layers: 1,
        }
    }

    fn a_start(self) -> usize {
        self.round_words
    }

    fn b_start(self) -> usize {
        self.round_words + self.layers + 1
    }

    fn c_start(self) -> usize {
        self.round_words + 2 * (self.layers + 1)
    }

    fn triple_indices(self, depth: usize) -> [usize; 3] {
        if self.batch_triples() {
            [
                self.a_start() + depth,
                self.b_start() + depth,
                self.c_start() + depth,
            ]
        } else {
            let start = self.round_words + depth * SINGLE_TRIPLE_WORDS;
            [start, start + 1, start + 2]
        }
    }

    pub(in crate::pcs) fn prepare(self, words: &mut [F]) {
        if self.batch_triples() {
            let m = self.layers;
            let a_start = self.a_start();
            let b_start = self.b_start();
            let c_start = self.c_start();
            for j in 0..=m {
                words[c_start + j] = words[a_start + j] * words[b_start + j];
            }
            let a = words[a_start..a_start + m + 1].to_vec();
            let b = words[b_start..b_start + m + 1].to_vec();
            let bary = barycentric_weights(m + 1).expect("distinct domain");
            for j in (m + 1)..=(2 * m) {
                let l = lagrange_weights_with_bary(&bary, F::from_bits(j as u128))
                    .expect("outside domain");
                words[c_start + j] = dot(&a, &l) * dot(&b, &l);
            }
        } else {
            let triples = &mut words[self.round_words..self.words()];
            for triple in triples.as_chunks_mut::<SINGLE_TRIPLE_WORDS>().0 {
                triple[2] = triple[0] * triple[1];
                triple[5] = triple[3] * triple[4];
            }
        }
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
        let [a, b, _] = self.layout.triple_indices(depth);
        let left = self.read(exchange, a, || clear.unwrap()[0])?;
        let right = self.read(exchange, b, || clear.unwrap()[1])?;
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
        let [a, b, c] = self.layout.triple_indices(depth);
        let mut product_check = Affine::check(
            left.announced * right.announced,
            [(a, right.announced), (b, left.announced), (c, F::ONE)],
        );
        product_check.add_scaled(required, F::ONE);
        self.checks.push(product_check);

        if self.layout.batch_triples() {
            return Some(());
        }

        // Single-layer fallback: SPDZ sacrifice against an independent triple.
        let [a_alt, b_alt, c_alt] = [c + 1, c + 2, c + 3];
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
        mut self,
        exchange: &mut Exchange<'_>,
        mut claim: Affine,
    ) -> Option<(F, Vec<F>)> {
        let layout = self.layout;
        if self.next_word != layout.round_words {
            return None;
        }
        if layout.batch_triples() {
            if self.checks.len() != layout.layers {
                return None;
            }
            let m = layout.layers;
            let rho = exchange.scalar_with_work(2 * m)?;
            if rho.bits() <= (2 * m) as u128 {
                return None;
            }
            let l_ab = lagrange_weights(m + 1, rho)?;
            let l_c = lagrange_weights(2 * m + 1, rho)?;
            let a_start = layout.a_start();
            let b_start = layout.b_start();
            let c_start = layout.c_start();
            let u = exchange.field(|| {
                let pads = self.pads.unwrap();
                dot(&pads[a_start..a_start + m + 1], &l_ab)
            })?;
            let v = exchange.field(|| {
                let pads = self.pads.unwrap();
                dot(&pads[b_start..b_start + m + 1], &l_ab)
            })?;
            self.checks.extend([
                Affine::check(u, l_ab.iter().enumerate().map(|(j, &w)| (a_start + j, w))),
                Affine::check(v, l_ab.iter().enumerate().map(|(j, &w)| (b_start + j, w))),
                Affine::check(
                    u * v,
                    l_c.iter().enumerate().map(|(j, &w)| (c_start + j, w)),
                ),
            ]);
        }
        if self.checks.len() != layout.checks() {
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
    use crate::{
        BinaryCircuitBuilder,
        binary_field::dot,
        pcs::{MaskedCircuit, PACKING_LOG, Wire},
        proof::reductions::binary_sumcheck::masked_circuit,
        transcript::Blake2sTranscript,
    };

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

    #[test]
    fn batched_triples_check_every_layer_and_reject_any_corrupted_triple() {
        for layers in [2usize, 5, 17] {
            let layout = Layout {
                round_words: 0,
                layers,
            };
            let mut pads: Vec<F> = (0..layout.words())
                .map(|i| F::from_bits((i as u128 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)))
                .collect();
            layout.prepare(&mut pads);
            let run = |pads: &[F], bad_layer: Option<usize>| {
                let mut prover = exchange(Wire::new());
                let mut state = State::new(layout, Some(pads));
                for d in 0..layers {
                    let l = F::from_bits((19 + d * 7) as u128);
                    let r = F::from_bits((37 + d * 11) as u128);
                    let p = l * r + F::from_bits(u128::from(bad_layer == Some(d)));
                    let [la, ra] = state.children(&mut prover, d, Some([l, r])).unwrap();
                    state
                        .product(&mut prover, d, &la, &ra, &Affine::public(p))
                        .unwrap();
                    prover.scalar().unwrap();
                }
                let (pt, pw) = state.finish(&mut prover, Affine::public(F::ZERO)).unwrap();
                let bytes = prover.into_bytes();
                assert_eq!(bytes.len(), layout.proof_len(size_of::<u64>()));

                let mut verifier = exchange(Wire::Verify(&bytes));
                let mut vstate = State::new(layout, None);
                for d in 0..layers {
                    let l = F::from_bits((19 + d * 7) as u128);
                    let r = F::from_bits((37 + d * 11) as u128);
                    let p = l * r + F::from_bits(u128::from(bad_layer == Some(d)));
                    let [la, ra] = vstate.children(&mut verifier, d, None).unwrap();
                    vstate
                        .product(&mut verifier, d, &la, &ra, &Affine::public(p))
                        .unwrap();
                    verifier.scalar().unwrap();
                }
                let (vt, vw) = vstate
                    .finish(&mut verifier, Affine::public(F::ZERO))
                    .unwrap();
                assert!(verifier.remaining().is_empty());
                assert_eq!(pt, vt);
                assert_eq!(pw, vw);
                vt == dot(pads, &vw)
            };
            assert!(run(&pads, None));
            assert!(!run(&pads, Some(layers - 1)));
            // Corrupting any c_j (including extra interpolation points) must fail.
            for j in 0..=(2 * layers) {
                let idx = layout.c_start() + j;
                pads[idx] += F::ONE;
                assert!(!run(&pads, None), "corrupted c_{j} was not caught");
                pads[idx] += F::ONE;
            }
        }
    }

    #[test]
    fn circuit_proof_len_matches_the_binary_gate_stream() {
        let shape = Shape::new(PACKING_LOG, 0).unwrap();
        for layers in 1..=3 {
            let mut builder = BinaryCircuitBuilder::new();
            let left_input = builder.input().unwrap();
            let right_input = builder.input().unwrap();
            let mut left = left_input.clone();
            let mut right = right_input.clone();
            for _ in 1..layers {
                left = builder
                    .transient(Default::default(), [left, right_input.clone()])
                    .unwrap();
                right = builder
                    .transient(Default::default(), [right, left_input.clone()])
                    .unwrap();
            }
            builder.and(&left, &right).unwrap();
            let relation = builder.build().unwrap();
            // A single gate has no initial gate-batching nonce.
            assert_eq!(relation.gate_count(), 1);
            assert_eq!(relation.product_count(), 1);
            let temporary_levels = relation.temporary_levels();
            assert_eq!(temporary_levels, vec![2; layers - 1]);

            let mut layout = Layout::for_circuit(0);
            for _ in temporary_levels {
                layout.extend_circuit(1);
            }
            let mut pads: Vec<_> = (1..=layout.words())
                .map(|i| F::from_bits(i as u128))
                .collect();
            layout.prepare(&mut pads);
            let (_, operands) = relation.evaluate_with_operands(&[true, false]).unwrap();
            let circuit = MaskedCircuit {
                relation: &relation,
                start: 0,
                separated: None,
                operands: Some(&operands),
            };

            for (compact_work, work_bytes) in [(true, size_of::<u16>()), (false, size_of::<u64>())]
            {
                let mut exchange = Exchange {
                    transcript: Blake2sTranscript::with_domain("Binary gate stream length test"),
                    wire: Wire::new(),
                    compact_work,
                };
                masked_circuit(
                    &mut exchange,
                    &circuit,
                    &shape,
                    layout,
                    Some((&operands, &pads)),
                )
                .unwrap();
                assert_eq!(
                    exchange.into_bytes().len(),
                    layout.circuit_proof_len(work_bytes),
                    "{layers} layers with {work_bytes}-byte nonces",
                );
            }
        }
    }

    #[test]
    fn batched_triples_reject_tampered_evaluations_and_match_compact_length() {
        let layout = Layout {
            round_words: 3,
            layers: 3,
        };
        let mut pads: Vec<F> = (0..layout.words())
            .map(|i| F::from_bits((i as u128 + 3).wrapping_mul(0x517c_c1b7_2722_0a95)))
            .collect();
        layout.prepare(&mut pads);

        // Exercise compact_work = true, odd round_words, and tampered (u, v).
        let mut prover = Exchange {
            transcript: Blake2sTranscript::with_domain("GKR mask compact test"),
            wire: Wire::new(),
            compact_work: true,
        };
        let mut state = State::new(layout, Some(&pads));
        for i in 0..layout.round_words {
            state
                .round_field(&mut prover, || F::from_bits((i + 1) as u128))
                .unwrap();
            if i % 2 == 1 {
                prover.scalar().unwrap();
            }
        }
        for d in 0..layout.layers {
            let l = F::from_bits((11 + d * 5) as u128);
            let r = F::from_bits((29 + d * 7) as u128);
            let [la, ra] = state.children(&mut prover, d, Some([l, r])).unwrap();
            state
                .product(&mut prover, d, &la, &ra, &Affine::public(l * r))
                .unwrap();
            prover.scalar().unwrap();
        }
        let (pt, pw) = state.finish(&mut prover, Affine::public(F::ZERO)).unwrap();
        let bytes = prover.into_bytes();
        assert_eq!(bytes.len(), layout.proof_len(size_of::<u16>()));
        assert_eq!(pt, dot(&pads, &pw));

        // Flip a bit in each of the last two announced fields (u and v) and
        // confirm the resulting affine check fails against the committed pads.
        let verify_with = |wire_bytes: &[u8]| {
            let mut verifier = Exchange {
                transcript: Blake2sTranscript::with_domain("GKR mask compact test"),
                wire: Wire::Verify(wire_bytes),
                compact_work: true,
            };
            let mut vstate = State::new(layout, None);
            for i in 0..layout.round_words {
                vstate
                    .round_field(&mut verifier, || unreachable!())
                    .unwrap();
                if i % 2 == 1 {
                    verifier.scalar().unwrap();
                }
            }
            for d in 0..layout.layers {
                let l = F::from_bits((11 + d * 5) as u128);
                let r = F::from_bits((29 + d * 7) as u128);
                let [la, ra] = vstate.children(&mut verifier, d, None).unwrap();
                vstate
                    .product(&mut verifier, d, &la, &ra, &Affine::public(l * r))
                    .unwrap();
                verifier.scalar().unwrap();
            }
            let (vt, vw) = vstate.finish(&mut verifier, Affine::public(F::ZERO))?;
            verifier
                .remaining()
                .is_empty()
                .then_some(vt == dot(&pads, &vw))
        };
        assert_eq!(verify_with(&bytes), Some(true));

        // Re-prove with tampered u or v (re-grinding the final batch nonce so
        // the wire proof decodes cleanly) and check that the opening rejects.
        for tamper_u in [true, false] {
            let mut prover = Exchange {
                transcript: Blake2sTranscript::with_domain("GKR mask compact test"),
                wire: Wire::new(),
                compact_work: true,
            };
            let mut state = State::new(layout, Some(&pads));
            for i in 0..layout.round_words {
                state
                    .round_field(&mut prover, || F::from_bits((i + 1) as u128))
                    .unwrap();
                if i % 2 == 1 {
                    prover.scalar().unwrap();
                }
            }
            for d in 0..layout.layers {
                let l = F::from_bits((11 + d * 5) as u128);
                let r = F::from_bits((29 + d * 7) as u128);
                let [la, ra] = state.children(&mut prover, d, Some([l, r])).unwrap();
                state
                    .product(&mut prover, d, &la, &ra, &Affine::public(l * r))
                    .unwrap();
                prover.scalar().unwrap();
            }
            let m = layout.layers;
            let rho = prover.scalar_with_work(2 * m).unwrap();
            let l_ab = lagrange_weights(m + 1, rho).unwrap();
            let a_start = layout.a_start();
            let b_start = layout.b_start();
            let u =
                dot(&pads[a_start..a_start + m + 1], &l_ab) + F::from_bits(u128::from(tamper_u));
            let v =
                dot(&pads[b_start..b_start + m + 1], &l_ab) + F::from_bits(u128::from(!tamper_u));
            prover.field(|| u).unwrap();
            prover.field(|| v).unwrap();
            prover.challenge(layout.checks()).unwrap();
            let bad_bytes = prover.into_bytes();
            assert_eq!(verify_with(&bad_bytes), Some(false));
        }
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
            prover.challenge(SINGLE_PRODUCT_CHECKS).unwrap();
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
