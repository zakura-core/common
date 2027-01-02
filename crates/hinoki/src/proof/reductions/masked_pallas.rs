//! Mask the arithmetic messages with precommitted Pallas pads. The verifier
//! carries affine expressions in the pads and reduces their checks to the
//! same private integer opening as the witness.

use alloc::{vec, vec::Vec};
use ff::{Field, PrimeField};
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use super::super::{Batch, PALLAS_REDUCTION_TAG, proof_encoding::take};

use super::{
    pallas_gate_sumcheck,
    sumcheck::{SumcheckField, absorb, check_work, grind, sample},
};
use crate::{circuit::relation::Relation, transcript::Blake2sTranscript};

const TRIPLE_WORDS: usize = 3;
const SACRIFICE_WORDS: usize = 2 * TRIPLE_WORDS;

fn fp_batch_inverse(values: &[Fp]) -> Option<Vec<Fp>> {
    let n = values.len();
    if n == 0 {
        return Some(Vec::new());
    }
    let mut prefix = Vec::with_capacity(n);
    let mut acc = Fp::ONE;
    for &v in values {
        prefix.push(acc);
        acc *= v;
    }
    let mut inv_acc = Option::<Fp>::from(acc.invert())?;
    let mut out = vec![Fp::ZERO; n];
    for i in (0..n).rev() {
        out[i] = prefix[i] * inv_acc;
        inv_acc *= values[i];
    }
    Some(out)
}

/// Precompute barycentric weights `1 / prod_{k != j} (j - k)` for the
/// consecutive integer domain `{0, 1, ..., n - 1}` in `O(n)` field operations
/// and a single inversion, using `prod_{k != j} (j - k) = (-1)^(n-1-j) j! (n-1-j)!`.
fn fp_barycentric_weights(n: usize) -> Option<Vec<Fp>> {
    if n == 0 {
        return Some(Vec::new());
    }
    let mut fact = Vec::with_capacity(n);
    fact.push(Fp::ONE);
    for k in 1..n {
        fact.push(fact[k - 1] * Fp::from(k as u64));
    }
    let mut inv_fact = vec![Fp::ZERO; n];
    inv_fact[n - 1] = Option::<Fp>::from(fact[n - 1].invert())?;
    for k in (1..n).rev() {
        inv_fact[k - 1] = inv_fact[k] * Fp::from(k as u64);
    }
    Some(
        (0..n)
            .map(|j| {
                let w = inv_fact[j] * inv_fact[n - 1 - j];
                if (n - 1 - j) % 2 == 1 { -w } else { w }
            })
            .collect(),
    )
}

fn fp_lagrange_weights_with_bary(bary: &[Fp], point: Fp) -> Option<Vec<Fp>> {
    let n = bary.len();
    let mut diffs = Vec::with_capacity(n);
    let mut full_prod = Fp::ONE;
    for j in 0..n {
        let diff = point - Fp::from(j as u64);
        full_prod *= diff;
        diffs.push(diff);
    }
    let inv_diffs = fp_batch_inverse(&diffs)?;
    Some((0..n).map(|j| full_prod * inv_diffs[j] * bary[j]).collect())
}

fn fp_lagrange_weights(n: usize, point: Fp) -> Option<Vec<Fp>> {
    let bary = fp_barycentric_weights(n)?;
    fp_lagrange_weights_with_bary(&bary, point)
}

#[derive(Clone, Copy)]
#[cfg_attr(
    any(feature = "device-key", feature = "device-prover"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Layout {
    messages: usize,
    products: usize,
    gate_rounds: usize,
}

impl Layout {
    pub(in crate::proof) fn new(relation: &Relation) -> Self {
        let gates = pallas_gate_sumcheck::Layout::new(relation);
        Self {
            messages: 1 + gates.degree * gates.rounds + gates.terminals,
            products: gates.terminal_products(),
            gate_rounds: gates.rounds,
        }
    }

    fn batch_products(self) -> bool {
        // From two products onward, BBCGI19 polynomial-interpolation batching
        // replaces individual sacrifices (4M + 3 vs 6M pads) and reduces all
        // triple checks to two opened evaluations `(u, v)` with no sumcheck
        // rounds. Compared with the earlier inner-product sumcheck batcher
        // (3M + 2*ceil(log2(M)) + 6 pads, 2*ceil(log2(M)) + 4 proof fields),
        // BBCGI19 sends two proof fields for the whole batch. Where both
        // schemes batch, BBCGI19 uses fewer pads through M = 10, the same
        // number at M = 11, and more from M = 12 onward.
        self.products >= 2
    }

    fn a_start(self) -> usize {
        self.messages
    }

    fn b_start(self) -> usize {
        self.messages + self.products + 1
    }

    fn c_start(self) -> usize {
        self.messages + 2 * (self.products + 1)
    }

    fn triple_indices(self, index: usize) -> [usize; 3] {
        if self.batch_products() {
            [
                self.a_start() + index,
                self.b_start() + index,
                self.c_start() + index,
            ]
        } else {
            let start = self.messages + SACRIFICE_WORDS * index;
            [start, start + 1, start + 2]
        }
    }

    pub(in crate::proof) fn proof_len(self) -> usize {
        // Each product sends two masked operands. Individual sacrifices
        // send two differences each. BBCGI19 batching sends two evaluations
        // `(u, v) = (A(rho), B(rho))` for all products at once.
        let checks = if self.batch_products() {
            2
        } else {
            2 * self.products
        };
        let fields = self.messages + 2 * self.products + checks;
        // The gate rounds, projection and final batch each grind once.
        fields * size_of::<<Fp as PrimeField>::Repr>() + (self.gate_rounds + 2) * size_of::<u64>()
    }

    pub(crate) fn words(self) -> usize {
        if self.batch_products() {
            self.messages + 4 * self.products + 3
        } else {
            self.messages + SACRIFICE_WORDS * self.products
        }
    }

    pub(crate) fn prepare(self, words: &mut [Fp]) {
        if self.batch_products() {
            let m = self.products;
            let a_start = self.a_start();
            let b_start = self.b_start();
            let c_start = self.c_start();
            for j in 0..=m {
                words[c_start + j] = words[a_start + j] * words[b_start + j];
            }
            let a = words[a_start..a_start + m + 1].to_vec();
            let b = words[b_start..b_start + m + 1].to_vec();
            let bary = fp_barycentric_weights(m + 1).expect("distinct domain");
            for j in (m + 1)..=(2 * m) {
                let l = fp_lagrange_weights_with_bary(&bary, Fp::from(j as u64))
                    .expect("outside domain");
                let aj: Fp = a.iter().zip(&l).map(|(&x, &w)| x * w).sum();
                let bj: Fp = b.iter().zip(&l).map(|(&x, &w)| x * w).sum();
                words[c_start + j] = aj * bj;
            }
        } else {
            for i in 0..self.products {
                let start = self.messages + SACRIFICE_WORDS * i;
                let product = &mut words[start..start + SACRIFICE_WORDS];
                for triple in product.as_chunks_mut::<TRIPLE_WORDS>().0 {
                    triple[2] = triple[0] * triple[1];
                }
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct Affine {
    announced: Fp,
    terms: Vec<(usize, Fp)>,
}

impl Affine {
    pub(super) fn public(announced: Fp) -> Self {
        Self {
            announced,
            terms: Vec::new(),
        }
    }

    fn masked(announced: Fp, index: usize) -> Self {
        Self {
            announced,
            terms: vec![(index, -Fp::ONE)],
        }
    }

    pub(super) fn scale(&self, weight: Fp) -> Self {
        Self {
            announced: self.announced * weight,
            terms: self.terms.iter().map(|&(i, a)| (i, a * weight)).collect(),
        }
    }

    pub(super) fn add_scaled(&mut self, value: &Self, weight: Fp) {
        self.announced += value.announced * weight;
        self.terms
            .extend(value.terms.iter().map(|&(i, a)| (i, a * weight)));
    }
}

pub(in crate::proof) struct Claim {
    pub(in crate::proof) announced: Fp,
    pub(in crate::proof) weights: Vec<Fp>,
}

#[cfg(test)]
impl Claim {
    pub(super) fn evaluate(&self, pads: &[Fp]) -> Fp {
        assert_eq!(self.weights.len(), pads.len());
        self.announced
            + self
                .weights
                .iter()
                .zip(pads)
                .map(|(&w, &p)| w * p)
                .sum::<Fp>()
    }
}

enum Wire<'a> {
    Prove(Vec<u8>),
    Verify(&'a [u8]),
}

pub(super) struct Exchange<'a> {
    transcript: &'a mut Blake2sTranscript,
    wire: Wire<'a>,
    layout: Layout,
    pads: Option<&'a [Fp]>,
    messages: usize,
    products: usize,
    checks: Vec<Affine>,
}

impl<'a> Exchange<'a> {
    fn new(
        transcript: &'a mut Blake2sTranscript,
        layout: Layout,
        wire: Wire<'a>,
        pads: Option<&'a [Fp]>,
    ) -> Self {
        transcript.absorb_slice(PALLAS_REDUCTION_TAG);
        Self {
            transcript,
            wire,
            layout,
            pads,
            messages: 0,
            products: 0,
            checks: Vec::new(),
        }
    }

    fn read(&mut self, value: impl FnOnce(&[Fp]) -> Fp) -> Option<Fp> {
        let field = match &mut self.wire {
            Wire::Prove(bytes) => {
                let value = value(self.pads.expect("prover pads"));
                bytes.extend_from_slice(&value.to_repr());
                value
            }
            Wire::Verify(bytes) => Fp::decode(bytes)?,
        };
        absorb(self.transcript, field);
        Some(field)
    }

    pub(super) fn private(&mut self, clear: Option<Fp>) -> Option<Affine> {
        let index = self.messages;
        if index == self.layout.messages {
            return None;
        }
        self.messages += 1;
        self.mask_at(index, clear)
    }

    fn mask_at(&mut self, index: usize, clear: Option<Fp>) -> Option<Affine> {
        Some(Affine::masked(
            self.read(|pads| clear.unwrap() + pads[index])?,
            index,
        ))
    }

    fn challenge(&mut self) -> Fp {
        sample(self.transcript)
    }

    pub(super) fn grind(&mut self) -> Option<Fp> {
        match &mut self.wire {
            Wire::Prove(bytes) => {
                let nonce = grind(self.transcript);
                bytes.extend_from_slice(&nonce.to_le_bytes());
            }
            Wire::Verify(bytes) => {
                check_work(self.transcript, u64::from_le_bytes(take(bytes)?))?;
            }
        };
        Some(self.challenge())
    }

    /// Processes the round work nonce, then samples a 126-bit upper-limb
    /// Montgomery challenge (ePrint 2026/762, Section 5).
    ///
    /// For uniform sampling, a fixed nonzero degree-`d` polynomial is zero on
    /// at most a fraction `d / 2^126` of the challenge set. A bound for the
    /// composed Fiat–Shamir protocol must also account for the rounds, the
    /// nonce work, and the rest of the proof.
    pub(super) fn grind_upper_limb(&mut self) -> Option<Fp> {
        match &mut self.wire {
            Wire::Prove(bytes) => {
                let nonce = grind(self.transcript);
                bytes.extend_from_slice(&nonce.to_le_bytes());
            }
            Wire::Verify(bytes) => {
                check_work(self.transcript, u64::from_le_bytes(take(bytes)?))?;
            }
        };
        let mut bytes = [0u8; 16];
        self.transcript.fill_sampling_bytes(&mut bytes);
        let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap());
        Some(Fp::from_upper_limbs(lo, hi))
    }

    pub(super) fn constrain(&mut self, value: Affine) {
        self.checks.push(value);
    }

    pub(super) fn mul(&mut self, left: &Affine, right: &Affine) -> Option<Affine> {
        if self.products == self.layout.products {
            return None;
        }
        let triple = self.layout.triple_indices(self.products);
        self.products += 1;
        let product = self.masked_product(left, right, triple)?;
        if !self.layout.batch_products() {
            self.sacrifice(triple[0])?;
        }
        Some(product)
    }

    fn masked_product(
        &mut self,
        left: &Affine,
        right: &Affine,
        [a, b, c]: [usize; 3],
    ) -> Option<Affine> {
        let evaluate = |value: &Affine, pads: &[Fp]| {
            value.announced + value.terms.iter().map(|&(i, w)| w * pads[i]).sum::<Fp>()
        };

        let x = self.read(|pads| evaluate(left, pads) + pads[a])?;
        let y = self.read(|pads| evaluate(right, pads) + pads[b])?;
        let mut masked_x = Affine::masked(x, a);
        masked_x.add_scaled(left, -Fp::ONE);
        self.constrain(masked_x);
        let mut masked_y = Affine::masked(y, b);
        masked_y.add_scaled(right, -Fp::ONE);
        self.constrain(masked_y);

        Some(Affine {
            announced: x * y,
            terms: vec![(a, -y), (b, -x), (c, Fp::ONE)],
        })
    }

    fn sacrifice(&mut self, start: usize) -> Option<()> {
        let [a, b, c, a_alt, b_alt, c_alt] = core::array::from_fn(|i| start + i);
        // The two errors must satisfy e = tau * e_alt, with tau sampled
        // after both triples have been committed.
        let tau = self.challenge();
        if tau == Fp::ZERO {
            return None;
        }
        let d = self.read(|pads| pads[a] - tau * pads[a_alt])?;
        let e = self.read(|pads| pads[b] - pads[b_alt])?;
        self.checks.extend([
            Affine {
                announced: d,
                terms: vec![(a, -Fp::ONE), (a_alt, tau)],
            },
            Affine {
                announced: e,
                terms: vec![(b, -Fp::ONE), (b_alt, Fp::ONE)],
            },
            Affine {
                announced: d * e,
                terms: vec![(c, -Fp::ONE), (c_alt, tau), (a_alt, tau * e), (b_alt, d)],
            },
        ]);
        Some(())
    }

    /// Check all committed multiplication triples with one BBCGI19
    /// polynomial-interpolation check at a single out-of-domain challenge.
    fn check_batched_products(&mut self) -> Option<()> {
        let m = self.layout.products;
        let rho = self.challenge();
        // At the first m nodes, the two evaluations reveal the operand masks.
        if rho <= Fp::from((2 * m) as u64) {
            return None;
        }
        let l_ab = fp_lagrange_weights(m + 1, rho)?;
        let l_c = fp_lagrange_weights(2 * m + 1, rho)?;
        let a_start = self.layout.a_start();
        let b_start = self.layout.b_start();
        let c_start = self.layout.c_start();
        let u = self.read(|pads| {
            pads[a_start..a_start + m + 1]
                .iter()
                .zip(&l_ab)
                .map(|(&p, &w)| p * w)
                .sum()
        })?;
        let v = self.read(|pads| {
            pads[b_start..b_start + m + 1]
                .iter()
                .zip(&l_ab)
                .map(|(&p, &w)| p * w)
                .sum()
        })?;
        self.constrain(Affine {
            announced: -u,
            terms: l_ab
                .iter()
                .enumerate()
                .map(|(j, &w)| (a_start + j, w))
                .collect(),
        });
        self.constrain(Affine {
            announced: -v,
            terms: l_ab
                .iter()
                .enumerate()
                .map(|(j, &w)| (b_start + j, w))
                .collect(),
        });
        self.constrain(Affine {
            announced: -(u * v),
            terms: l_c
                .iter()
                .enumerate()
                .map(|(j, &w)| (c_start + j, w))
                .collect(),
        });
        Some(())
    }

    fn finish(&mut self, mut value: Affine) -> Option<Claim> {
        if self.messages != self.layout.messages || self.products != self.layout.products {
            return None;
        }
        if self.layout.batch_products() {
            self.check_batched_products()?;
        }
        let eta = self.grind()?;
        let mut power = eta;
        for check in &self.checks {
            value.add_scaled(check, power);
            power *= eta;
        }
        let mut weights = vec![Fp::ZERO; self.layout.words()];
        for (i, coefficient) in value.terms {
            weights[i] += coefficient;
        }
        Some(Claim {
            announced: value.announced,
            weights,
        })
    }
}

pub(in crate::proof) struct VerifierReplay {
    layout: Layout,
    gates: pallas_gate_sumcheck::Layout,
    linear: Affine,
    point: Vec<Fp>,
    factors: Vec<Affine>,
    eta: Fp,
    finish_eta: Fp,
    checks: Vec<Affine>,
}

fn reduce(
    relation: &Relation,
    values: Option<&[Fp]>,
    batch: &mut Batch,
    exchange: &mut Exchange<'_>,
) -> Option<Claim> {
    let linear = exchange.private(values.map(|values| weighted_sum(&batch.words, values)))?;
    let mut initial = Affine::public(-batch.constant);
    initial.add_scaled(&linear, -Fp::ONE);
    let gates = pallas_gate_sumcheck::Layout::new(relation);
    let (point, factors) = gates.reduce_masked(relation, batch, values, initial, exchange)?;
    let eta = exchange.grind()?;
    let mut claim = linear;
    gates.project_factors(relation, &point, eta, batch, |i, weight| {
        claim.add_scaled(&factors[i], weight)
    });
    exchange.finish(claim)
}

pub(in crate::proof) fn replay_verify(
    layout: Layout,
    relation: &Relation,
    batch_constant: Fp,
    bytes: &[u8],
    transcript: &mut Blake2sTranscript,
) -> Option<VerifierReplay> {
    let mut exchange = Exchange::new(transcript, layout, Wire::Verify(bytes), None);
    let linear = exchange.private(None)?;
    let mut initial = Affine::public(-batch_constant);
    initial.add_scaled(&linear, -Fp::ONE);
    let gates = pallas_gate_sumcheck::Layout::new(relation);
    let (point, factors) = gates.reduce_masked_verifier(initial, &mut exchange)?;
    let eta = exchange.grind()?;
    if exchange.messages != exchange.layout.messages
        || exchange.products != exchange.layout.products
    {
        return None;
    }
    if exchange.layout.batch_products() {
        exchange.check_batched_products()?;
    }
    let finish_eta = exchange.grind()?;
    matches!(exchange.wire, Wire::Verify([])).then_some(VerifierReplay {
        layout,
        gates,
        linear,
        point,
        factors,
        eta,
        finish_eta,
        checks: exchange.checks,
    })
}

pub(in crate::proof) fn finish_verify(
    replay: VerifierReplay,
    relation: &Relation,
    batch: &mut Batch,
) -> Claim {
    let mut claim = replay.linear;
    replay.gates.project_factors(
        relation,
        &replay.point,
        replay.eta,
        batch,
        |i, weight| claim.add_scaled(&replay.factors[i], weight),
    );
    let mut power = replay.finish_eta;
    for check in &replay.checks {
        claim.add_scaled(check, power);
        power *= replay.finish_eta;
    }
    let mut weights = vec![Fp::ZERO; replay.layout.words()];
    for (i, coefficient) in claim.terms {
        weights[i] += coefficient;
    }
    Claim {
        announced: claim.announced,
        weights,
    }
}

/// The sum of the values, each times its weight. The products of a piece
/// are reduced once, as their sum.
fn weighted_sum(weights: &[Fp], values: &[Fp]) -> Fp {
    let sum = |(weights, values): (&[Fp], &[Fp])| -> Fp {
        let len = weights.len().min(values.len());
        Fp::inner_product(&weights[..len], &values[..len])
    };
    #[cfg(feature = "multicore")]
    {
        use crate::multicore::prelude::*;
        let workers = crate::multicore::current_num_threads();
        let len = weights.len().min(values.len());
        if len >= (1 << 12) && workers > 1 {
            let chunk = len.div_ceil(workers).max(1024);
            return (weights[..len].par_chunks(chunk))
                .zip(values[..len].par_chunks(chunk))
                .map(sum)
                .reduce(|| Fp::ZERO, |a, b| a + b);
        }
    }
    sum((weights, values))
}

pub(in crate::proof) fn prove(
    layout: Layout,
    relation: &Relation,
    values: &[Fp],
    batch: &mut Batch,
    pads: &[Fp],
    transcript: &mut Blake2sTranscript,
) -> Option<(Vec<u8>, Claim)> {
    if pads.len() != layout.words() {
        return None;
    }
    let mut exchange = Exchange::new(transcript, layout, Wire::Prove(Vec::new()), Some(pads));
    let claim = reduce(relation, Some(values), batch, &mut exchange)?;
    let Wire::Prove(bytes) = exchange.wire else {
        unreachable!()
    };
    Some((bytes, claim))
}

pub(in crate::proof) fn verify(
    layout: Layout,
    relation: &Relation,
    batch: &mut Batch,
    bytes: &[u8],
    transcript: &mut Blake2sTranscript,
) -> Option<Claim> {
    let replay = replay_verify(layout, relation, batch.constant, bytes, transcript)?;
    Some(finish_verify(replay, relation, batch))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weighted_sum_adds_each_product() {
        // Long enough for the workers to share, and odd.
        for len in [0, 1, 2, 33, (1 << 14) + 1] {
            let weights: Vec<_> = (0..len)
                .map(|i| Fp::from(i as u64 * 97 + 5).square())
                .collect();
            let values: Vec<_> = (0..len + 3)
                .map(|i| -Fp::from(i as u64 * 131 + 11))
                .collect();
            let expected: Fp = weights.iter().zip(&values).map(|(w, v)| w * v).sum();
            assert_eq!(weighted_sum(&weights, &values), expected);
        }
    }

    #[test]
    fn batched_products_check_each_committed_product() {
        let layout = Layout {
            messages: 0,
            products: 7,
            gate_rounds: 0,
        };
        let mut pads: Vec<_> = (1..=layout.words())
            .map(|i| Fp::from((i * 43) as u64))
            .collect();
        layout.prepare(&mut pads);

        let check = |pads: &[Fp]| {
            let mut prover_transcript = Blake2sTranscript::with_domain("Pallas product batch test");
            let mut prover = Exchange::new(
                &mut prover_transcript,
                layout,
                Wire::Prove(Vec::new()),
                Some(pads),
            );
            let mut claim = Affine::public(Fp::ZERO);
            for i in 1..=layout.products {
                let a = Affine::public(Fp::from(i as u64));
                let b = Affine::public(Fp::from(2 * i as u64));
                claim.add_scaled(&prover.mul(&a, &b).unwrap(), Fp::ONE);
            }
            let claim = prover.finish(claim).unwrap();
            let Wire::Prove(bytes) = prover.wire else {
                unreachable!()
            };

            let mut verifier_transcript =
                Blake2sTranscript::with_domain("Pallas product batch test");
            let mut verifier =
                Exchange::new(&mut verifier_transcript, layout, Wire::Verify(&bytes), None);
            let mut verified_claim = Affine::public(Fp::ZERO);
            for i in 1..=layout.products {
                let a = Affine::public(Fp::from(i as u64));
                let b = Affine::public(Fp::from(2 * i as u64));
                verified_claim.add_scaled(&verifier.mul(&a, &b).unwrap(), Fp::ONE);
            }
            let verified = verifier.finish(verified_claim).unwrap();
            assert!(matches!(verifier.wire, Wire::Verify([])));
            assert_eq!(verified.evaluate(pads), claim.evaluate(pads));
            verified.evaluate(pads)
        };

        let expected = (1..=layout.products)
            .map(|i| Fp::from(2 * (i * i) as u64))
            .sum();
        assert_eq!(check(&pads), expected);
        for i in 0..=(2 * layout.products) {
            let index = layout.c_start() + i;
            pads[index] += Fp::ONE;
            assert_ne!(check(&pads), expected);
            pads[index] -= Fp::ONE;
        }
    }

    #[test]
    fn fp_lagrange_weights_interpolate_polynomials_and_reject_in_domain_points() {
        for n in [1usize, 2, 3, 5, 11] {
            let coeffs: Vec<Fp> = (0..n).map(|k| Fp::from((k * 17 + 3) as u64)).collect();
            let eval_poly = |x: Fp| coeffs.iter().rev().fold(Fp::ZERO, |acc, &c| acc * x + c);
            let values: Vec<Fp> = (0..n).map(|j| eval_poly(Fp::from(j as u64))).collect();
            for j in 0..n {
                assert!(fp_lagrange_weights(n, Fp::from(j as u64)).is_none());
            }
            let rho = Fp::from((n + 97) as u64);
            let weights = fp_lagrange_weights(n, rho).unwrap();
            let interpolated: Fp = values.iter().zip(&weights).map(|(&y, &w)| y * w).sum();
            assert_eq!(interpolated, eval_poly(rho));
        }
    }

    #[test]
    fn product_proof_lengths_match_for_zero_single_and_batched_products() {
        for products in [0usize, 1, 2, 3] {
            let layout = Layout {
                messages: 1,
                products,
                gate_rounds: 0,
            };
            let mut pads: Vec<_> = (1..=layout.words())
                .map(|i| Fp::from((i * 29 + 7) as u64))
                .collect();
            layout.prepare(&mut pads);

            let mut prover_transcript = Blake2sTranscript::with_domain("Pallas product len test");
            let mut prover = Exchange::new(
                &mut prover_transcript,
                layout,
                Wire::Prove(Vec::new()),
                Some(&pads),
            );
            let mut claim = prover.private(Some(Fp::from(13))).unwrap();
            for i in 1..=products {
                let a = Affine::public(Fp::from(i as u64));
                let b = Affine::public(Fp::from((3 * i + 1) as u64));
                claim.add_scaled(&prover.mul(&a, &b).unwrap(), Fp::ONE);
            }
            // Account for the projection grind counted by `Layout::proof_len`.
            let _ = prover.grind().unwrap();
            let claim = prover.finish(claim).unwrap();
            let Wire::Prove(bytes) = prover.wire else {
                unreachable!()
            };
            assert_eq!(bytes.len(), layout.proof_len());

            let mut verifier_transcript = Blake2sTranscript::with_domain("Pallas product len test");
            let mut verifier =
                Exchange::new(&mut verifier_transcript, layout, Wire::Verify(&bytes), None);
            let mut vclaim = verifier.private(None).unwrap();
            for i in 1..=products {
                let a = Affine::public(Fp::from(i as u64));
                let b = Affine::public(Fp::from((3 * i + 1) as u64));
                vclaim.add_scaled(&verifier.mul(&a, &b).unwrap(), Fp::ONE);
            }
            let _ = verifier.grind().unwrap();
            let vclaim = verifier.finish(vclaim).unwrap();
            assert!(matches!(verifier.wire, Wire::Verify([])));
            assert_eq!(vclaim.evaluate(&pads), claim.evaluate(&pads));
        }
    }
}
