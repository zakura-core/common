//! Hinoki key generation, proof construction, verification, and encoding.
//! The Pallas gate and lookup reductions feed a digit bridge with private
//! column sums. A shared masked GKR and BEEP opening authenticates the
//! bridge, the prime fingerprints, and the binary hash constraints.

#[cfg(feature = "std")]
mod keygen;
#[cfg(feature = "std")]
pub use keygen::KeygenOptions;
mod proof_encoding;
mod prover;

// Both synthesis paths submit their assembled witness here. Tests also check
// that the direct evaluation agrees with the prover on that same witness.
#[cfg(feature = "test-check")]
use crate::testing::CheckedProver as Prover;
#[cfg(not(feature = "test-check"))]
use HinokiKey as Prover;

pub(super) mod reductions;
#[cfg(test)]
mod tests;
mod verifier;
#[cfg(feature = "std")]
pub use verifier::HinokiVerifier;

use alloc::{vec, vec::Vec};
use core::fmt;

use ff::{Field, PrimeField};
use pasta_curves::{deferred::DeferredField, pallas::Base as Fp};

use crate::{
    circuit::{binary_circuit::Operands, relation::Relation},
    fp64_field::Fq2,
    pcs::{BinaryMasks, Binding, MaskedCircuit, Opening, PairedProof, Policy, Root, Shape, bitz},
    transcript::Blake2sTranscript,
};
#[cfg(feature = "std")]
use halo2_proofs::plonk::backend::AdviceSelection;

use self::reductions::{
    fp64_bit_sumcheck, masked_pallas,
    pallas_gate_sumcheck::product_weights,
    sumcheck::{WORK_BITS, arity, eq_table, sample},
};

// This tag is part of the transcript of existing fp64 proofs.
const TRANSCRIPT_TAG: &[u8] = b"Halo2 BitZ masked Akita bridge v1";

/// Parameters for the witness commitment and its opening.
#[derive(Clone, Copy, Debug)]
pub struct OpeningProfile<'a> {
    /// Compact masked BEEP schedule, such as `beep-mask-pallas-compact:6-8`
    /// for inverse rates 64 and 256. Append `~p-q` to set Johnson slacks
    /// `2^-p` and `2^-q` for the finite list and distinct-query bounds.
    /// Explicit slacks use the degree bound from the final-fold blocks that
    /// hold masks or witness data.
    pub ladder: &'a str,
    /// Base-two logarithm of the witness grid's row count.
    pub row_log: Option<usize>,
    /// Number of variables folded in BEEP’s second round.
    pub recursive_k: usize,
    /// Proof-of-work bits before the opening queries.
    pub query_grinding: usize,
    /// Base-two logarithm of the final table length, or zero for automatic BEEP sizing.
    pub final_log: usize,
}

/// Key for masked fp64 proofs with prime fingerprints.
pub struct HinokiKey {
    pub(crate) relation: Relation,
    #[cfg(feature = "std")]
    pub(crate) advice_selection: AdviceSelection,
    pub(crate) domain: &'static [u8],
    digest: [u8; 32],
    pub(crate) shape: Shape,
    pub(crate) beep: Policy,
    pub(crate) binary_masks: BinaryMasks,
    pallas: masked_pallas::Layout,
    bits: fp64_bit_sumcheck::Layout,
    pub(crate) opening: bitz::Layout,
}

/// [`HinokiKey`]'s fields as a device key's bytes hold them. Serde reaches a
/// key only through [`StoredKey`] and [`LoadedKey`], which only
/// [`crate::DeviceKey`] uses, so the public type has no serde impls.
#[cfg(any(feature = "device-key", feature = "device-prover"))]
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(remote = "HinokiKey")]
struct KeyFields {
    relation: Relation,
    // Proving from a circuit needs it, and whoever reads a key rebuilds it.
    #[cfg(feature = "std")]
    #[serde(skip)]
    advice_selection: AdviceSelection,
    // Static, so carried beside the key rather than in it.
    #[serde(skip)]
    domain: &'static [u8],
    digest: [u8; 32],
    shape: Shape,
    beep: Policy,
    binary_masks: BinaryMasks,
    pallas: masked_pallas::Layout,
    bits: fp64_bit_sumcheck::Layout,
    opening: bitz::Layout,
}

/// Writes a key's [`KeyFields`].
#[cfg(feature = "device-key")]
pub(crate) struct StoredKey<'a>(pub(crate) &'a HinokiKey);

#[cfg(feature = "device-key")]
impl serde::Serialize for StoredKey<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        KeyFields::serialize(self.0, serializer)
    }
}

/// Reads a key's [`KeyFields`]. The key's domain and advice selection are
/// left empty for the reader to set.
#[cfg(any(feature = "device-key", feature = "device-prover"))]
pub(crate) struct LoadedKey(pub(crate) HinokiKey);

#[cfg(any(feature = "device-key", feature = "device-prover"))]
impl<'de> serde::Deserialize<'de> for LoadedKey {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        KeyFields::deserialize(deserializer).map(Self)
    }
}

/// Masked fp64 proof, including the shared packed witness opening.
pub struct HinokiProof {
    root: Root,
    binding: Binding,
    nonce: u64,
    pallas: Vec<u8>,
    bits: fp64_bit_sumcheck::Proof,
    opening: PairedProof,
}

impl fmt::Debug for HinokiKey {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HinokiKey")
            .field("packed_words", &self.packed_words())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for HinokiProof {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("HinokiProof")
            .finish_non_exhaustive()
    }
}

impl HinokiKey {
    /// The digest of the compiled relation, which every proof's transcript binds.
    /// It covers neither the domain nor the opening parameters, so it does not
    /// fix the security level. Use [`Self::key_digest`] to pin a verifier.
    pub fn circuit_digest(&self) -> [u8; 32] {
        self.digest
    }

    /// Pin the domain, compiled relation, witness grid, BEEP opening policy
    /// with its occupied message words and security constants, and the
    /// sumcheck proof-of-work threshold.
    pub fn key_digest(&self) -> [u8; 32] {
        let mut h = crate::suite::domain("zcash/halo2-hinoki/key/v2");
        h.update(&(self.domain.len() as u64).to_le_bytes());
        h.update(self.domain);
        h.update(&self.digest);
        h.update(&[self.shape.log_rows() as u8, self.shape.log_bits() as u8]);
        self.beep.update_key_digest(&mut h);
        h.update(&WORK_BITS.to_le_bytes());
        *h.finalize().as_array()
    }

    /// Check the public inputs against the key's instance shape. Each column
    /// must have its declared length, even where the missing cells are zero.
    pub fn accepts_instance(&self, instance: &[&[Fp]]) -> bool {
        self.relation.accepts_instance(instance)
    }

    /// Number of packed words in the masked BEEP commitment domain.
    pub fn packed_words(&self) -> usize {
        self.beep.packed_words()
    }

    /// Number of BEEP queries at each level, in opening order.
    pub fn beep_query_counts(&self) -> [usize; 2] {
        self.beep.query_counts()
    }

    /// Arithmetic opening columns and the total columns in the commitment grid.
    pub fn opening_columns(&self) -> (usize, usize) {
        (self.opening.active_columns(), self.shape.columns())
    }

    fn opening<'a>(
        &'a self,
        root: Root,
        binding: &'a Binding,
        context: [u8; 32],
        operands: Option<&'a Operands>,
    ) -> Opening<'a> {
        Opening {
            shape: self.shape,
            policy: &self.beep,
            root,
            binding,
            context,
            compact_work: self.relation.compact_opening_work(),
            binary_masks: self.binary_masks,
            binary_circuit: self.masked_circuit(operands),
        }
    }

    fn transcript(&self, instance: &[&[Fp]], root: Root, binding: &Binding) -> Blake2sTranscript {
        let mut transcript = Blake2sTranscript::new();
        transcript.absorb_slice(self.domain);
        transcript.absorb_slice(&self.digest);
        transcript.absorb_slice(&(self.shape.log_rows() as u64).to_le_bytes());
        for column in instance {
            transcript.absorb_slice(&(column.len() as u64).to_le_bytes());
            for value in *column {
                transcript.absorb_slice(value.to_repr().as_ref());
            }
        }
        transcript.absorb_slice(&root.0);
        transcript.absorb_slice(&self.beep.frame());
        transcript.absorb_slice(b"masked binary reduction v1");
        binding.absorb(&mut transcript);
        transcript
    }

    fn batch(&self, instance: &[&[Fp]], transcript: &mut Blake2sTranscript) -> Batch {
        let relation = &self.relation;
        let eq_len = relation.equations.len();
        let log = arity(eq_len);
        let point: Vec<Fp> = (0..log).map(|_| sample(transcript)).collect();
        let coordinate_mix = point.first().copied().unwrap_or(Fp::ZERO);
        let equations = product_weights(&point, eq_len);
        let mut words = vec![Fp::ZERO; relation.slots.len()];
        let mut constant = Fp::ZERO;
        #[allow(unused_mut)]
        let mut parallel_done = false;
        #[cfg(feature = "multicore")]
        {
            use crate::circuit::relation::{bucket_shift, reduce_buckets, with_scatter_buckets};
            use crate::multicore::{current_num_threads, prelude::*};
            let workers = current_num_threads();
            if workers > 1 && words.len() >= (1 << 13) && eq_len >= 1024 {
                let (shift, num_buckets) = bucket_shift(words.len(), workers);
                let tasks = workers;
                // Partition equations by actual linear-term count rather than equation
                // index: trailing bit-product equations have empty linear forms.
                let total_terms: usize = relation
                    .equations
                    .iter()
                    .map(|e| (e.linear.end - e.linear.start) as usize)
                    .sum();
                let target = total_terms.div_ceil(tasks).max(1);
                let mut eq_splits = Vec::with_capacity(tasks + 1);
                eq_splits.push(0usize);
                let mut acc_terms = 0usize;
                for (i, eq) in relation.equations.iter().enumerate() {
                    acc_terms += (eq.linear.end - eq.linear.start) as usize;
                    if acc_terms >= target && eq_splits.len() < tasks {
                        eq_splits.push(i + 1);
                        acc_terms = 0;
                    }
                }
                while eq_splits.len() <= tasks {
                    eq_splits.push(eq_len);
                }
                let bit_len = relation.bit_products.len();
                let bit_chunk = bit_len.div_ceil(tasks).max(1);
                let coeffs = relation.coefficients();
                with_scatter_buckets(tasks, num_buckets, |task_buckets| {
                    let local_const: Fp = task_buckets
                        .par_iter_mut()
                        .enumerate()
                        .map(|(task, buckets)| {
                            let eq_start = eq_splits[task];
                            let eq_end = eq_splits[task + 1];
                            let bit_start = (task * bit_chunk).min(bit_len);
                            let bit_end = (bit_start + bit_chunk).min(bit_len);
                            let buckets = &mut buckets[..num_buckets];
                            let mut local_const = Fp::ZERO;
                            let mut acc = <Fp as DeferredField>::Accumulator::default();
                            let mut has_acc = false;
                            for (equation, &weight) in relation.equations[eq_start..eq_end]
                                .iter()
                                .zip(&equations[eq_start..eq_end])
                            {
                                match equation.constant.index() {
                                    0 => (),
                                    1 => local_const += weight,
                                    2 => local_const -= weight,
                                    idx => {
                                        Fp::mul_accumulate(
                                            &mut acc,
                                            &weight,
                                            &coeffs[idx as usize],
                                        );
                                        has_acc = true;
                                    }
                                }
                                relation.push_scaled_terms_bucketed(
                                    buckets,
                                    shift,
                                    &equation.linear,
                                    weight,
                                );
                            }
                            if has_acc {
                                local_const += Fp::reduce(acc);
                            }
                            for product in &relation.bit_products[bit_start..bit_end] {
                                let slot = product.output;
                                buckets[(slot >> shift) as usize]
                                    .push((slot, -equations[product.equation as usize]));
                            }
                            local_const
                        })
                        .reduce(|| Fp::ZERO, |a, b| a + b);
                    constant += local_const;
                    reduce_buckets(&mut words, shift, task_buckets);
                });
                parallel_done = true;
            }
        }
        if !parallel_done {
            let coeffs = relation.coefficients();
            let mut acc = <Fp as DeferredField>::Accumulator::default();
            let mut has_acc = false;
            for (equation, &weight) in relation.equations.iter().zip(&equations) {
                match equation.constant.index() {
                    0 => (),
                    1 => constant += weight,
                    2 => constant -= weight,
                    idx => {
                        Fp::mul_accumulate(&mut acc, &weight, &coeffs[idx as usize]);
                        has_acc = true;
                    }
                }
            }
            if has_acc {
                constant += Fp::reduce(acc);
            }
            for (equation, &weight) in relation.equations.iter().zip(&equations) {
                relation.add_scaled_terms_direct(&mut words, &equation.linear, weight);
            }
            for product in &relation.bit_products {
                words[product.output as usize] -= equations[product.equation as usize];
            }
        }
        for &(equation, cell) in &relation.public {
            constant -= equations[equation] * relation.public_cell(instance, cell);
        }
        Batch {
            equations,
            coordinate_mix,
            words,
            constant,
        }
    }

    fn masked_circuit<'a>(&'a self, operands: Option<&'a Operands>) -> Option<MaskedCircuit<'a>> {
        (self.relation.binary.bits != 0).then_some(MaskedCircuit {
            relation: &self.relation.binary,
            start: self.relation.binary_start,
            separated: self.relation.separated_binary.as_ref(),
            operands,
        })
    }
}

/// The low and high factors of the opening's row equality table.
fn opening_row_factors(
    key: &HinokiKey,
    terminal: &fp64_bit_sumcheck::Terminal,
) -> (Vec<Fq2>, Vec<Fq2>) {
    let (row, _) = terminal.point.split_at(key.shape.log_rows());
    let (low, high) = row.split_at(row.len() / 2);
    (eq_table(low), eq_table(high))
}

/// The opening's row weights as tables of their two coordinates, empty
/// unless `row_tables`, and its column weights scaled by the terminal weight.
fn opening_weights(
    key: &HinokiKey,
    terminal: &fp64_bit_sumcheck::Terminal,
    row_tables: bool,
) -> ([Vec<u128>; 2], Vec<Fq2>) {
    let (row, col) = terminal.point.split_at(key.shape.log_rows());
    let columns = eq_table(col)
        .into_iter()
        .map(|w| w * terminal.weight)
        .collect();
    let rows = if !row_tables {
        [Vec::new(), Vec::new()]
    } else if row.len() >= 2 {
        let (low_pt, high_pt) = row.split_at(row.len() / 2);
        let low = eq_table(low_pt);
        let high = eq_table(high_pt);
        let n_lo = low.len();
        let total = n_lo * high.len();
        let mut r0 = vec![0u128; total];
        let mut r1 = vec![0u128; total];
        for (&h, (out0, out1)) in high
            .iter()
            .zip(r0.chunks_exact_mut(n_lo).zip(r1.chunks_exact_mut(n_lo)))
        {
            for (&l, (s0, s1)) in low.iter().zip(out0.iter_mut().zip(out1.iter_mut())) {
                let [c0, c1] = (l * h).coordinates();
                *s0 = c0;
                *s1 = c1;
            }
        }
        [r0, r1]
    } else {
        let row = eq_table(row);
        [
            row.iter().map(|w| w.coordinates()[0]).collect(),
            row.iter().map(|w| w.coordinates()[1]).collect(),
        ]
    };
    (rows, columns)
}

fn open_claim<'a>(
    bits: &'a fp64_bit_sumcheck::Proof,
    terminal: &'a fp64_bit_sumcheck::Terminal,
    pallas: &'a masked_pallas::Claim,
    rows: &'a [Vec<u128>; 2],
    columns: &'a [Fq2],
) -> bitz::Claim<'a> {
    bitz::Claim {
        rows,
        row_factors: None,
        columns,
        terminal: terminal.value,
        round_weights: &terminal.round_weights,
        bridge_weights: &terminal.bridge_weights,
        announced_columns: &bits.columns,
        pallas_target: pallas.announced,
        pallas_weights: &pallas.weights,
    }
}

struct Batch {
    equations: Vec<Fp>,
    coordinate_mix: Fp,
    words: Vec<Fp>,
    constant: Fp,
}
