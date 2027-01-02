//! Hinoki key generation, proof construction, verification, and encoding.
//! The Pallas gate and lookup reductions feed a digit bridge with private
//! column sums. A shared masked GKR and BEEP opening authenticates the
//! bridge, the prime fingerprints, and the binary hash constraints.

#[cfg(feature = "std")]
mod keygen;
#[cfg(feature = "std")]
pub use keygen::KeygenOptions;
#[cfg(feature = "verifier-fingerprint")]
pub(crate) use keygen::{CIRCUIT_DIGEST_DOMAIN, export_relation};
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
use pasta_curves::pallas::Base as Fp;

use crate::{
    circuit::{
        binary_circuit::Operands,
        relation::{Relation, Words, scatter},
    },
    digest_input::DigestInput,
    fp64_field::Fq2,
    multicore::current_num_threads,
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

// Bind the opening transcript version to the verifier key identity.
const TRANSCRIPT_TAG: &[u8] = b"Halo2 BitZ masked BEEP bridge v3";
pub(crate) const KEY_DIGEST_DOMAIN: &str = "zcash/halo2-hinoki/key/v3";

// A change to the masked Pallas transcript must also change the verifier key
// identity, including for keys loaded by the device prover.
const PALLAS_REDUCTION_TAG: &[u8] = b"masked Pallas circuit reduction v3-upper-limb-bbcgi19";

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
    /// The least rows by which each fold of BEEP's first level raises the
    /// agreement it asks of its output over that of its input.
    ///
    /// With Johnson slacks every level already takes the largest raise that
    /// costs it no query, and its queries are counted at the agreement after
    /// the last fold. A value up to that raise leaves the schedule as it is
    /// and only enters the key digest and the opening's transcript. A key is
    /// not made if the ladder has no Johnson slacks, or if the raise would
    /// take more queries than one threshold does.
    pub fold_raise: usize,
}

/// Key for masked fp64 proofs with prime fingerprints.
pub struct HinokiKey {
    pub(crate) relation: Relation,
    #[cfg(feature = "std")]
    pub(crate) advice_selection: AdviceSelection,
    pub(crate) domain: &'static [u8],
    digest: [u8; 32],
    pub(crate) compact_work: bool,
    prefix: Option<Blake2sTranscript>,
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
    compact_work: bool,
    #[serde(skip)]
    prefix: Option<Blake2sTranscript>,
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

    /// Pin the outer and Pallas transcript tags, domain, compiled relation,
    /// witness grid, BEEP opening policy with its occupied message words and
    /// security constants, and the sumcheck proof-of-work threshold.
    pub fn key_digest(&self) -> [u8; 32] {
        let mut h = crate::suite::domain(KEY_DIGEST_DOMAIN);
        self.key_input(&mut h);
        *h.finalize().as_array()
    }

    pub(crate) fn key_input(&self, h: &mut impl DigestInput) {
        h.update(&(TRANSCRIPT_TAG.len() as u64).to_le_bytes());
        h.update(TRANSCRIPT_TAG);
        h.update(&(PALLAS_REDUCTION_TAG.len() as u64).to_le_bytes());
        h.update(PALLAS_REDUCTION_TAG);
        h.update(&(self.domain.len() as u64).to_le_bytes());
        h.update(self.domain);
        h.update(&self.digest);
        h.update(&[self.shape.log_rows() as u8, self.shape.log_bits() as u8]);
        self.beep.update_key_digest(h);
        h.update(&WORK_BITS.to_le_bytes());
        h.update(&[u8::from(self.compact_work)]);
    }

    /// The domain, digests and opening parameters recorded in a fixture.
    #[cfg(feature = "verifier-fingerprint")]
    pub fn capture_key(&self) -> crate::fingerprint::KeyCapture {
        crate::fingerprint::KeyCapture {
            domain: self.domain.to_vec(),
            circuit_digest: self.circuit_digest(),
            key_digest: self.key_digest(),
            log_rows: self.shape.log_rows(),
            log_bits: self.shape.log_bits(),
            beep_frame: self.beep.frame(),
            packed_words: self.packed_words(),
            data_words: self.beep.data_words(),
            compact_work: self.compact_work,
        }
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

    /// Proof-of-work bits of a BEEP fold at each level, in opening order.
    pub fn beep_fold_work(&self) -> [usize; 2] {
        self.beep.fold_work()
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
            compact_work: self.compact_work,
            binary_masks: self.binary_masks,
            binary_circuit: self.masked_circuit(operands),
        }
    }

    fn circuit_prefix(&self) -> Blake2sTranscript {
        let mut transcript = Blake2sTranscript::new();
        transcript.absorb_slice(self.domain);
        transcript.absorb_slice(&self.digest);
        transcript.absorb_slice(&(self.shape.log_rows() as u64).to_le_bytes());
        transcript.absorb_slice(&self.key_digest());
        self.beep.absorb_parameters(&mut transcript);
        transcript
    }

    pub(crate) fn prepare_prefix(&mut self) {
        // Instrumented builds must record the prefix with each transcript.
        #[cfg(not(any(feature = "verifier-fingerprint", feature = "hinoki-trace")))]
        {
            self.prefix = Some(self.circuit_prefix());
        }
    }

    fn transcript(&self, instance: &[&[Fp]], root: Root, binding: &Binding) -> Blake2sTranscript {
        let mut transcript = self.prefix.clone().unwrap_or_else(|| self.circuit_prefix());
        for column in instance {
            transcript.absorb_slice(&(column.len() as u64).to_le_bytes());
            for value in *column {
                transcript.absorb_slice(value.to_repr().as_ref());
            }
        }
        transcript.absorb_slice(&root.0);
        transcript.absorb_slice(b"masked binary reduction v1");
        binding.absorb(&mut transcript);
        transcript
    }

    fn batch(&self, instance: &[&[Fp]], transcript: &mut Blake2sTranscript) -> Batch {
        let relation = &self.relation;
        // The weight of each equation: the leading entries of the table that
        // the sampled point gives.
        let point: Vec<_> = (0..arity(relation.equations.len()))
            .map(|_| sample(transcript))
            .collect();
        let equations = product_weights(&point, relation.equations.len());
        let coordinate_mix = point.first().copied().unwrap_or(Fp::ZERO);
        let mut words = vec![Fp::ZERO; relation.slots.len()];
        let mut constant = relation.batch_constant(&equations);
        if current_num_threads() > 1 {
            scatter(&mut words, |piece| {
                add_batch_words(relation, &equations, piece)
            });
        } else {
            add_batch_words(relation, &equations, &mut words.as_mut_slice());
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

fn add_batch_words(relation: &Relation, equations: &[Fp], words: &mut impl Words) {
    for (equation, &weight) in relation.equations.iter().zip(equations) {
        relation.add_scaled_terms_in(words, &equation.linear, weight);
    }
    for product in &relation.bit_products {
        words.sub(product.output, equations[product.equation as usize]);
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
    let (_, col) = terminal.point.split_at(key.shape.log_rows());
    let columns = eq_table(col)
        .into_iter()
        .map(|w| w * terminal.weight)
        .collect();
    let rows = if row_tables {
        // The low coordinates vary fastest in the row equality table.
        // Write the two coordinates directly from its tensor factors.
        let (low, high) = opening_row_factors(key, terminal);
        let stride = low.len();
        let len = stride * high.len();
        let mut row0 = vec![0; len];
        let mut row1 = vec![0; len];
        for (&h, (out0, out1)) in high.iter().zip(
            row0.chunks_exact_mut(stride)
                .zip(row1.chunks_exact_mut(stride)),
        ) {
            for (&l, (a, b)) in low.iter().zip(out0.iter_mut().zip(out1)) {
                [*a, *b] = (l * h).coordinates();
            }
        }
        [row0, row1]
    } else {
        [Vec::new(), Vec::new()]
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
