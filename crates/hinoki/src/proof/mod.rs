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
    circuit::{binary_circuit::Operands, relation::Relation},
    fp64_field::Fq2,
    pcs::{BinaryMasks, Binding, MaskedCircuit, Opening, PairedProof, Policy, Root, Shape, bitz},
    transcript::Blake2sTranscript,
};
#[cfg(feature = "std")]
use halo2_proofs::plonk::backend::AdviceSelection;

use self::reductions::{
    fp64_bit_sumcheck, masked_pallas,
    sumcheck::{WORK_BITS, arity, eq_table, sample_eq, sample_eq_len},
};

// This tag is part of the transcript of existing fp64 proofs.
const TRANSCRIPT_TAG: &[u8] = b"Halo2 BitZ masked Akita bridge v1";

/// Parameters for the witness commitment and its opening.
#[derive(Clone, Copy, Debug)]
pub struct OpeningProfile<'a> {
    /// Compact masked BEEP schedule, such as `beep-mask-pallas-compact:6-8`
    /// for inverse rates 64 and 256. Append `~p-q` to set Johnson slacks
    /// `2^-p` and `2^-q` for the finite list and distinct-query bounds.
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
    /// and its security constants, and the sumcheck proof-of-work threshold.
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
        let (equations, coordinate_mix) = sample_eq(transcript, arity(relation.equations.len()));
        let mut words = vec![Fp::ZERO; relation.slots.len()];
        let mut constant = Fp::ZERO;
        for (equation, &weight) in relation.equations.iter().zip(&equations) {
            constant += relation.scaled_coefficient(equation.constant, weight);
            relation.add_scaled_terms(&mut words, &equation.linear, weight);
        }
        for product in &relation.bit_products {
            words[product.output as usize] -= equations[product.equation as usize];
        }
        for &(equation, cell) in &relation.public {
            constant -= equations[equation] * relation.public_cell(instance, cell);
        }
        Batch {
            equations,
            coordinate_mix,
            words,
            constant,
            deferred: false,
        }
    }

    /// Verifier-only variant of [`Self::batch`]: computes only the scalar
    /// `constant` needed before `reduce_masked`, deferring the `words` linear
    /// accumulation so `pallas_gate_sumcheck::Layout::project_factors` fuses
    /// all four slot-accumulation loops into one parallel pass.
    fn batch_deferred(&self, instance: &[&[Fp]], transcript: &mut Blake2sTranscript) -> Batch {
        let relation = &self.relation;
        let (equations, coordinate_mix) = sample_eq_len(
            transcript,
            arity(relation.equations.len()),
            relation.equations.len(),
        );
        #[cfg(feature = "multicore")]
        let mut constant = if cfg!(feature = "experimental-circuit")
            && relation.equations.len() >= 8192
            && crate::multicore::current_num_threads() > 1
        {
            use crate::multicore::prelude::*;
            relation
                .equations
                .par_chunks(4096)
                .zip(equations.par_chunks(4096))
                .map(|(eqs, ws)| {
                    let mut sum = Fp::ZERO;
                    for (equation, &weight) in eqs.iter().zip(ws) {
                        sum += relation.scaled_coefficient(equation.constant, weight);
                    }
                    sum
                })
                .reduce(|| Fp::ZERO, |a, b| a + b)
        } else {
            let mut sum = Fp::ZERO;
            for (equation, &weight) in relation.equations.iter().zip(&equations) {
                sum += relation.scaled_coefficient(equation.constant, weight);
            }
            sum
        };
        #[cfg(not(feature = "multicore"))]
        let mut constant = {
            let mut sum = Fp::ZERO;
            for (equation, &weight) in relation.equations.iter().zip(&equations) {
                sum += relation.scaled_coefficient(equation.constant, weight);
            }
            sum
        };
        for &(equation, cell) in &relation.public {
            constant -= equations[equation] * relation.public_cell(instance, cell);
        }
        Batch {
            equations,
            coordinate_mix,
            words: Vec::new(),
            constant,
            deferred: true,
        }
    }

    #[cfg(test)]
    pub(crate) fn pallas_layout(&self) -> reductions::masked_pallas::Layout {
        self.pallas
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

/// Owned row weights for [`bitz::Claim`], stored as `u64` with `experimental-circuit`
/// to halve memory traffic and footprint.
pub(in crate::proof) enum OwnedRowWeights {
    U128([Vec<u128>; 2]),
    U64([Vec<u64>; 2]),
}

impl OwnedRowWeights {
    pub(in crate::proof) fn as_ref(&self) -> bitz::RowWeights<'_> {
        match self {
            Self::U128(rows) => bitz::RowWeights::U128(rows),
            Self::U64(rows) => bitz::RowWeights::U64(rows),
        }
    }
}

/// The opening's row weights as tables of their two coordinates, empty
/// unless `row_tables`, and its column weights scaled by the terminal weight.
fn opening_weights(
    key: &HinokiKey,
    terminal: &fp64_bit_sumcheck::Terminal,
    row_tables: bool,
) -> (OwnedRowWeights, Vec<Fq2>) {
    let (row, col) = terminal.point.split_at(key.shape.log_rows());
    let columns = eq_table(col)
        .into_iter()
        .map(|w| w * terminal.weight)
        .collect();
    if cfg!(feature = "experimental-circuit") {
        if !row_tables {
            return (OwnedRowWeights::U64([Vec::new(), Vec::new()]), columns);
        }
        if row.len() >= 10 {
            let (lo_vars, hi_vars) = row.split_at(row.len() / 2);
            let eq_lo = eq_table(lo_vars);
            let eq_hi = eq_table(hi_vars);
            let low_len = eq_lo.len();
            let total = low_len * eq_hi.len();
            let mut lo = vec![0u64; total];
            let mut hi = vec![0u64; total];
            #[cfg(feature = "multicore")]
            let parallel = total >= 4096 && crate::multicore::current_num_threads() > 1;
            #[cfg(not(feature = "multicore"))]
            let parallel = false;
            if parallel {
                #[cfg(feature = "multicore")]
                {
                    use crate::multicore::prelude::*;
                    lo.par_chunks_exact_mut(low_len)
                        .zip(hi.par_chunks_exact_mut(low_len))
                        .zip(eq_hi.par_iter())
                        .for_each(|((lo_chunk, hi_chunk), &h)| {
                            for ((dst_lo, dst_hi), &l) in
                                lo_chunk.iter_mut().zip(hi_chunk.iter_mut()).zip(&eq_lo)
                            {
                                let [c0, c1] = (h * l).raw_coordinates();
                                *dst_lo = c0;
                                *dst_hi = c1;
                            }
                        });
                }
            } else {
                for ((lo_chunk, hi_chunk), &h) in lo
                    .chunks_exact_mut(low_len)
                    .zip(hi.chunks_exact_mut(low_len))
                    .zip(&eq_hi)
                {
                    for ((dst_lo, dst_hi), &l) in
                        lo_chunk.iter_mut().zip(hi_chunk.iter_mut()).zip(&eq_lo)
                    {
                        let [c0, c1] = (h * l).raw_coordinates();
                        *dst_lo = c0;
                        *dst_hi = c1;
                    }
                }
            }
            return (OwnedRowWeights::U64([lo, hi]), columns);
        }
        let row = eq_table(row);
        let mut lo = Vec::with_capacity(row.len());
        let mut hi = Vec::with_capacity(row.len());
        for w in &row {
            let [c0, c1] = w.raw_coordinates();
            lo.push(c0);
            hi.push(c1);
        }
        return (OwnedRowWeights::U64([lo, hi]), columns);
    }
    let row = if row_tables {
        eq_table(row)
    } else {
        Vec::new()
    };
    let rows = if crate::binary_field::opt_f_enabled() {
        let mut r0 = Vec::with_capacity(row.len());
        let mut r1 = Vec::with_capacity(row.len());
        for w in &row {
            let [c0, c1] = w.raw_coordinates();
            r0.push(u128::from(c0));
            r1.push(u128::from(c1));
        }
        OwnedRowWeights::U128([r0, r1])
    } else {
        OwnedRowWeights::U128([
            row.iter().map(|w| w.coordinates()[0]).collect(),
            row.iter().map(|w| w.coordinates()[1]).collect(),
        ])
    };
    (rows, columns)
}

fn open_claim<'a>(
    bits: &'a fp64_bit_sumcheck::Proof,
    terminal: &'a fp64_bit_sumcheck::Terminal,
    pallas: &'a masked_pallas::Claim,
    rows: bitz::RowWeights<'a>,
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
    deferred: bool,
}

#[cfg(test)]
mod opening_weights_tests {
    use super::*;

    #[test]
    fn kronecker_opening_weights_match_dense_eq_table() {
        for log_rows in [8usize, 10, 11, 13] {
            let point: Vec<Fq2> = (0..log_rows)
                .map(|i| Fq2::from_coordinates([i as u128 * 17 + 5, i as u128 * 13 + 3]))
                .collect();
            let dense = eq_table(&point);
            let expected_lo: Vec<u64> = dense.iter().map(|w| w.raw_coordinates()[0]).collect();
            let expected_hi: Vec<u64> = dense.iter().map(|w| w.raw_coordinates()[1]).collect();

            let (lo_vars, hi_vars) = point.split_at(point.len() / 2);
            let eq_lo = eq_table(lo_vars);
            let eq_hi = eq_table(hi_vars);
            let low_len = eq_lo.len();
            let mut got_lo = vec![0u64; dense.len()];
            let mut got_hi = vec![0u64; dense.len()];
            for ((lo_chunk, hi_chunk), &h) in got_lo
                .chunks_exact_mut(low_len)
                .zip(got_hi.chunks_exact_mut(low_len))
                .zip(&eq_hi)
            {
                for ((dst_lo, dst_hi), &l) in
                    lo_chunk.iter_mut().zip(hi_chunk.iter_mut()).zip(&eq_lo)
                {
                    let [c0, c1] = (h * l).raw_coordinates();
                    *dst_lo = c0;
                    *dst_hi = c1;
                }
            }
            assert_eq!(got_lo, expected_lo, "log_rows={log_rows}");
            assert_eq!(got_hi, expected_hi, "log_rows={log_rows}");
        }
    }
}
