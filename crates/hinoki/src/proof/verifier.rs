//! Replay the circuit reductions and verify the packed witness opening.

use alloc::vec::Vec;

use pasta_curves::pallas::Base as Fp;

use super::{
    HinokiKey, HinokiProof, TRANSCRIPT_TAG, open_claim,
    reductions::{
        masked_pallas,
        sumcheck::{check_work, eq_table},
    },
};
use crate::fp64_field::Fq2;

#[cfg(feature = "std")]
/// A verification-only key. Construct it with [`HinokiKey::into_verifier`].
///
/// The inner key is private because it no longer contains the witness program.
#[derive(Debug)]
pub struct HinokiVerifier(HinokiKey);

#[cfg(feature = "std")]
impl HinokiVerifier {
    /// Digest pinning the same relation, domain and parameters as the full key.
    pub fn key_digest(&self) -> [u8; 32] {
        self.0.key_digest()
    }

    /// Digest of the compiled relation alone.
    pub fn circuit_digest(&self) -> [u8; 32] {
        self.0.circuit_digest()
    }

    /// Check the instance shape and encoding.
    pub fn accepts_instance(&self, instance: &[&[Fp]]) -> bool {
        self.0.accepts_instance(instance)
    }

    /// Decode the complete proof using the original length checks.
    pub fn decode_proof(&self, bytes: &[u8]) -> Option<HinokiProof> {
        HinokiProof::from_bytes(&self.0, bytes)
    }

    /// Verify a decoded proof, including the public inputs and witness opening.
    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        self.0.verify(instance, proof)
    }

    /// Number of packed words in the commitment domain.
    pub fn packed_words(&self) -> usize {
        self.0.packed_words()
    }

    /// Arithmetic and total opening columns.
    pub fn opening_columns(&self) -> (usize, usize) {
        self.0.opening_columns()
    }
}

impl HinokiKey {
    #[cfg(feature = "std")]
    /// Release the witness program and bit sumcheck chunk index after pinning the key.
    ///
    /// A circuit held as blocks keeps only their compiled plan, which
    /// evaluates every challenge. Other circuits retain the gates used by
    /// forward evaluation.
    pub fn into_verifier(mut self) -> HinokiVerifier {
        self.relation.discard_witness_program();
        self.bits.discard_chunk_index();
        self.advice_selection =
            super::AdviceSelection::new(self.relation.rows, 0, core::iter::empty());
        HinokiVerifier(self)
    }

    /// Verify all bridge constraints together with the masked witness opening.
    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        self.verify_inner(instance, proof).is_some()
    }

    fn verify_inner(&self, instance: &[&[Fp]], proof: &HinokiProof) -> Option<()> {
        self.accepts_instance(instance).then_some(())?;
        let mut transcript = self.transcript(instance, proof.root, &proof.binding);
        transcript.absorb_slice(TRANSCRIPT_TAG);
        check_work(&mut transcript, proof.nonce)?;
        let mut batch = self.batch(instance, &mut transcript);
        let bridge = masked_pallas::verify(
            self.pallas,
            &self.relation,
            &mut batch,
            &proof.pallas,
            &mut transcript,
        )?;
        let replayed =
            self.bits
                .replay_transcript(self.shape.log_bits(), &proof.bits, &mut transcript)?;
        let mut context = [0; 32];
        transcript.fill_sampling_bytes(&mut context);
        let opening = self.opening(proof.root, &proof.binding, context, None);
        let (replayed_reduction, reduction_digest) =
            opening.replay_reduction(self.opening, &proof.opening)?;
        let opening_ref = &opening;
        // Replaying the BitZ reduction transcript fixes `reduction_digest`, so
        // the fp64 weight evaluation + BitZ projection and the binary circuit
        // claim can run concurrently.
        let (arithmetic, binary_prefix) = crate::multicore::join(
            move || {
                let (weight, rows) = crate::multicore::join(
                    || {
                        self.bits
                            .evaluate_weights(&batch.words, &replayed.mixes, &replayed.point)
                    },
                    || {
                        let (row, _) = replayed.point.split_at(self.shape.log_rows());
                        let row = eq_table(row);
                        [
                            row.iter()
                                .map(|w| w.coordinates()[0])
                                .collect::<Vec<u128>>(),
                            row.iter()
                                .map(|w| w.coordinates()[1])
                                .collect::<Vec<u128>>(),
                        ]
                    },
                );
                // Release the Pallas batch vector before BitZ allocates row images.
                drop(batch);
                let terminal = replayed.finish(weight);
                let (_, col) = terminal.point.split_at(self.shape.log_rows());
                let columns: Vec<Fq2> = eq_table(col)
                    .into_iter()
                    .map(|w| w * terminal.weight)
                    .collect();
                let claim = open_claim(&proof.bits, &terminal, &bridge, &rows, &columns);
                opening_ref.finish_verify_reduction(self.opening, replayed_reduction, &claim)
            },
            || opening.verify_binary_prefix(reduction_digest, &proof.opening),
        );
        opening.finish_verify_opening(arithmetic?, binary_prefix?)
    }
}
