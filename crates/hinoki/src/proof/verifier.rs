//! Replay the circuit reductions and verify the packed witness opening.

#[cfg(feature = "verifier-fingerprint")]
use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;

#[cfg(feature = "verifier-fingerprint")]
use crate::fingerprint::{BitsClaim, PallasClaim, Stage, capture};

use super::{
    HinokiKey, HinokiProof, TRANSCRIPT_TAG, open_claim, opening_weights,
    reductions::{masked_pallas, sumcheck::check_work},
};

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

    /// Runs [`Self::verify`] on this proof and records what the verifier did, as
    /// [`HinokiKey::capture_verifier`] does for the full key. The two record the same run.
    #[cfg(feature = "verifier-fingerprint")]
    pub fn capture_verifier(
        &self,
        instance: &[&[Fp]],
        proof: &HinokiProof,
    ) -> crate::fingerprint::VerifierCapture {
        self.0.capture_verifier(instance, proof)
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
    /// The verifier replaces repeated Pallas products and aligned fp64 slots
    /// with templates when they take less space. These plans are local to
    /// the verifier and change neither the circuit digest nor the proof.
    /// A binary circuit held as blocks keeps only their compiled plan, which
    /// evaluates every challenge. Other circuits retain the gates used by
    /// forward evaluation.
    pub fn into_verifier(mut self) -> HinokiVerifier {
        self.relation.discard_witness_program();
        self.bits
            .prepare_verifier(&self.relation.slots, self.shape.log_bits());
        self.relation.slots = alloc::vec::Vec::new();
        self.advice_selection =
            super::AdviceSelection::new(self.relation.rows, 0, core::iter::empty());
        HinokiVerifier(self)
    }

    /// Verify all bridge constraints together with the masked witness opening.
    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        self.verify_inner(instance, proof).is_some()
    }

    fn verify_inner(&self, instance: &[&[Fp]], proof: &HinokiProof) -> Option<()> {
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::Instance);
        self.accepts_instance(instance).then_some(())?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::CircuitWork);
        let mut transcript = self.transcript(instance, proof.root, &proof.binding);
        transcript.absorb_slice(TRANSCRIPT_TAG);
        check_work(&mut transcript, proof.nonce)?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::PallasReduction);
        let mut batch = self.batch(instance, &mut transcript);
        let bridge = masked_pallas::verify(
            self.pallas,
            &self.relation,
            &mut batch,
            &proof.pallas,
            &mut transcript,
        )?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| {
            claims.pallas = Some(PallasClaim {
                announced: bridge.announced.to_repr(),
                weights: bridge.weights.iter().map(|w| w.to_repr()).collect(),
            })
        });
        #[cfg(feature = "verifier-fingerprint")]
        capture::stage(Stage::BitSumcheck);
        let terminal = self.bits.verify(
            &batch.words,
            self.shape.log_bits(),
            &proof.bits,
            &mut transcript,
        )?;
        #[cfg(feature = "verifier-fingerprint")]
        capture::claim(|claims| {
            claims.bits = Some(BitsClaim {
                point: terminal.point.iter().map(|x| x.to_bytes()).collect(),
                weight: terminal.weight.to_bytes(),
                value: terminal.value.to_bytes(),
                round_weights: terminal
                    .round_weights
                    .iter()
                    .map(|x| x.to_bytes())
                    .collect(),
                bridge_weights: terminal
                    .bridge_weights
                    .iter()
                    .map(|x| x.to_bytes())
                    .collect(),
            })
        });
        drop(batch);
        let mut context = [0; 32];
        transcript.fill_sampling_bytes(&mut context);
        let opening = self.opening(proof.root, &proof.binding, context, None);
        let reduction = {
            let (rows, columns) = opening_weights(self, &terminal, true);
            let claim = open_claim(&proof.bits, &terminal, &bridge, &rows, &columns);
            opening.verify_reduction(self.opening, &claim, &proof.opening)?
        };
        // The binary projection needs only the reduced claim and its digest.
        drop((bridge, terminal));
        opening.verify_opening(reduction, &proof.opening)
    }
}
