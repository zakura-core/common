//! Replay the circuit reductions and verify the packed witness opening.

use pasta_curves::pallas::Base as Fp;

use super::{
    HinokiKey, HinokiProof, TRANSCRIPT_TAG, open_claim, opening_weights,
    proof_encoding::{BorrowedProof, parse_borrowed},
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

    /// Decode and verify serialized proof bytes without copying payload streams.
    pub fn verify_bytes(&self, instance: &[&[Fp]], bytes: &[u8]) -> bool {
        self.0.verify_bytes(instance, bytes)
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
    /// Release witness generation data after compiling and pinning the key.
    ///
    /// A circuit held as blocks keeps only their compiled plan, which
    /// evaluates every challenge. Other circuits retain the gates used by
    /// forward evaluation.
    pub fn into_verifier(mut self) -> HinokiVerifier {
        self.relation.discard_witness_program();
        if cfg!(feature = "experimental-circuit") {
            self.bits.discard_prover_data();
        }
        self.advice_selection =
            super::AdviceSelection::new(self.relation.rows, 0, core::iter::empty());
        HinokiVerifier(self)
    }

    /// Verify all bridge constraints together with the masked witness opening.
    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        self.verify_inner(instance, proof).is_some()
    }

    /// Decode and verify serialized proof bytes without copying payload streams.
    pub fn verify_bytes(&self, instance: &[&[Fp]], bytes: &[u8]) -> bool {
        if !self.accepts_instance(instance) {
            return false;
        }
        let Some(parsed) = parse_borrowed(self, bytes) else {
            return false;
        };
        self.verify_borrowed(instance, &parsed).is_some()
    }

    fn verify_inner(&self, instance: &[&[Fp]], proof: &HinokiProof) -> Option<()> {
        self.accepts_instance(instance).then_some(())?;
        self.verify_parts(
            instance,
            proof.root,
            &proof.binding,
            proof.nonce,
            &proof.pallas,
            &proof.bits,
            &proof.opening.reduction,
            &proof.opening.opening,
        )
    }

    fn verify_borrowed(&self, instance: &[&[Fp]], proof: &BorrowedProof<'_>) -> Option<()> {
        self.verify_parts(
            instance,
            proof.root,
            &proof.binding,
            proof.nonce,
            proof.pallas,
            &proof.bits,
            proof.reduction,
            proof.opening,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_parts(
        &self,
        instance: &[&[Fp]],
        root: crate::pcs::Root,
        binding: &crate::pcs::Binding,
        nonce: u64,
        pallas: &[u8],
        bits: &super::reductions::fp64_bit_sumcheck::Proof,
        reduction: &[u8],
        opening_bytes: &[u8],
    ) -> Option<()> {
        let mut transcript = self.transcript(instance, root, binding);
        transcript.absorb_slice(TRANSCRIPT_TAG);
        check_work(&mut transcript, nonce)?;
        let mut batch = if cfg!(feature = "experimental-circuit") {
            self.batch_deferred(instance, &mut transcript)
        } else {
            self.batch(instance, &mut transcript)
        };
        let bridge = masked_pallas::verify(
            self.pallas,
            &self.relation,
            &mut batch,
            pallas,
            &mut transcript,
        )?;
        let terminal =
            self.bits
                .verify(&batch.words, self.shape.log_bits(), bits, &mut transcript)?;
        drop(batch);
        let mut context = [0; 32];
        transcript.fill_sampling_bytes(&mut context);
        let opening = self.opening(root, binding, context, None);
        let arithmetic = {
            let (rows, columns) = opening_weights(self, &terminal, true);
            let claim = open_claim(bits, &terminal, &bridge, rows.as_ref(), &columns);
            opening.verify_reduction_bytes(self.opening, &claim, reduction)?
        };
        // The binary projection needs only the reduced arithmetic claim.
        drop((bridge, terminal));
        opening.verify_opening_bytes(arithmetic, reduction, opening_bytes)
    }
}
