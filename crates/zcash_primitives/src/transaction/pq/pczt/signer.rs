use alloc::vec::Vec;
use core::fmt;

use transparent::{pq::output::signing_context, sighash::TransparentAuthorizingContext};
use zcash_protocol::consensus::NetworkType;
use zcash_script::interpreter::CallbackTransactionSignatureChecker;

use crate::transaction::{
    Authorization, TransactionData,
    builder::{PqSignatureError, PqSigningRequest},
    sighash::{SighashError, V7SignatureHashes},
    sighash_v7::PqSpentOutputs,
};

impl super::Bundle {
    /// Signs the section's inputs through `sign`. This is the Signer role.
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT; its PQ parts
    /// come from [`Self::extract_effects`]. For each input without a signature or
    /// `scriptSig`, this
    /// computes the input's PQ signature digest from `tx` and [`Self::coins`], and passes
    /// `sign` a [`PqSigningRequest`] for the key that [`super::Input::body`] names, under
    /// the signing context of `network`. `sign` returns the bare signature, or `None` to
    /// leave the input to another signer.
    ///
    /// An input that already has a signature or a `scriptSig` must spend its coin under
    /// that digest, or this returns [`SignerError::InvalidExistingSignature`]. Another
    /// Signer or a Spend Finalizer may have written it, and the transaction would
    /// otherwise fail only at a validator.
    ///
    /// This checks `tx` against the section, verifies every existing signature and
    /// `scriptSig`, and computes the digest and request of every other input, before it
    /// calls `sign` for the first input. A section that this refuses costs no signature
    /// from any key.
    ///
    /// Each signature must have the parameter set's length and verify against the
    /// request, or this returns an error. Signatures accepted before the error stay in
    /// the section.
    ///
    /// The caller performs the semantic checks of a Signer first, such as confirming
    /// the outputs and the fee with the user.
    pub fn sign<A, E>(
        &mut self,
        tx: &TransactionData<A>,
        network: NetworkType,
        mut sign: impl FnMut(&PqSigningRequest) -> Result<Option<Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        let requests = self.signing_requests(tx, network)?;
        for request in requests {
            if let Some(signature) = sign(&request).map_err(SignerError::Signer)? {
                request.check(&signature).map_err(SignerError::Signature)?;
                self.inputs[request.pq_input()].signature = Some(signature);
            }
        }
        Ok(())
    }

    /// Checks `tx` against the section and returns the signing request of every input
    /// that has neither a signature nor a `scriptSig`, in input order.
    ///
    /// The Signer calls no signer callback until this succeeds for every input, so that a
    /// refused section releases no signature.
    fn signing_requests<A, E>(
        &self,
        tx: &TransactionData<A>,
        network: NetworkType,
    ) -> Result<Vec<PqSigningRequest>, SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        if !self.has_effects_of(tx) {
            return Err(SignerError::EffectsMismatch);
        }
        let sighashes = V7SignatureHashes::new(tx).map_err(SignerError::Sighash)?;
        // Every digest commits to every coin, so the coins' digest is computed once.
        let coins = self.coins();
        let spent = PqSpentOutputs::new(&coins);
        let mut requests = Vec::new();
        for (index, input) in self.inputs.iter().enumerate() {
            let digest = *sighashes
                .pq_signature_hash_with(index, &spent)
                .map_err(SignerError::Sighash)?
                .as_ref();
            if let Some(script_sig) = &input.script_sig {
                // Parsing and merging keep any signature in agreement with the
                // `scriptSig`, so verifying the `scriptSig` covers both.
                let checker = CallbackTransactionSignatureChecker {
                    sighash: &|_, _| Some(digest),
                    lock_time: i64::from(tx.lock_time()),
                    is_final: input.effective_sequence() == u32::MAX,
                };
                let spends =
                    input
                        .coin
                        .pq_output()
                        .verify_spend(network, &script_sig.0.0, &checker);
                if !matches!(spends, Ok(true)) {
                    return Err(SignerError::InvalidExistingSignature(index));
                }
                continue;
            }
            let public_key = input
                .single_key_public_key()
                .ok_or(SignerError::UnsupportedBody(index))?
                .to_vec();
            let parameters = input.coin.parameters();
            let request = PqSigningRequest::new(
                index,
                parameters,
                public_key,
                digest,
                signing_context(network, parameters),
            );
            match &input.signature {
                Some(signature) => request
                    .check(signature)
                    .map_err(|_| SignerError::InvalidExistingSignature(index))?,
                None => requests.push(request),
            }
        }
        Ok(requests)
    }

    /// Returns `true` if the PQ inputs and outputs of `tx` have exactly this section's
    /// effects: the same inputs, with the same sequence numbers, and the same outputs.
    fn has_effects_of<A: Authorization>(&self, tx: &TransactionData<A>) -> bool {
        let (inputs, outputs) = tx.pq_parts().map_or((&[][..], &[][..]), |parts| {
            (parts.inputs(), parts.outputs())
        });
        inputs.len() == self.inputs.len()
            && outputs.len() == self.outputs.len()
            && inputs.iter().zip(&self.inputs).all(|(txin, input)| {
                *txin.prevout() == input.outpoint() && txin.sequence() == input.effective_sequence()
            })
            && outputs
                .iter()
                .zip(&self.outputs)
                .all(|(txout, output)| *txout == output.txout)
    }
}

/// Errors that can occur while signing the PQ inputs of a PCZT.
#[derive(Debug)]
pub enum SignerError<E> {
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// The input at this index does not spend a single-key coin, so no one key signs it.
    UnsupportedBody(usize),
    /// The input at this index already has a signature or a `scriptSig` that does not
    /// spend its coin under the transaction's digest and the network's signing context.
    InvalidExistingSignature(usize),
    /// The signer callback failed.
    Signer(E),
    /// The signer callback returned a signature that is the wrong length or does not
    /// verify.
    Signature(PqSignatureError),
}

impl<E: fmt::Display> fmt::Display for SignerError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectsMismatch => {
                f.write_str("the transaction's PQ inputs and outputs do not match the PCZT's")
            }
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::UnsupportedBody(index) => {
                write!(f, "PQ input {index} does not spend a single-key coin")
            }
            Self::InvalidExistingSignature(index) => write!(
                f,
                "PQ input {index} has a signature or scriptSig that does not spend its coin"
            ),
            Self::Signer(e) => write!(f, "the PQ signer failed: {e}"),
            Self::Signature(e) => e.fmt(f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for SignerError<E> {}
