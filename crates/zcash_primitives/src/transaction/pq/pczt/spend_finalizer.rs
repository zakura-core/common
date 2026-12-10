use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use transparent::sighash::TransparentAuthorizingContext;

use crate::transaction::{
    Authorization, TransactionData,
    builder::PqSigningRequest,
    sighash::{SighashError, V7SignatureHashes},
};

impl super::Bundle {
    /// Writes the `scriptSig` of each input. This is the Spend Finalizer role.
    ///
    /// `tx` is the transaction's effects, extracted from the same PCZT, as for the Signer
    /// ([`Self::sign`]). The Spend Finalizer computes each input's PQ signature digest from
    /// it and uses only the signatures that verify against that digest: a section received
    /// from a Combiner may hold a signature that no Signer checked, and a threshold
    /// `scriptSig` that used it in place of a valid one would fail the spend.
    ///
    /// Each input that has no `scriptSig` yet must spend a single-key or threshold coin and
    /// have a valid signature from as many of its keys as the body requires. For a
    /// single-key coin the `scriptSig` pushes the signature, then the committed script. For
    /// a threshold coin it holds one argument per key in reverse key order: a valid
    /// signature for exactly as many keys as the threshold requires, taken in key order,
    /// and an empty item for every other key, then the committed script. One signature
    /// more than the threshold would make the count exceed it and fail the spend.
    ///
    /// This then clears the signatures and key origins, which the `scriptSig` no longer
    /// needs. The coin stays, so that a Transaction Extractor can verify the spend. An
    /// existing `scriptSig` is kept as it is: a Signer verifies it, and
    /// [`PreparedPqInputs::verify`] checks the extracted transaction.
    ///
    /// Returns an error, and changes nothing, if `tx` does not have this section's effects,
    /// a digest cannot be computed, or an input has too few valid signatures or spends a
    /// coin that is neither single-key nor a threshold.
    ///
    /// [`PreparedPqInputs::verify`]: crate::transaction::pq::PreparedPqInputs::verify
    pub fn finalize_spends<A>(&mut self, tx: &TransactionData<A>) -> Result<(), SpendFinalizerError>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        if !self.has_effects_of(tx) {
            return Err(SpendFinalizerError::EffectsMismatch);
        }
        let coins = self.coins();
        let sighashes = V7SignatureHashes::new(tx, &coins).map_err(SpendFinalizerError::Sighash)?;
        let mut script_sigs = Vec::with_capacity(self.inputs.len());
        for (index, input) in self.inputs.iter().enumerate() {
            if input.script_sig.is_some() {
                script_sigs.push(None);
                continue;
            }
            if input.signing_keys().is_none() {
                return Err(SpendFinalizerError::UnsupportedBody(index));
            }
            let digest = *sighashes
                .pq_signature_hash(index)
                .map_err(SpendFinalizerError::Sighash)?
                .as_ref();
            let parameters = input.coin.parameters();
            let valid: BTreeMap<Vec<u8>, Vec<u8>> = input
                .partial_signatures
                .iter()
                .filter(|(public_key, signature)| {
                    PqSigningRequest::new(index, parameters, public_key.to_vec(), digest)
                        .check(signature)
                        .is_ok()
                })
                .map(|(public_key, signature)| (public_key.clone(), signature.clone()))
                .collect();
            let script_sig = input
                .script_sig_from(&valid)
                .ok_or(SpendFinalizerError::MissingSignature(index))?;
            script_sigs.push(Some(script_sig));
        }
        for (input, script_sig) in self.inputs.iter_mut().zip(script_sigs) {
            if let Some(script_sig) = script_sig {
                input.script_sig = Some(script_sig);
            }
            input.partial_signatures.clear();
            input.key_origins.clear();
        }
        Ok(())
    }
}

/// Errors that can occur while finalizing the PQ inputs of a PCZT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendFinalizerError {
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// The input at this index has no `scriptSig`, and fewer of its keys have a valid
    /// signature than its body requires.
    MissingSignature(usize),
    /// The input at this index spends a coin that is neither single-key nor a threshold.
    UnsupportedBody(usize),
}

impl fmt::Display for SpendFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectsMismatch => {
                f.write_str("the transaction's PQ inputs and outputs do not match the PCZT's")
            }
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::MissingSignature(index) => {
                write!(
                    f,
                    "PQ input {index} has fewer valid signatures than it requires"
                )
            }
            Self::UnsupportedBody(index) => write!(
                f,
                "PQ input {index} spends a coin that is neither single-key nor a threshold"
            ),
        }
    }
}

impl core::error::Error for SpendFinalizerError {}
