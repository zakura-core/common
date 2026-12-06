use core::fmt;

use transparent::{pq::output::signing_context, sighash::TransparentAuthorizingContext};
use zcash_protocol::consensus::NetworkType;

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
        mut sign: impl FnMut(&PqSigningRequest) -> Result<Option<alloc::vec::Vec<u8>>, E>,
    ) -> Result<(), SignerError<E>>
    where
        A: Authorization,
        A::TransparentAuth: TransparentAuthorizingContext,
    {
        if !self.has_effects_of(tx) {
            return Err(SignerError::EffectsMismatch);
        }
        let groups = self.groups().map_err(|_| SignerError::InvalidGroup)?;
        if network != NetworkType::Regtest && groups.iter().any(|group| !group.is_empty()) {
            return Err(SignerError::InvalidGroup);
        }
        let sighashes = V7SignatureHashes::new(tx).map_err(SignerError::Sighash)?;
        // Every digest commits to every coin, so the coins' digest is computed once.
        let coins = self.coins();
        let spent = PqSpentOutputs::new(&coins);
        for (index, input) in self.inputs.iter_mut().enumerate() {
            if input.is_follower(index) || input.signature.is_some() || input.script_sig.is_some() {
                continue;
            }
            let public_key = input
                .single_key_public_key()
                .ok_or(SignerError::UnsupportedBody(index))?
                .to_vec();
            let digest = sighashes
                .pq_authorization_hash(index, &groups[index], &spent)
                .map_err(SignerError::Sighash)?;
            let parameters = input.coin.parameters();
            let request = PqSigningRequest::new(
                index,
                parameters,
                public_key,
                *digest.as_ref(),
                signing_context(network, parameters),
                &groups[index],
            );
            if let Some(signature) = sign(&request).map_err(SignerError::Signer)? {
                request.check(&signature).map_err(SignerError::Signature)?;
                input.signature = Some(signature);
            }
        }
        Ok(())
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
                txin.group_first() == input.group_first()
                    && *txin.prevout() == input.outpoint()
                    && txin.sequence() == input.effective_sequence()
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
    /// The authorization group is malformed or inactive.
    InvalidGroup,
    /// The transaction's PQ inputs and outputs do not have this PCZT section's effects.
    EffectsMismatch,
    /// A signature digest could not be computed. The transaction is not v7, or its
    /// transparent previous outputs do not match its inputs.
    Sighash(SighashError),
    /// The input at this index does not spend a single-key coin, so no one key signs it.
    UnsupportedBody(usize),
    /// The signer callback failed.
    Signer(E),
    /// The signer callback returned a signature that is the wrong length or does not
    /// verify.
    Signature(PqSignatureError),
}

impl<E: fmt::Display> fmt::Display for SignerError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidGroup => f.write_str("invalid or inactive PQ authorization group"),
            Self::EffectsMismatch => {
                f.write_str("the transaction's PQ inputs and outputs do not match the PCZT's")
            }
            Self::Sighash(e) => write!(f, "cannot compute a PQ signature digest: {e}"),
            Self::UnsupportedBody(index) => {
                write!(f, "PQ input {index} does not spend a single-key coin")
            }
            Self::Signer(e) => write!(f, "the PQ signer failed: {e}"),
            Self::Signature(e) => e.fmt(f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for SignerError<E> {}
