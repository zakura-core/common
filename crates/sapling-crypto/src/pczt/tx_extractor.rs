use core::fmt;

use rand::{CryptoRng, Rng};

use crate::{
    Bundle,
    bundle::{
        Authorization, Authorized, EffectsOnly, GrothProofBytes, OutputDescription,
        SignatureDigests, SpendDescription,
    },
};

use super::{Output, Spend};

impl super::Bundle {
    /// Extracts the effects of this PCZT bundle as a [regular `Bundle`].
    ///
    /// This is used by the Signer role to produce the transaction sighash.
    ///
    /// [regular `Bundle`]: crate::Bundle
    pub fn extract_effects<V: TryFrom<i64>>(
        &self,
    ) -> Result<Option<crate::Bundle<EffectsOnly, V>>, TxExtractorError> {
        self.to_tx_data(|_| Ok(()), |_| Ok(()), |_| Ok(()), |_| Ok(EffectsOnly))
    }

    /// Extracts a fully authorized [regular `Bundle`] from this PCZT bundle.
    ///
    /// This is used by the Transaction Extractor role to produce the final transaction.
    ///
    /// [regular `Bundle`]: crate::Bundle
    pub fn extract<V: TryFrom<i64>>(
        &self,
    ) -> Result<Option<crate::Bundle<Unbound, V>>, TxExtractorError> {
        self.to_tx_data(
            |spend| spend.zkproof.ok_or(TxExtractorError::MissingProof),
            |spend| {
                spend
                    .spend_auth_sig
                    .ok_or(TxExtractorError::MissingSpendAuthSig)
            },
            |output| output.zkproof.ok_or(TxExtractorError::MissingProof),
            |bundle| {
                Ok(Unbound {
                    bsk: bundle
                        .bsk
                        .ok_or(TxExtractorError::MissingBindingSignatureSigningKey)?,
                })
            },
        )
    }

    fn to_tx_data<A, V, E, F, G, H, I>(
        &self,
        spend_proof: F,
        spend_auth: G,
        output_proof: H,
        bundle_auth: I,
    ) -> Result<Option<crate::Bundle<A, V>>, E>
    where
        A: Authorization,
        E: From<TxExtractorError>,
        F: Fn(&Spend) -> Result<<A as Authorization>::SpendProof, E>,
        G: Fn(&Spend) -> Result<<A as Authorization>::AuthSig, E>,
        H: Fn(&Output) -> Result<<A as Authorization>::OutputProof, E>,
        I: FnOnce(&Self) -> Result<A, E>,
        V: TryFrom<i64>,
    {
        let spends = self
            .spends
            .iter()
            .map(|spend| {
                Ok(SpendDescription::from_parts(
                    spend.cv.clone(),
                    self.anchor.inner(),
                    spend.nullifier,
                    spend.rk,
                    spend_proof(spend)?,
                    spend_auth(spend)?,
                ))
            })
            .collect::<Result<_, E>>()?;

        let outputs = self
            .outputs
            .iter()
            .map(|output| {
                Ok(OutputDescription::from_parts(
                    output.cv.clone(),
                    output.cmu,
                    output.ephemeral_key.clone(),
                    output.enc_ciphertext,
                    output.out_ciphertext,
                    output_proof(output)?,
                ))
            })
            .collect::<Result<_, E>>()?;

        let value_balance = i64::try_from(self.value_sum)
            .ok()
            .and_then(|v| v.try_into().ok())
            .ok_or(TxExtractorError::ValueSumOutOfRange)?;

        let authorization = bundle_auth(self)?;

        Ok(Bundle::from_parts(
            spends,
            outputs,
            value_balance,
            authorization,
        ))
    }
}

/// Errors that can occur while extracting a regular Sapling bundle from a PCZT bundle.
#[derive(Debug)]
#[non_exhaustive]
pub enum TxExtractorError {
    /// The Transaction Extractor role requires `bsk` to be set.
    MissingBindingSignatureSigningKey,
    /// The Transaction Extractor role requires all `zkproof` fields to be set.
    MissingProof,
    /// The Transaction Extractor role requires all `spend_auth_sig` fields to be set.
    MissingSpendAuthSig,
    /// The value sum does not fit into a `valueBalance`.
    ValueSumOutOfRange,
}

impl fmt::Display for TxExtractorError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            TxExtractorError::MissingBindingSignatureSigningKey => {
                write!(f, "`bsk` must be set for the Transaction Extractor role")
            }
            TxExtractorError::MissingProof => write!(
                f,
                "`zkproof` fields must all be set for the Transaction Extractor role"
            ),
            TxExtractorError::MissingSpendAuthSig => write!(
                f,
                "`spend_auth_sig` fields must all be set for the Transaction Extractor role"
            ),
            TxExtractorError::ValueSumOutOfRange => {
                write!(f, "value sum does not fit into a `valueBalance`")
            }
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for TxExtractorError {}

/// Authorizing data for a bundle of actions that is just missing a binding signature.
#[derive(Debug)]
pub struct Unbound {
    bsk: redjubjub::SigningKey<redjubjub::Binding>,
}

impl Authorization for Unbound {
    type SpendProof = GrothProofBytes;
    type OutputProof = GrothProofBytes;
    type AuthSig = redjubjub::Signature<redjubjub::SpendAuth>;
}

impl<V> crate::Bundle<Unbound, V> {
    /// Verifies every `spend_auth_sig` against its digest, and then binds the bundle.
    ///
    /// `sighashes` are the digests the bundle's signatures sign:
    /// [`SignatureDigests::shared`] for a transaction before v7, whose signatures all sign
    /// one digest, or [`SignatureDigests::per_signature`] for a v7 transaction
    /// ([ZIP 248]), where each spend authorization signature and the binding signature
    /// sign their own digests.
    ///
    /// Returns [`BindingError::SignatureDigestCount`] if per-signature digests describe
    /// another number of spends, and [`BindingError::InvalidSpendAuthSig`] if a
    /// `spend_auth_sig` does not verify against its digest.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    pub fn apply_binding_signature<R: Rng + CryptoRng>(
        self,
        sighashes: SignatureDigests,
        rng: R,
    ) -> Result<crate::Bundle<Authorized, V>, BindingError> {
        let digests = sighashes
            .for_bundle(self.shielded_spends().len())
            .map_err(|e| BindingError::SignatureDigestCount {
                expected: e.expected,
                actual: e.actual,
            })?;
        if let Some(index) = self
            .shielded_spends()
            .iter()
            .zip(&digests.spend_auth)
            .position(|(spend, sighash)| {
                spend.rk().verify(sighash, spend.spend_auth_sig()).is_err()
            })
        {
            return Err(BindingError::InvalidSpendAuthSig { index });
        }
        let binding = digests.binding;
        Ok(self.map_authorization(
            &mut (),
            |_, p| p,
            |_, p| p,
            |_, s| s,
            |_, Unbound { bsk }| Authorized {
                binding_sig: bsk.sign(rng, &binding),
            },
        ))
    }
}

/// Errors that can occur while binding a Sapling bundle in the Transaction Extractor role.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum BindingError {
    /// Per-signature digests describe a bundle with another number of spends.
    SignatureDigestCount {
        /// The number of spends in the bundle.
        expected: usize,
        /// The number of spend authorization digests supplied.
        actual: usize,
    },
    /// The spend authorization signature of the spend at `index` does not verify against
    /// its digest.
    InvalidSpendAuthSig {
        /// The position of the spend in the bundle.
        index: usize,
    },
}

impl fmt::Display for BindingError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            BindingError::SignatureDigestCount { expected, actual } => write!(
                f,
                "{actual} spend authorization digests were supplied for a bundle with {expected} spends"
            ),
            BindingError::InvalidSpendAuthSig { index } => write!(
                f,
                "the `spend_auth_sig` of spend {index} does not verify against its digest"
            ),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for BindingError {}
