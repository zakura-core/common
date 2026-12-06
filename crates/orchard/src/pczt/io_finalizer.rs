use core::fmt;

use alloc::vec::Vec;

use rand::{CryptoRng, Rng};

use crate::{
    ValuePool,
    bundle::{DigestMismatch, SignatureDigests},
    keys::SpendAuthorizingKey,
    primitives::redpallas,
    value::{ValueCommitTrapdoor, ValueCommitment},
};

use super::{SignerError, VerifyError};

impl super::Bundle {
    /// Finalizes the IO for this bundle.
    ///
    /// If the bundle disables cross-address transfers, the structural restriction is
    /// first checked with [`Bundle::verify_cross_address_restriction`] (which requires
    /// the spend and output `recipient` fields to be set); on failure the bundle is
    /// left unmodified.
    ///
    /// [`Bundle::verify_cross_address_restriction`]: super::Bundle::verify_cross_address_restriction
    ///
    /// `sighashes` are the digests the bundle's signatures sign:
    /// [`SignatureDigests::shared`] for a transaction before v7, whose signatures all sign
    /// one digest, or [`SignatureDigests::per_signature_for_pool`] for a v7 transaction
    /// ([ZIP 248]), where each dummy spend signs the digest of its action's position.
    ///
    /// Returns [`IoFinalizerError::SignatureDigestCount`] or
    /// [`IoFinalizerError::SignatureDigestPool`], leaving the bundle unchanged, if
    /// per-signature digests describe another number of actions or another pool.
    ///
    /// Untagged per-signature digests return [`IoFinalizerError::MissingSignatureDigestPool`].
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    pub fn finalize_io<R: Rng + CryptoRng>(
        &mut self,
        sighashes: SignatureDigests,
        mut rng: R,
    ) -> Result<(), IoFinalizerError> {
        // A bundle that disables cross-address transfers can never be proven or mined
        // if any action violates the structural restriction; fail before mutating
        // anything.
        self.verify_cross_address_restriction()
            .map_err(IoFinalizerError::CrossAddressRestriction)?;
        let pool = self.bundle_version.value_pool();
        if sighashes.is_untagged_per_signature() {
            return Err(IoFinalizerError::MissingSignatureDigestPool { expected: pool });
        }
        let digests = sighashes
            .for_bundle(pool, self.actions.len())
            .map_err(|e| match e {
                DigestMismatch::Count { expected, actual } => {
                    IoFinalizerError::SignatureDigestCount { expected, actual }
                }
                DigestMismatch::Pool { expected, actual } => {
                    IoFinalizerError::SignatureDigestPool { expected, actual }
                }
            })?;

        // Compute the transaction binding signing key.
        let rcvs = self
            .actions
            .iter()
            .map(|a| {
                a.rcv
                    .as_ref()
                    .ok_or(IoFinalizerError::MissingValueCommitTrapdoor)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let bsk = rcvs.into_iter().sum::<ValueCommitTrapdoor>().into_bsk();

        // Verify that bsk and bvk are consistent.
        let bvk = (self
            .actions
            .iter()
            .map(|a| a.cv_net())
            .sum::<ValueCommitment>()
            - ValueCommitment::derive_public(self.value_sum))
        .into_bvk();
        if redpallas::VerificationKey::from(&bsk) != bvk {
            return Err(IoFinalizerError::ValueCommitMismatch);
        }
        self.bsk = Some(bsk);

        // Add signatures to dummy spends.
        for (action, sighash) in self.actions.iter_mut().zip(digests.spend_auth) {
            // The `Option::take` ensures we don't have any spend authorizing keys in the
            // PCZT after the IO Finalizer has run.
            if let Some(sk) = action.spend.dummy_sk.take() {
                let ask = SpendAuthorizingKey::from(&sk);
                action
                    .sign(sighash, &ask, &mut rng)
                    .map_err(IoFinalizerError::DummySignature)?;
            }
        }

        Ok(())
    }
}

/// Errors that can occur while finalizing the I/O for a PCZT bundle.
#[derive(Debug)]
#[non_exhaustive]
pub enum IoFinalizerError {
    /// The bundle does not satisfy the cross-address restriction, or is missing the
    /// `recipient` fields needed to check it.
    CrossAddressRestriction(VerifyError),
    /// An error occurred while signing a dummy spend.
    DummySignature(SignerError),
    /// The IO Finalizer role requires all `rcv` fields to be set.
    MissingValueCommitTrapdoor,
    /// The per-signature digests have no pool tag.
    MissingSignatureDigestPool {
        /// The pool of the bundle being signed.
        expected: ValuePool,
    },
    /// Per-signature digests describe a bundle with another number of actions.
    SignatureDigestCount {
        /// The number of actions in the bundle.
        expected: usize,
        /// The number of spend authorization digests supplied.
        actual: usize,
    },
    /// Per-signature digests commit to another pool than the bundle's.
    SignatureDigestPool {
        /// The bundle's pool.
        expected: ValuePool,
        /// The pool the digests commit to.
        actual: ValuePool,
    },
    /// The `cv_net`, `rcv`, and `value_sum` values within the Orchard bundle are
    /// inconsistent.
    ValueCommitMismatch,
}

impl fmt::Display for IoFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IoFinalizerError::CrossAddressRestriction(e) => {
                write!(
                    f,
                    "The bundle does not satisfy the cross-address restriction: {e}"
                )
            }
            IoFinalizerError::DummySignature(e) => {
                write!(f, "An error occurred while signing a dummy spend: {e}")
            }
            IoFinalizerError::MissingValueCommitTrapdoor => write!(
                f,
                "The IO Finalizer role requires all `rcv` fields to be set"
            ),
            IoFinalizerError::MissingSignatureDigestPool { expected } => write!(
                f,
                "the signature digests must specify the {expected:?} pool"
            ),
            IoFinalizerError::SignatureDigestCount { expected, actual } => write!(
                f,
                "{actual} spend authorization digests were supplied for a bundle with {expected} actions"
            ),
            IoFinalizerError::SignatureDigestPool { expected, actual } => write!(
                f,
                "the signature digests are for the {actual:?} pool, but the bundle is in the {expected:?} pool"
            ),
            IoFinalizerError::ValueCommitMismatch => write!(
                f,
                "`cv_net`, `rcv`, and `value_sum` within the Orchard bundle are inconsistent."
            ),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for IoFinalizerError {}
