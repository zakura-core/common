use core::fmt;

use alloc::vec::Vec;
use rand::{CryptoRng, Rng};

use crate::{
    bundle::SignatureDigests,
    value::{CommitmentSum, TrapdoorSum},
};

use super::SignerError;

impl super::Bundle {
    /// Finalizes the IO for this bundle.
    ///
    /// `sighashes` are the digests the bundle's signatures sign: a `[u8; 32]` for a
    /// transaction before v7, whose signatures all sign one digest, or
    /// [`SignatureDigests::per_signature`] for a v7 transaction ([ZIP 248]), where each
    /// dummy spend signs the digest of its own position.
    ///
    /// Returns [`IoFinalizerError::SignatureDigestCount`], leaving the bundle unchanged,
    /// if per-signature digests describe another number of spends.
    ///
    /// Returns [`IoFinalizerError::IncompatibleSignatureDigests`] before modifying the bundle
    /// if the supplied digests cannot be converted for this shielded protocol.
    ///
    /// [ZIP 248]: https://zips.z.cash/zip-0248
    pub fn finalize_io<R: Rng + CryptoRng>(
        &mut self,
        sighashes: impl TryInto<SignatureDigests>,
        mut rng: R,
    ) -> Result<(), IoFinalizerError> {
        let digests = sighashes
            .try_into()
            .map_err(|_| IoFinalizerError::IncompatibleSignatureDigests)?
            .for_bundle(self.spends.len())
            .map_err(|e| IoFinalizerError::SignatureDigestCount {
                expected: e.expected,
                actual: e.actual,
            })?;

        // Compute the transaction binding signing key.
        let bsk = {
            let spend_rcvs = self
                .spends
                .iter()
                .map(|spend| {
                    spend
                        .rcv
                        .as_ref()
                        .ok_or(IoFinalizerError::MissingValueCommitTrapdoor)
                })
                .collect::<Result<Vec<_>, _>>()?;

            let output_rcvs = self
                .outputs
                .iter()
                .map(|output| {
                    output
                        .rcv
                        .as_ref()
                        .ok_or(IoFinalizerError::MissingValueCommitTrapdoor)
                })
                .collect::<Result<Vec<_>, _>>()?;

            let spends: TrapdoorSum = spend_rcvs.into_iter().sum();
            let outputs: TrapdoorSum = output_rcvs.into_iter().sum();
            (spends - outputs).into_bsk()
        };

        // Verify that bsk and bvk are consistent.
        let bvk = {
            let spends = CommitmentSum::try_sum(self.spends.iter().map(|spend| spend.cv()))
                .ok_or(IoFinalizerError::ValueCommitMismatch)?;
            let outputs = CommitmentSum::try_sum(self.outputs.iter().map(|output| output.cv()))
                .ok_or(IoFinalizerError::ValueCommitMismatch)?;
            (spends - outputs).into_bvk(
                i64::try_from(self.value_sum).map_err(|_| IoFinalizerError::InvalidValueSum)?,
            )
        };
        if redjubjub::VerificationKey::from(&bsk) != bvk {
            return Err(IoFinalizerError::ValueCommitMismatch);
        }
        self.bsk = Some(bsk);

        // Add signatures to dummy spends.
        for (spend, sighash) in self.spends.iter_mut().zip(digests.spend_auth) {
            // The `Option::take` ensures we don't have any spend authorizing keys in the
            // PCZT after the IO Finalizer has run.
            if let Some(ask) = spend.dummy_ask.take() {
                spend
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
    /// An error occurred while signing a dummy spend.
    DummySignature(SignerError),
    /// The `value_sum` field is too large for a `valueBalance`.
    InvalidValueSum,
    /// The IO Finalizer role requires all `rcv` fields to be set.
    MissingValueCommitTrapdoor,
    /// The supplied digests could not be converted for this shielded signature protocol.
    IncompatibleSignatureDigests,
    /// Per-signature digests describe a bundle with another number of spends.
    SignatureDigestCount {
        /// The number of spends in the bundle.
        expected: usize,
        /// The number of spend authorization digests supplied.
        actual: usize,
    },
    /// The `cv`, `rcv`, and `value_sum` values within the Sapling bundle are
    /// inconsistent.
    ValueCommitMismatch,
}

impl fmt::Display for IoFinalizerError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            IoFinalizerError::DummySignature(e) => {
                write!(f, "an error occurred while signing a dummy spend: {e}")
            }
            IoFinalizerError::InvalidValueSum => {
                write!(f, "the `value_sum` field is too large for a `valueBalance`")
            }
            IoFinalizerError::MissingValueCommitTrapdoor => write!(
                f,
                "the IO Finalizer role requires all `rcv` fields to be set"
            ),
            IoFinalizerError::IncompatibleSignatureDigests => f.write_str(
                "the supplied signature digests are incompatible with this shielded protocol",
            ),
            IoFinalizerError::SignatureDigestCount { expected, actual } => write!(
                f,
                "{actual} spend authorization digests were supplied for a bundle with {expected} spends"
            ),
            IoFinalizerError::ValueCommitMismatch => write!(
                f,
                "`cv`, `rcv`, and `value_sum` within the Sapling bundle are inconsistent"
            ),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for IoFinalizerError {}
