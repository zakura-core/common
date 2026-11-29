use blake2b_simd::Hash as Blake2bHash;
use core::fmt;

use super::{
    Authorization, TransactionData, TxDigests, TxVersion, sighash_v4::v4_signature_hash,
    sighash_v5::v5_signature_hash, sighash_v7::v7_signature_hash, v7,
};
use ::sapling::bundle::GrothProofBytes;

use super::sighash_v6::v6_signature_hash;

/// The signature whose digest is being computed.
pub enum SignableInput<'a> {
    /// A Sapling or Orchard signature in a transaction before v7, which signs the
    /// transaction-wide digest with `SIGHASH_ALL`.
    Shielded,
    /// A signature on a transparent input. In a v7 transaction the input must sign
    /// individually: an input in a group has no digest of its own.
    Transparent(transparent::sighash::SignableInput<'a>),
    /// A Sapling, Orchard, or Ironwood signature in a v7 transaction, which commits to the
    /// bundle containing it and to its position there.
    V7Shielded {
        /// The bundle containing the signature.
        bundle_type: v7::ShieldedBundleType,
        /// Which signature in the bundle it is.
        signature: v7::ShieldedSignature,
    },
    /// The signatures that authorize a group of transparent inputs of a v7 transaction,
    /// a proposed extension to ZIP 248 (sighash variant 1): they commit to the positions
    /// of all the inputs of the group, which must be a group that the transaction's
    /// signing modes declare. See
    /// [`V7SignatureHashes::transparent_group_signature_hash`].
    V7TransparentGroup {
        /// The sighash type of the signature, which must be `SIGHASH_ALL`.
        hash_type: ::transparent::sighash::SighashType,
        /// The positions of the group's inputs among the transparent inputs, in strictly
        /// increasing order.
        positions: &'a [usize],
    },
}

impl SignableInput<'_> {
    pub fn hash_type(&self) -> u8 {
        match self {
            SignableInput::Shielded | SignableInput::V7Shielded { .. } => {
                ::transparent::sighash::SIGHASH_ALL
            }
            SignableInput::Transparent(input) => input.hash_type().encode(),
            SignableInput::V7TransparentGroup { hash_type, .. } => hash_type.encode(),
        }
    }
}

/// The hash types a signature may name in a post-quantum spend by a transaction of
/// `version`, for [`PqOutput::verify_spend`](::transparent::pq::output::PqOutput::verify_spend).
///
/// The answer follows the version's transparent signature digest. A v5 or v6 transaction
/// signs the ZIP 244 digest, which is defined for each of the six hash types. A v7
/// transaction signs a digest that does not depend on the hash type and is defined for
/// `SIGHASH_ALL` only, both for an input signed on its own (sighash variant 0 of ZIP 248)
/// and for a group of inputs signed together (variant 1).
///
/// Returns `None` for the versions before v5, in which a post-quantum output must not be
/// spent: a digest before ZIP 244 commits only to the script code it is handed, which for
/// a post-quantum spend is the revealed body, and not to the script of the output being
/// spent or to the amounts and scripts of the other inputs. Nothing here refuses such a
/// spend, so a caller that gets `None` must reject it.
///
/// Pass the result to `verify_spend` together with a digest callback for the same
/// transaction; the two are supplied separately, and a rule taken from one version with a
/// digest from another is not checked.
#[cfg(feature = "pq")]
pub fn pq_signed_hash_types(
    version: TxVersion,
) -> Option<::transparent::pq::output::SignedHashTypes> {
    use ::transparent::pq::output::SignedHashTypes;

    match version {
        TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => None,
        TxVersion::V5 | TxVersion::V6 => Some(SignedHashTypes::Zip244),
        TxVersion::V7 => Some(SignedHashTypes::AllOnly),
    }
}

#[cfg(all(test, feature = "pq"))]
mod pq_signed_hash_types_tests {
    use ::transparent::pq::output::SignedHashTypes;

    use super::{TxVersion, pq_signed_hash_types};

    /// Each transaction version maps to the rule its transparent digest supports, and the
    /// versions before v5 to none.
    #[test]
    fn every_transaction_version_has_its_rule() {
        for (version, expected) in [
            (TxVersion::Sprout(1), None),
            (TxVersion::Sprout(2), None),
            (TxVersion::V3, None),
            (TxVersion::V4, None),
            (TxVersion::V5, Some(SignedHashTypes::Zip244)),
            (TxVersion::V6, Some(SignedHashTypes::Zip244)),
            (TxVersion::V7, Some(SignedHashTypes::AllOnly)),
        ] {
            assert_eq!(pq_signed_hash_types(version), expected, "{version:?}");
        }
    }
}

/// An error in computing a signature digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SighashError {
    /// The signable input describes a signature of another transaction version: a
    /// [`SignableInput::V7Shielded`] or [`SignableInput::V7TransparentGroup`] signature
    /// in a transaction before v7, or a [`SignableInput::Shielded`] signature in a v7
    /// transaction.
    SignerVersionMismatch,
    /// A v7 signature with a transparent sighash type other than `SIGHASH_ALL`, which
    /// no sighash variant supports.
    UnsupportedHashType(u8),
    /// The signature's input, spend, or action is not in its bundle, or its position does
    /// not fit in the two bytes the v7 signature context allots to it.
    IndexOutOfRange,
    /// The transaction has no bundle of the type whose signature is requested.
    MissingBundle(v7::ShieldedBundleType),
    /// The transaction's transparent authorizing context does not describe one spent
    /// output per input, or the signer's spent output differs from it.
    SpentOutputMismatch,
    /// The transaction digests lack the parts of a v7 transaction, which
    /// [`TxIdDigester`](super::txid::TxIdDigester) computes for every v7 transaction.
    MissingV7Digests,
    /// The positions of a group of transparent inputs are fewer than two, or not in
    /// strictly increasing order.
    InvalidGroupPositions,
    /// The digest of a single transparent input was requested for an input whose signing
    /// mode puts it in a group. Its group's digest authorizes it instead: see
    /// [`V7SignatureHashes::transparent_group_signature_hash`].
    ///
    /// This is defence in depth, not what keeps a verifier that does not know about
    /// groups from accepting one: a script without a signature check requests no digest.
    /// Decoding does that, by rejecting groups unless asked to accept them
    /// ([`v7::GroupedAuthorization`]).
    InputInGroup,
    /// The positions given for a group are not exactly a group that the transaction's
    /// signing modes declare: an input among them is not in the group whose first input
    /// is the first of them, or the group has other inputs.
    UndeclaredGroup,
}

impl fmt::Display for SighashError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SignerVersionMismatch => {
                write!(f, "the signature belongs to another transaction version")
            }
            Self::UnsupportedHashType(t) => {
                write!(f, "v7 signatures cannot use sighash type {t:#04x}")
            }
            Self::IndexOutOfRange => write!(f, "the signed input is not in the transaction"),
            Self::MissingBundle(bundle) => {
                write!(f, "the transaction has no {bundle:?} bundle to sign")
            }
            Self::SpentOutputMismatch => {
                write!(f, "the spent outputs do not match the transparent inputs")
            }
            Self::MissingV7Digests => write!(f, "the digests lack the v7 transaction parts"),
            Self::InputInGroup => write!(
                f,
                "the input is in a group, which its group's digest authorizes"
            ),
            Self::UndeclaredGroup => write!(
                f,
                "the positions are not a group that the transaction declares"
            ),
            Self::InvalidGroupPositions => write!(
                f,
                "a group needs at least two input positions in strictly increasing order"
            ),
        }
    }
}

impl core::error::Error for SighashError {}

pub struct SignatureHash(pub(super) Blake2bHash);

pub use super::sighash_v7::{V7ShieldedSighashes, V7SignatureHashes};

impl AsRef<[u8; 32]> for SignatureHash {
    fn as_ref(&self) -> &[u8; 32] {
        self.0.as_ref().try_into().unwrap()
    }
}

/// Computes the signature hash for an input to a transaction, given
/// the full data of the transaction, the input being signed, and the
/// set of precomputed hashes produced in the construction of the
/// transaction ID.
///
/// For several v7 signatures on the same transaction, use [`V7SignatureHashes`]
/// to reuse the transaction ID and spent-output commitments.
///
/// Returns an error if `signable_input` cannot be signed in this transaction: see
/// [`SighashError`]. Before v7, only [`SignableInput::V7Shielded`] and
/// [`SignableInput::V7TransparentGroup`] are rejected.
pub fn signature_hash<
    TA: ::transparent::sighash::TransparentAuthorizingContext,
    SA: sapling::bundle::Authorization<SpendProof = GrothProofBytes, OutputProof = GrothProofBytes>,
    A: Authorization<SaplingAuth = SA, TransparentAuth = TA>,
>(
    tx: &TransactionData<A>,
    signable_input: &SignableInput,
    txid_parts: &TxDigests<Blake2bHash>,
) -> Result<SignatureHash, SighashError> {
    if tx.version != TxVersion::V7
        && matches!(
            signable_input,
            SignableInput::V7Shielded { .. } | SignableInput::V7TransparentGroup { .. }
        )
    {
        return Err(SighashError::SignerVersionMismatch);
    }
    Ok(SignatureHash(match tx.version {
        TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => {
            v4_signature_hash(tx, signable_input)
        }

        TxVersion::V5 => v5_signature_hash(tx, signable_input, txid_parts),

        TxVersion::V6 => v6_signature_hash(tx, signable_input, txid_parts),

        TxVersion::V7 => return v7_signature_hash(tx, signable_input, txid_parts),
    }))
}
