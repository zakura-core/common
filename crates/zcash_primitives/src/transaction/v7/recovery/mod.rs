//! Opt-in NU9 recovery transactions. Each mechanism checks its own bundle
//! combination and balance equation before attaching proofs.

use alloc::vec;
use core::fmt;
use corez::io;
use zcash_protocol::{
    consensus::BranchId,
    value::{ZatBalance, Zatoshis},
};

use super::{
    BundleId, BundleType, Envelope, Header, MAX_V7_EXPIRY_HEIGHT, PqParts, PqTxOut, V7Fields,
    ValuePoolDelta, bonsai_joinsplit, sapling_recovery, transaction,
};
use crate::transaction::{Authorized, Transaction, TransactionData, TxVersion};

#[cfg(feature = "recovery-verification")]
mod verification;
#[cfg(feature = "recovery-verification")]
pub use verification::RecoveryVerifier;

#[cfg(test)]
pub(super) mod tests;

/// Why a recovery transaction is malformed.
#[derive(Debug)]
pub enum Error {
    /// The transaction is not in the NU9 branch.
    Branch,
    /// A payload does not decode, or has bytes left over.
    Encoding(io::Error),
    /// Unexpected maps or bundle identifiers.
    Bundles,
    /// No JoinSplit, or one of a size that this kind of transaction does not have.
    Size,
    /// A nullifier is repeated within its pool. This includes those of unused inputs.
    DuplicateNullifier,
    /// The value that leaves the pools is not the fee.
    Balance,
    /// Expiry exceeds the limit.
    Expiry,
    /// There is not exactly one nonempty proof for each statement.
    Proofs,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Branch => f.write_str("the NU9 branch is required"),
            Error::Encoding(error) => write!(f, "invalid bundle payload: {error}"),
            Error::Bundles => f.write_str("unexpected bundles"),
            Error::Size => f.write_str("unsupported JoinSplit size"),
            Error::DuplicateNullifier => f.write_str("repeated nullifier"),
            Error::Balance => f.write_str("the value balances do not pay the fee"),
            Error::Expiry => f.write_str("expiry height out of range"),
            Error::Proofs => f.write_str("missing or extra proofs"),
        }
    }
}

impl core::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Error::Encoding(error)
    }
}

impl From<Error> for io::Error {
    fn from(error: Error) -> Self {
        match error {
            Error::Encoding(error) => error,
            error => io::Error::new(io::ErrorKind::InvalidData, error),
        }
    }
}

impl Transaction {
    /// Decode a complete V7 envelope, explicitly including experimental NU9
    /// recovery. The ordinary [Self::read] path continues to reject recovery.
    ///
    /// This checks structure, not proofs or network activation. A node must
    /// separately require Regtest activation at the candidate height and check
    /// the branch, anchors, spent nullifiers and proofs before admission.
    pub fn from_v7_envelope_with_recovery(envelope: Envelope) -> io::Result<Self> {
        if envelope
            .effect_bundle(BundleType::SAPLING)
            .is_some_and(|b| b.bundle == BundleId::SAPLING_RECOVERY)
        {
            return sapling_recovery::read(envelope);
        }
        if envelope
            .effect_bundle(BundleType::IRONWOOD)
            .is_some_and(|b| b.bundle == BundleId::BONSAI_JOINSPLIT)
        {
            return Ok(bonsai_joinsplit::read(&envelope)?);
        }
        transaction::from_envelope(envelope, None)?.freeze()
    }
}

/// Set up the common header and public deltas. The caller supplies the
/// shielded bundles before computing the transaction ID or attaching proofs.
pub(super) fn transaction_data(
    header: Header,
    fee: Zatoshis,
    output: Option<PqTxOut>,
) -> Result<TransactionData<Authorized>, Error> {
    if header.consensus_branch_id != u32::from(BranchId::Nu9) {
        return Err(Error::Branch);
    }
    if header.expiry_height > MAX_V7_EXPIRY_HEIGHT {
        return Err(Error::Expiry);
    }
    let mut fields = V7Fields::default();
    fields.value_deltas.fee = -ZatBalance::from(fee);
    let pq = output.map(|out| {
        fields.value_deltas.transparent = -ZatBalance::from(out.value());
        PqParts::from_parts(vec![], vec![out])
    });
    Ok(TransactionData {
        version: TxVersion::V7,
        branch: BranchId::Nu9.into(),
        lock_time: 0,
        expiry_height: header.expiry_height.into(),
        transparent_bundle: None,
        sprout_bundle: None,
        sapling_bundle: None,
        orchard_bundle: None,
        ironwood_bundle: None,
        v7: Some(fields),
        pq,
    })
}

pub(super) fn fee(envelope: &Envelope) -> Result<Zatoshis, Error> {
    envelope
        .value_pool_delta(BundleType::FEE)
        .checked_neg()
        .and_then(|n| Zatoshis::from_nonnegative_i64(n).ok())
        .ok_or(Error::Balance)
}

/// Reject missing, additional or mismatched deltas before returning typed data.
pub(super) fn check_deltas(
    data: &TransactionData<Authorized>,
    deltas: &[ValuePoolDelta],
) -> Result<(), Error> {
    if data.value_pool_deltas().as_deref() == Some(deltas) {
        Ok(())
    } else {
        Err(Error::Balance)
    }
}
