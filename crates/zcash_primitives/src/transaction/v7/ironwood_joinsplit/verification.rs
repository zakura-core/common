//! Verify the proof using only the decoded transaction and the spending-key JoinSplit verifying key.
use super::{BundleType, Transaction};
use crate::transaction::sighash_v7::ironwood_joinsplit_digest;
use alloc::vec::Vec;
use orchard::{
    circuit::{
        RecoveryAnchor,
        ironwood_joinsplit::{SpendingKeyJoinSplitKey, SpendingKeyJoinSplitStatement},
    },
    note::{ExtractedNoteCommitment, Nullifier},
};

impl Transaction {
    /// Reconstruct the public statement from the wire data. The caller still
    /// checks network activation, root eligibility, spent nullifiers and fees.
    /// In particular, a proof with only filler inputs does not establish that
    /// its root belongs to the chain or that its fee meets admission policy.
    pub fn verify<const N: usize>(&self, key: &SpendingKeyJoinSplitKey<N>) -> bool {
        self.payment_statement().is_some_and(|statement| {
            key.verify_bytes(
                &statement,
                &ironwood_joinsplit_digest(self.txid()),
                self.proof(),
            )
        })
    }

    fn payment_statement<const N: usize>(&self) -> Option<SpendingKeyJoinSplitStatement<N>> {
        let pairs = self.pairs();
        if pairs.len() != N {
            return None;
        }
        let mut nullifiers = Vec::with_capacity(N);
        let mut commitments = Vec::with_capacity(N);
        for pair in pairs {
            nullifiers.push(Option::<Nullifier>::from(Nullifier::from_bytes(
                &pair.nullifier,
            ))?);
            commitments.push(Option::<ExtractedNoteCommitment>::from(
                ExtractedNoteCommitment::from_bytes(&pair.cmx),
            )?);
        }
        Some(SpendingKeyJoinSplitStatement {
            anchor: RecoveryAnchor::from_bytes(self.anchor()),
            nullifiers: nullifiers.try_into().ok()?,
            commitments: commitments.try_into().ok()?,
            value_balance: self.envelope().value_pool_delta(BundleType::IRONWOOD),
        })
    }
}
