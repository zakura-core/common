//! Verify every proof against the same transaction effects.
#[cfg(feature = "closed-pool-verification")]
use super::closed::{self, Verifier};
use super::{JoinSplit, RecoveryBundles, Transaction};
use crate::transaction::sighash_v7::ironwood_joinsplit_digest;
use alloc::vec::Vec;
use orchard::{
    circuit::{
        RecoveryAnchor,
        ironwood_joinsplit::{SpendingKeyJoinSplitKey, SpendingKeyJoinSplitStatement},
    },
    note::{ExtractedNoteCommitment, Nullifier},
};
use zcash_protocol::TxId;

#[cfg(feature = "closed-pool-verification")]
impl RecoveryBundles<'_> {
    pub(super) fn verify_withdrawal(
        &self,
        id: TxId,
        source: Verifier<'_>,
        iw: &SpendingKeyJoinSplitKey<2>,
    ) -> bool {
        let Some(w) = self.withdrawal() else {
            return false;
        };
        let digest = ironwood_joinsplit_digest(id);
        let valid = match (w.bundle(), source) {
            (closed::SAPLING, Verifier::Sapling(k)) => k.verify(w.statement(), digest, w.proof),
            (closed::ORCHARD, Verifier::Orchard(k)) => k.verify(w.statement(), digest, w.proof),
            _ => false,
        };
        valid && self.joinsplit().verify(id, iw)
    }
}

impl Transaction {
    /// Reconstruct the public statement from the wire data. The caller still
    /// checks network activation, root eligibility, spent nullifiers and fees.
    /// In particular, a proof with only filler inputs does not establish that
    /// its root belongs to the chain or that its fee meets admission policy.
    pub fn verify<const N: usize>(&self, key: &SpendingKeyJoinSplitKey<N>) -> bool {
        RecoveryBundles::parse(self.envelope())
            .is_ok_and(|b| b.withdrawal().is_none() && b.joinsplit().verify(self.txid(), key))
    }
}

impl JoinSplit<'_> {
    pub(super) fn verify<const N: usize>(
        &self,
        id: TxId,
        key: &SpendingKeyJoinSplitKey<N>,
    ) -> bool {
        self.payment_statement().is_some_and(|statement| {
            key.verify_bytes(&statement, &ironwood_joinsplit_digest(id), self.proof)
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
            value_balance: self.value_balance(),
        })
    }
}
