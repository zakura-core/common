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
            (closed::SAPLING, Verifier::Sapling(k)) => k.verify(w.statement(), digest, w.proof()),
            (closed::ORCHARD, Verifier::Orchard(k)) => k.verify(w.statement(), digest, w.proof()),
            _ => false,
        };
        valid && self.joinsplit().verify(id, iw)
    }
}

/// Verifying keys for the complete recovery transaction.
#[non_exhaustive]
pub enum RecoveryVerifier<'a> {
    /// A two-pair standalone JoinSplit.
    Two(&'a SpendingKeyJoinSplitKey<2>),
    /// A five-pair standalone JoinSplit.
    Five(&'a SpendingKeyJoinSplitKey<5>),
    /// A withdrawal from one closed pool into Ironwood.
    #[cfg(feature = "closed-pool-verification")]
    Withdrawal(Verifier<'a>, &'a SpendingKeyJoinSplitKey<2>),
}

impl crate::transaction::Transaction {
    /// Verify the complete recovery proof set against this transaction's
    /// effects. Returns false for an ordinary transaction or mismatched keys.
    /// The caller must separately check Regtest activation and chain state.
    pub fn verify_recovery(&self, keys: RecoveryVerifier<'_>) -> bool {
        self.recovery_bundles()
            .is_some_and(|bundles| bundles.verify(self.txid(), keys))
    }
}

impl RecoveryBundles<'_> {
    pub(super) fn verify(&self, id: TxId, keys: RecoveryVerifier<'_>) -> bool {
        match (self.withdrawal(), keys) {
            (None, RecoveryVerifier::Two(k)) => self.joinsplit().verify(id, k),
            (None, RecoveryVerifier::Five(k)) => self.joinsplit().verify(id, k),
            #[cfg(feature = "closed-pool-verification")]
            (Some(_), RecoveryVerifier::Withdrawal(source, iw)) => {
                self.verify_withdrawal(id, source, iw)
            }
            _ => false,
        }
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
            key.verify_bytes(&statement, &ironwood_joinsplit_digest(id), self.proof())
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

/// Exercise the typed reader with the exact bytes produced by the wallet.
/// Reuse the keys and proofs built by the existing prover round trips.
#[cfg(all(test, feature = "ironwood-joinsplit-transaction"))]
pub(super) fn check_typed_proof<'a>(bytes: &[u8], keys: impl Fn() -> RecoveryVerifier<'a>) {
    use super::Envelope;
    use crate::transaction::Transaction;
    let read = Transaction::from_v7_envelope_with_recovery;
    let envelope = Envelope::read(bytes).unwrap();
    let tx = read(envelope.clone()).unwrap();
    tx.check_v7_transaction_rules().unwrap();
    assert!(tx.verify_recovery(keys()));
    let mut written = Vec::new();
    tx.write(&mut written).unwrap();
    assert_eq!(written, bytes);
    let (mut h, mut d, e, a) = envelope.into_parts();
    for i in 0..a.len() {
        let mut proofs = a.clone();
        proofs[i].data[0] ^= 1;
        let changed = read(Envelope::new(h, d.clone(), e.clone(), proofs).unwrap()).unwrap();
        assert_eq!(changed.txid(), tx.txid());
        assert_ne!(changed.auth_commitment(), tx.auth_commitment());
        assert!(!changed.verify_recovery(keys()));
    }
    h.expiry_height += 1;
    let changed = read(Envelope::new(h, d.clone(), e.clone(), a.clone()).unwrap()).unwrap();
    assert_ne!(changed.txid(), tx.txid());
    assert!(!changed.verify_recovery(keys()));
    h.expiry_height -= 1;
    let fee = d.len() - 1;
    d[fee].value = core::num::NonZeroI64::new(d[fee].value.get() - 1).unwrap();
    d[fee - 1].value = core::num::NonZeroI64::new(d[fee - 1].value.get() + 1).unwrap();
    let changed = read(Envelope::new(h, d, e, a).unwrap()).unwrap();
    assert_ne!(changed.txid(), tx.txid());
    assert!(!changed.verify_recovery(keys()));
}
