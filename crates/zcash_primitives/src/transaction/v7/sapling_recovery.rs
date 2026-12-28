//! A NU9 Sapling withdrawal funds exactly one PQ transparent output and the fee.
//!
//! The Sapling proof covers the frozen root, both nullifiers and the complete
//! transaction effects, including the public output and fee. There is no Ironwood
//! anchor to refresh. The recipient authorizes a later spend of the output.

use alloc::vec::Vec;
use corez::io::{self, Read};
use orchard::ClosedPoolStatement;
use zcash_protocol::{
    TxId,
    encoding::MAX_COMPACT_SIZE,
    value::{ZatBalance, Zatoshis},
};

pub use super::fields::SaplingWithdrawal;
use super::{
    BundleId, BundleType, Envelope, Header, PqTxOut, SaplingBundle, recovery, transaction::invalid,
    transparent,
};
use crate::transaction::{Authorization, Authorized, Transaction, TransactionData};

#[cfg(feature = "recovery-verification")]
fn sighash(txid: TxId) -> [u8; 32] {
    crate::transaction::sighash_v7::recovery_digest(BundleId::SAPLING_RECOVERY, txid)
}

impl SaplingWithdrawal {
    #[cfg(feature = "recovery-verification")]
    pub(super) fn verify(
        &self,
        txid: TxId,
        key: &orchard::circuit::SaplingRecoveryKey,
        frozen_root: [u8; 32],
    ) -> bool {
        let statement = self.statement();
        statement.root == frozen_root && key.verify(statement, sighash(txid), self.proof())
    }

    /// Frozen root, spent nullifiers and the amount leaving Sapling.
    pub fn statement(&self) -> ClosedPoolStatement {
        let [root, a, b] = self.fields;
        ClosedPoolStatement {
            root,
            nullifiers: [a, b],
            balance: self.balance.into(),
        }
    }

    /// Encoded root and nullifiers in transaction order.
    pub fn effects(&self) -> &[u8] {
        self.fields.as_flattened()
    }

    /// Proof bytes, unchecked until the caller verifies the transaction.
    pub fn proof(&self) -> &[u8] {
        &self.proof
    }
}

impl<A: Authorization> TransactionData<A> {
    /// A Sapling withdrawal. Check and record both nullifiers in the Sapling
    /// nullifier set, including a zero-value filler's.
    pub fn sapling_withdrawal(&self) -> Option<&SaplingWithdrawal> {
        match &self.sapling_bundle {
            Some(SaplingBundle::Withdrawal(w)) => Some(w),
            _ => None,
        }
    }
}

/// A withdrawal ready for its Sapling proof.
pub struct Effects(TransactionData<Authorized>);

impl Effects {
    /// Withdraw the full balance less the fee. A recovering wallet should check
    /// that it controls the destination script before proving the withdrawal.
    pub fn new(
        header: Header,
        statement: ClosedPoolStatement,
        output: PqTxOut,
        fee: Zatoshis,
    ) -> io::Result<Self> {
        let mut data = recovery::transaction_data(header, fee, Some(output))?;
        let [a, b] = statement.nullifiers;
        if a == b {
            return Err(invalid("duplicate Sapling nullifier"));
        }
        let balance = ZatBalance::from_i64(statement.balance)
            .map_err(|_| invalid("Sapling balance out of range"))?;
        if output.value() == Zatoshis::ZERO
            || fee == Zatoshis::ZERO
            || (ZatBalance::from(output.value()) + ZatBalance::from(fee)) != Some(balance)
        {
            return Err(invalid("Sapling must fund one positive output and the fee"));
        }
        data.sapling_bundle = Some(SaplingBundle::Withdrawal(SaplingWithdrawal {
            fields: [statement.root, a, b],
            balance,
            proof: Vec::new(),
        }));
        Ok(Self(data))
    }

    /// The transaction identifier, independent of the proof.
    pub fn txid(&self) -> TxId {
        self.0.txid_v5_or_later()
    }

    /// The ZIP 248 variant 0 digest to supply to the Sapling prover.
    #[cfg(feature = "recovery-verification")]
    pub fn sighash(&self) -> [u8; 32] {
        sighash(self.txid())
    }

    /// Attach the proof. The node still verifies it against its frozen root.
    pub fn authorize(mut self, proof: Vec<u8>) -> io::Result<Transaction> {
        if proof.is_empty() || proof.len() > MAX_COMPACT_SIZE as usize {
            return Err(invalid("invalid Sapling recovery proof length"));
        }
        let Some(SaplingBundle::Withdrawal(w)) = &mut self.0.sapling_bundle else {
            return Err(invalid("missing Sapling withdrawal"));
        };
        w.proof = proof;
        self.0.freeze()
    }
}

pub(super) fn read(envelope: Envelope) -> io::Result<Transaction> {
    let balance = envelope.value_pool_delta(BundleType::SAPLING);
    let fee = recovery::fee(&envelope)?;
    let (header, deltas, effects, mut auths) = envelope.into_parts();
    let ([transparent, sapling], [auth]) = (effects.as_slice(), auths.as_mut_slice()) else {
        return Err(invalid(
            "expected one PQ transparent output and one Sapling proof",
        ));
    };
    if transparent.bundle != BundleId::TRANSPARENT
        || sapling.bundle != BundleId::SAPLING_RECOVERY
        || auth.bundle != BundleId::SAPLING_RECOVERY
    {
        return Err(invalid("unexpected bundle in Sapling withdrawal"));
    }
    let output = transparent.decode(transparent::read_single_pq_output)?;
    let statement = sapling.decode(|r| {
        let mut root = [0; 32];
        let mut nullifiers = [[0; 32]; 2];
        r.read_exact(&mut root)?;
        r.read_exact(nullifiers.as_flattened_mut())?;
        Ok(ClosedPoolStatement {
            root,
            nullifiers,
            balance,
        })
    })?;
    let withdrawal = Effects::new(header, statement, output, fee)?;
    recovery::check_deltas(&withdrawal.0, &deltas)?;
    withdrawal.authorize(core::mem::take(&mut auth.data))
}
