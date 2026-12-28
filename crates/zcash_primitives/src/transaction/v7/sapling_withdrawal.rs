//! A NU9 Sapling withdrawal funds exactly one PQ transparent output and the fee.
//!
//! The Sapling proof covers the frozen root, both nullifiers and the complete
//! transaction effects, including the public output and fee. There is no Ironwood
//! anchor to refresh. The recipient authorizes a later spend of the output.

use alloc::{vec, vec::Vec};
use corez::io::{self, Read};
use orchard::ClosedPoolStatement;
use zcash_protocol::{
    TxId,
    consensus::BranchId,
    encoding::MAX_COMPACT_SIZE,
    value::{ZatBalance, Zatoshis},
};

pub use super::fields::SaplingWithdrawal;
use super::{
    BundleId, BundleType, Envelope, Header, PqParts, PqTxOut, SaplingBundle, V7Fields,
    transaction::invalid,
};
#[cfg(feature = "pq-shielded-verification")]
use crate::transaction::sighash_v7::{SpentOutputs, pq_shielded_digest};
use crate::transaction::{
    Authorization, Authorized, Transaction, TransactionData,
    txid::{TxIdDigester, to_txid},
};

impl SaplingWithdrawal {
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

/// The ZIP 248 variant 0 digest that the Sapling proof of the withdrawal with this
/// transaction identifier covers. The wallet proves against it and the node verifies
/// against it, so both take it from here.
#[cfg(feature = "pq-shielded-verification")]
fn sighash(txid: TxId) -> [u8; 32] {
    pq_shielded_digest(BundleId::SAPLING_WITHDRAWAL, txid, &SpentOutputs::default())
}

#[cfg(feature = "pq-shielded-verification")]
impl SaplingWithdrawal {
    /// Check the withdrawal against the network's independently supplied final root and
    /// pre-quantum spend limit.
    pub(super) fn verify(
        &self,
        txid: TxId,
        sapling: &orchard::circuit::SaplingRecoveryKey,
        frozen_root: [u8; 32],
        pre_quantum_spend_limit: orchard::PreQuantumSpendLimit,
    ) -> bool {
        let statement = self.statement();
        statement.root == frozen_root
            && sapling.verify(
                statement,
                pre_quantum_spend_limit,
                sighash(txid),
                self.proof(),
            )
    }
}

/// A withdrawal ready for its Sapling proof.
pub struct Effects(TransactionData<Authorized>);

impl Effects {
    /// Withdraw the full balance to `output`, less the fee. A recovering wallet should
    /// check that it controls the destination script before proving the withdrawal.
    ///
    /// Fails unless the output and the fee are both positive and together equal the
    /// balance of `statement`. A withdrawal therefore always pays a fee, and never
    /// gives its whole balance to miners.
    /// [`Transaction::from_v7_envelope_with_pq_shielded`] decodes through this check, so
    /// it refuses a withdrawal that breaks either rule.
    pub fn new(
        header: Header,
        statement: ClosedPoolStatement,
        output: PqTxOut,
        fee: Zatoshis,
    ) -> io::Result<Self> {
        if header.consensus_branch_id != u32::from(BranchId::Nu9) {
            return Err(invalid("a Sapling withdrawal requires NU9"));
        }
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
        let mut fields = V7Fields::default();
        fields.value_deltas.transparent = -ZatBalance::from(output.value());
        fields.value_deltas.fee = -ZatBalance::from(fee);
        let mut data = TransactionData::from_parts_v7_with_pq(
            BranchId::Nu9,
            0,
            header.expiry_height.into(),
            None,
            None,
            None,
            None,
            fields,
            Some(PqParts::from_parts(vec![], vec![output])),
        )
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        data.sapling_bundle = Some(SaplingBundle::Withdrawal(SaplingWithdrawal {
            fields: [statement.root, a, b],
            balance,
            proof: Vec::new(),
        }));
        Ok(Self(data))
    }

    /// The transaction identifier, independent of the proof.
    pub fn txid(&self) -> TxId {
        to_txid(self.0.version, self.0.branch, &self.0.digest(TxIdDigester))
    }

    /// The ZIP 248 variant 0 digest to supply to the Sapling prover.
    #[cfg(feature = "pq-shielded-verification")]
    pub fn sighash(&self) -> [u8; 32] {
        sighash(self.txid())
    }

    /// Attach the proof. The node still verifies it against its frozen root.
    pub fn authorize(mut self, proof: Vec<u8>) -> io::Result<Transaction> {
        if proof.is_empty() || proof.len() > MAX_COMPACT_SIZE as usize {
            return Err(invalid("invalid Sapling withdrawal proof length"));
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
    let fee = envelope
        .value_pool_delta(BundleType::FEE)
        .checked_neg()
        .and_then(|fee| Zatoshis::from_nonnegative_i64(fee).ok())
        .ok_or_else(|| invalid("invalid Sapling withdrawal fee"))?;
    let (header, deltas, effects, mut auths) = envelope.into_parts();
    let ([transparent, sapling], [auth]) = (effects.as_slice(), auths.as_mut_slice()) else {
        return Err(invalid(
            "expected one PQ transparent output and one Sapling proof",
        ));
    };
    if transparent.bundle != BundleId::TRANSPARENT
        || sapling.bundle != BundleId::SAPLING_WITHDRAWAL
        || auth.bundle != BundleId::SAPLING_WITHDRAWAL
    {
        return Err(invalid("unexpected bundle in Sapling withdrawal"));
    }
    let output = transparent.decode(|r| {
        // The four CompactSize counts in wire order: legacy inputs and outputs,
        // then PQ inputs and outputs. No inputs means no lock time or signatures.
        let mut counts = [0; 4];
        r.read_exact(&mut counts)?;
        if counts != [0, 0, 0, 1] {
            return Err(invalid("expected only one PQ transparent output"));
        }
        PqTxOut::read(r)
    })?;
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
    if withdrawal.0.value_pool_deltas().as_deref() != Some(deltas.as_slice()) {
        return Err(invalid("unexpected Sapling withdrawal value pool deltas"));
    }
    auth.data.shrink_to_fit();
    withdrawal.authorize(core::mem::take(&mut auth.data))
}
