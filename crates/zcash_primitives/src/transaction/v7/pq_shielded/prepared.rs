//! Bind script checks and proof verification to one immutable payment.
use super::Operation;
use crate::transaction::{
    Transaction,
    pq::{PreparedPqInputs, individual_inputs},
    sighash_v7::SpentOutputs,
    v7::{BundleId, PqSighashVariant, PqTxOut},
};
use alloc::sync::Arc;
use transparent::bundle::TxOut;

/// A Bonsai payment ready for independent script and proof checks.
/// Keeps the signed payment alive so neither check can use a different authorization.
#[derive(Debug)]
pub struct PreparedPayment {
    tx: Arc<Transaction>,
    pq: Option<PreparedPqInputs>,
    digest: [u8; 32],
}

impl PreparedPayment {
    /// Supply the actual unspent outputs from chain state in each input list's order.
    /// The caller checks outpoint identity, coin kind, maturity and the transaction rules.
    /// Returns `None` for another operation, missing or extra coins, a wrong transparent
    /// balance, or an invalid shared authorization layout. No script or proof runs here.
    pub fn new(tx: Arc<Transaction>, legacy: &[TxOut], coins: &[PqTxOut]) -> Option<Self> {
        let Operation::Payment { pq, .. } = tx.pq_shielded()? else {
            return None;
        };
        let spent = SpentOutputs::from_previous(&tx, legacy, coins).ok()?;
        tx.check_transparent_delta(legacy, coins).ok()?;
        let prefix = spent.shielded_prefix(tx.txid());
        let hash = prefix.digest(BundleId::IRONWOOD_JOINSPLIT, &[]);
        let digest = hash.as_bytes().try_into().ok()?;
        let pq = match pq.filter(|p| !p.inputs().is_empty()) {
            None => None,
            Some(parts) if parts.sighash_variant() == PqSighashVariant::Shared => {
                // Shared authorization uses its own digest and layout checks.
                Some(tx.prepare_pq_inputs(legacy, coins).ok()?)
            }
            Some(parts) => Some(individual_inputs(
                parts.inputs(),
                coins,
                tx.lock_time(),
                Some(prefix),
            )),
        };
        Some(Self { tx, pq, digest })
    }

    /// The exact signed transaction supplied at preparation.
    pub fn transaction(&self) -> &Transaction {
        &self.tx
    }

    /// The script verifier, absent when there are no PQ inputs. Run every script
    /// (including legacy scripts separately) in addition to checking the proofs.
    pub fn pq_inputs(&self) -> Option<&PreparedPqInputs> {
        self.pq.as_ref()
    }

    /// The same proof digest as the signer's, computed from the resolved coins.
    pub fn sighash(&self) -> [u8; 32] {
        self.digest
    }

    /// Verify the JoinSplit proofs only. The caller still checks all scripts,
    /// activation, expiry, the anchor and nullifiers against the selected chain.
    #[cfg(feature = "pq-shielded-verification")]
    pub fn verify_proofs(&self, keys: super::Verifier<'_>) -> bool {
        self.tx.verify_pq_shielded_digest(keys, self.digest)
    }
}
