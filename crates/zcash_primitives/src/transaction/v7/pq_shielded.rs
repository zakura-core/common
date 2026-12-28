//! Structurally checked NU9 transactions. Proofs and chain state still require verification.

use super::{
    PqParts, PqTxOut, ironwood_joinsplit::IronwoodJoinSplits, orchard_key_switch::OrchardKeySwitch,
    sapling_withdrawal::SaplingWithdrawal,
};
use crate::transaction::Transaction;
use transparent::bundle::{Authorized, Bundle};

pub(super) mod encoding;
mod fees;
#[cfg(feature = "std")]
mod prepared;
#[cfg(feature = "std")]
pub use prepared::PreparedPayment;
pub(super) mod transaction;
pub use fees::FeeInputs;
#[cfg(feature = "pq-shielded-verification")]
mod verification;
#[cfg(feature = "pq-shielded-verification")]
pub use verification::Verifier;

/// The operation a PQ shielded transaction performs, borrowing its signed data.
#[derive(Clone, Copy)]
pub enum Operation<'a> {
    /// Withdraw Sapling funds to one post-quantum transparent output.
    SaplingWithdrawal {
        /// The statement and proof, including both nullifiers even for a single note.
        withdrawal: &'a SaplingWithdrawal,
        /// The sole destination, after the fee.
        output: &'a PqTxOut,
    },
    /// Move legacy notes to Ironwood addresses that commit to a Bonsai key.
    KeySwitch {
        /// The JoinSplits that create the new notes.
        ironwood: &'a IronwoodJoinSplits,
        /// Additional spends from Orchard, when present.
        orchard: Option<&'a OrchardKeySwitch>,
    },
    /// Spend Ironwood notes with a spending key or a Bonsai signature, which the proofs check.
    Payment {
        /// The JoinSplits authorized by the payment.
        ironwood: &'a IronwoodJoinSplits,
        /// Legacy inputs and outputs, if present.
        legacy: Option<&'a Bundle<Authorized>>,
        /// Vault inputs and outputs, if present.
        pq: Option<&'a PqParts<Authorized>>,
    },
}

impl Transaction {
    /// Returns the PQ shielded operation, or `None` for an ordinary transaction.
    ///
    /// This only identifies the structure checked at construction or decoding.
    /// Before admission, verify proofs and check activation, expiry, fee policy,
    /// frozen Sapling and Orchard roots, Ironwood anchor membership and all
    /// spent nullifiers against the selected chain.
    pub fn pq_shielded(&self) -> Option<Operation<'_>> {
        if let Some(withdrawal) = self.sapling_withdrawal() {
            // Construction and freeze require exactly one PQ output.
            let [output] = self.pq_parts()?.outputs() else {
                return None;
            };
            return Some(Operation::SaplingWithdrawal { withdrawal, output });
        }
        let ironwood = self.ironwood_joinsplits()?;
        Some(if ironwood.commitment().is_some() {
            Operation::KeySwitch {
                ironwood,
                orchard: self.orchard_key_switch(),
            }
        } else {
            Operation::Payment {
                ironwood,
                legacy: self.transparent_bundle(),
                pq: self.pq_parts(),
            }
        })
    }
}
