//! Structurally checked NU9 transactions. Proofs and chain state still require verification.

use super::{
    PqTxOut,
    ironwood_joinsplit::{IronwoodJoinSplits, OrchardKeySwitch},
    sapling_recovery::SaplingWithdrawal,
};
use crate::transaction::Transaction;

mod fees;
pub use fees::RecoveryFeeInputs;
#[cfg(feature = "recovery-verification")]
mod verification;
#[cfg(feature = "recovery-verification")]
pub use verification::RecoveryVerifier;

/// The operation a recovery transaction performs, borrowing its signed data.
#[derive(Clone, Copy)]
pub enum Recovery<'a> {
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
    /// Spend Ironwood notes with a Bonsai signature checked inside the proofs.
    BonsaiPayment {
        /// The JoinSplits authorized by the payment.
        ironwood: &'a IronwoodJoinSplits,
    },
}

impl Transaction {
    /// Returns the recovery operation, or `None` for an ordinary transaction.
    ///
    /// This only identifies the structure checked at construction or decoding.
    /// Before admission, verify proofs and check activation, expiry, fee policy,
    /// frozen Sapling and Orchard roots, Ironwood anchor membership and all
    /// spent nullifiers against the selected chain.
    pub fn recovery(&self) -> Option<Recovery<'_>> {
        if let Some(withdrawal) = self.sapling_withdrawal() {
            // Construction and freeze require exactly one PQ output.
            let [output] = self.pq_parts()?.outputs() else {
                return None;
            };
            return Some(Recovery::SaplingWithdrawal { withdrawal, output });
        }
        let ironwood = self.ironwood_joinsplits()?;
        Some(if ironwood.commitment().is_some() {
            Recovery::KeySwitch {
                ironwood,
                orchard: self.orchard_key_switch(),
            }
        } else {
            Recovery::BonsaiPayment { ironwood }
        })
    }
}
