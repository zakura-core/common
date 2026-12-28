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
    /// Heap bytes owned by this signed PQ shielded transaction, including spare
    /// capacity. Returns `None` for other transactions. A node retaining this
    /// transaction alongside its own index must account for the inline
    /// [`Transaction`] and the index separately. Excludes allocator overhead.
    pub fn pq_shielded_heap_bytes(&self) -> Option<usize> {
        let shielded = match self.pq_shielded()? {
            Operation::SaplingWithdrawal { withdrawal, .. } => withdrawal.proof.capacity(),
            Operation::Payment { ironwood, .. } => ironwood.heap_bytes(),
            Operation::KeySwitch { ironwood, orchard } => {
                ironwood.heap_bytes() + orchard.map_or(0, OrchardKeySwitch::heap_bytes)
            }
        };
        let legacy = self.transparent_bundle().map_or(0, |bundle| {
            vec_bytes(&bundle.vin)
                + vec_bytes(&bundle.vout)
                + bundle
                    .vin
                    .iter()
                    .map(|input| script_bytes(input.script_sig()))
                    .sum::<usize>()
                + bundle
                    .vout
                    .iter()
                    .map(|output| script_bytes(output.script_pubkey()))
                    .sum::<usize>()
        });
        Some(shielded + legacy + self.pq_parts().map_or(0, PqParts::heap_bytes))
    }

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

pub(super) fn vec_bytes<T>(items: &alloc::vec::Vec<T>) -> usize {
    items.capacity() * core::mem::size_of::<T>()
}

pub(super) fn script_bytes(script: &transparent::address::Script) -> usize {
    script.0.0.capacity()
}

pub(super) fn proof_bytes(proofs: &alloc::vec::Vec<orchard::Proof>) -> usize {
    vec_bytes(proofs) + proofs.iter().map(orchard::Proof::heap_bytes).sum::<usize>()
}
