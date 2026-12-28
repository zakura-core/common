//! The v7 extensible transaction format of [ZIP 248].
//!
//! The envelope layer is independent of any payment protocol. It defines the bundle
//! registry, the envelope encoding (common fields plus the value pool delta, effecting,
//! and authorizing maps, with opaque bundle payloads) and its parsing rules, and the
//! levels of the transaction identifier and authorizing data commitment that combine
//! per-bundle digests.
//!
//! [super::Transaction::from_v7_envelope_with_pq_shielded] accepts key switches,
//! Bonsai payments and Sapling withdrawals to PQ transparent outputs on NU9.
//! Ordinary reads still reject PQ shielded bundles.
//!
//! The typed layer represents the bundles ZIP 248 registers in a
//! [`TransactionData`](super::TransactionData): the coinbase bundle and the value pool
//! deltas that no bundle carries as its value balance are its [`V7Fields`]. Every v7
//! [`Transaction`](super::Transaction) satisfies the ZIP 248 bundle-local rules
//! ([`BundleRuleError`]), except the rule that transparent signatures use `SIGHASH_ALL`,
//! which only script verification can check: under `zcash_script`'s
//! `Flags::SigHashAllOnly` for a legacy script, and under the post-quantum rules,
//! which allow `SIGHASH_ALL` alone, for a post-quantum output.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248

pub(super) mod bundle_digests;
/// Largest expiry height of a v7 transaction that is not a coinbase transaction
/// ([ZIP 203]). A coinbase transaction expires at its block height, which has no bound
/// below 2^32.
///
/// [ZIP 203]: https://zips.z.cash/zip-0203
pub(crate) const MAX_V7_EXPIRY_HEIGHT: u32 = 499_999_999;

/// Largest number of entries in each of the two input lists of a v7 transparent bundle:
/// the legacy inputs (`tx_in_count`) and the post-quantum inputs (`pq_in_count`).
///
/// Variant 0 encodes the zero-based input position in two bytes, so each list
/// holds at most 2^16 entries. Variant 1 commits to input order through the
/// transaction ID and omits the position. Both variants use the same list limit,
/// enforced by decoding and [`TransactionData::check_v7_transaction_rules`].
///
/// [`TransactionData::check_v7_transaction_rules`]: super::TransactionData::check_v7_transaction_rules
pub const MAX_V7_INPUT_COUNT: usize = 1 << 16;

mod coinbase;
pub(crate) mod digest;
mod envelope;
mod fields;
pub mod ironwood_joinsplit;
pub mod orchard_key_switch;
pub mod pq_shielded;
pub(crate) mod pq_transparent;
mod registry;
mod rules;
pub mod sapling_withdrawal;
pub(crate) mod sighash_info;
pub(crate) mod transaction;
pub(crate) mod transparent;

pub(crate) use coinbase::nsm_fee_contribution;
pub use coinbase::{
    CoinbaseBundle, CoinbaseError, LockboxDeposit, LockboxId, MAX_COINBASE_DATA_LEN, MinerPoll,
    MinerSignal,
};
pub use digest::DigestError;
pub(crate) use envelope::write_bundle_id;
pub use envelope::{BundleData, Envelope, EnvelopeError, Header, MapKind, ValuePoolDelta};
pub(super) use fields::{IronwoodBundle, OrchardBundle, SaplingBundle, orchard_id, sapling_id};
pub(crate) use fields::{ShieldedBalances, value_pool_deltas};
pub use fields::{V7Fields, ValueDeltas};

pub use pq_transparent::{
    PQ_FORMAT_0, PqParts, PqSighashVariant, PqTxIn, PqTxOut, SharedPqError, pq_outpoint,
    pq_output_index, pq_parameters,
};
pub use registry::{BundleId, BundleType, BundleVariant, Registration};
pub use rules::{BundleRuleError, TransactionRuleError};
pub(crate) use rules::{check_bundle_local_rules, check_transaction_local_rules, conform};
pub use sighash_info::SIGHASH_INFO_V0;
pub use transparent::TransparentView;

/// A v7 bundle whose signatures each sign their own digest: the Sapling, Orchard, or
/// Ironwood bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ShieldedBundleType {
    /// The Sapling bundle.
    Sapling,
    /// The Orchard bundle.
    Orchard,
    /// The Ironwood bundle.
    Ironwood,
}

impl From<ShieldedBundleType> for BundleType {
    fn from(bundle: ShieldedBundleType) -> Self {
        match bundle {
            ShieldedBundleType::Sapling => BundleType::SAPLING,
            ShieldedBundleType::Orchard => BundleType::ORCHARD,
            ShieldedBundleType::Ironwood => BundleType::IRONWOOD,
        }
    }
}

impl From<::orchard::ValuePool> for ShieldedBundleType {
    fn from(pool: ::orchard::ValuePool) -> Self {
        match pool {
            ::orchard::ValuePool::Orchard => ShieldedBundleType::Orchard,
            ::orchard::ValuePool::Ironwood => ShieldedBundleType::Ironwood,
        }
    }
}

/// Which signature of a v7 Sapling, Orchard, or Ironwood bundle is being made or checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShieldedSignature {
    /// The spend authorization signature of the spend (Sapling) or action (Orchard and
    /// Ironwood) at `index` within its bundle.
    SpendAuth {
        /// The zero-based position of the spend or action within its bundle.
        index: usize,
    },
    /// The bundle's binding signature.
    Binding,
}

#[cfg(any(test, feature = "test-dependencies"))]
pub mod testing;

#[cfg(test)]
pub(crate) mod tests;
