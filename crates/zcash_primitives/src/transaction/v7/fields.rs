//! The parts of a v7 transaction that earlier transaction versions do not have.

use alloc::vec::Vec;
use core::num::NonZeroI64;

use zcash_protocol::value::ZatBalance;

use super::{coinbase::CoinbaseBundle, envelope::ValuePoolDelta, registry::BundleId};

/// The `mValuePoolDeltas` entries of a v7 transaction other than the Sapling, Orchard
/// and Ironwood balancing values.
///
/// The shielded bundles carry their balancing values as their own value balances, so
/// they are not repeated here. A zero delta is an absent entry.
///
/// It is non-exhaustive while ZIP 248 is a draft; construct it from
/// [`ValueDeltas::default`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ValueDeltas {
    /// The transparent bundle's delta: the value of the outputs its legacy and
    /// post-quantum inputs spend minus the value of the legacy and post-quantum outputs
    /// it creates.
    pub transparent: ZatBalance,
    /// The coinbase bundle's delta: the block subsidy less the lockbox deposits and the
    /// ZIP 235 fee contribution.
    pub coinbase: ZatBalance,
    /// The fee bundle's delta (ZIP 2002): the negated fee of a non-coinbase transaction,
    /// or the fees a coinbase transaction collects.
    pub fee: ZatBalance,
    /// The ZIP 233 NSM bundle's delta: the negated amount the transaction removes from
    /// circulation (`zip233_amount`).
    pub nsm: ZatBalance,
}

impl Default for ValueDeltas {
    fn default() -> Self {
        Self {
            transparent: ZatBalance::zero(),
            coinbase: ZatBalance::zero(),
            fee: ZatBalance::zero(),
            nsm: ZatBalance::zero(),
        }
    }
}

/// The parts of a v7 transaction that earlier transaction versions do not have.
///
/// It is non-exhaustive while ZIP 248 is a draft; construct it from
/// [`V7Fields::default`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct V7Fields {
    /// The value pool deltas that no bundle carries as its value balance.
    pub value_deltas: ValueDeltas,
    /// The coinbase bundle, present exactly in a coinbase transaction, which spends
    /// nothing.
    pub coinbase_bundle: Option<CoinbaseBundle>,
}

/// The value balances of a v7 transaction's shielded bundles, which are their entries
/// in `mValuePoolDeltas`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ShieldedBalances {
    pub(crate) sapling: ZatBalance,
    pub(crate) orchard: ZatBalance,
    pub(crate) ironwood: ZatBalance,
    /// The identifier of the Ironwood bundle, whose variant its delta entry carries.
    pub(crate) ironwood_bundle: BundleId,
}

impl Default for ShieldedBalances {
    fn default() -> Self {
        Self {
            sapling: ZatBalance::zero(),
            orchard: ZatBalance::zero(),
            ironwood: ZatBalance::zero(),
            ironwood_bundle: BundleId::IRONWOOD,
        }
    }
}

/// Assembles `mValuePoolDeltas` in encoding order, eliding zero values.
pub(crate) fn value_pool_deltas(
    value_deltas: &ValueDeltas,
    shielded: &ShieldedBalances,
) -> Vec<ValuePoolDelta> {
    let (sapling, orchard) = shielded.ironwood_bundle.source_ids();
    [
        (BundleId::TRANSPARENT, value_deltas.transparent),
        (BundleId::COINBASE, value_deltas.coinbase),
        (sapling, shielded.sapling),
        (orchard, shielded.orchard),
        (shielded.ironwood_bundle, shielded.ironwood),
        (BundleId::FEE, value_deltas.fee),
        (BundleId::NSM, value_deltas.nsm),
    ]
    .into_iter()
    .filter_map(|(bundle, value)| {
        NonZeroI64::new(i64::from(value)).map(|value| ValuePoolDelta { bundle, value })
    })
    .collect()
}

/// Each pool has exactly one slot. Only ordinary bundles change authorization
/// state. A recovery proof is already attached to its immutable effects.
#[derive(Clone, Debug)]
pub(in crate::transaction) enum PoolBundle<B> {
    Standard(Option<B>),
    Recovery(RecoveryData),
}

#[derive(Clone, Debug)]
pub(in crate::transaction) struct RecoveryData {
    pub(super) effect: super::BundleData,
    pub(super) proof: Vec<u8>,
    pub(in crate::transaction) balance: ZatBalance,
}

impl<B> From<Option<B>> for PoolBundle<B> {
    fn from(bundle: Option<B>) -> Self {
        Self::Standard(bundle)
    }
}

impl<B> PoolBundle<B> {
    pub(in crate::transaction) fn standard(&self) -> Option<&B> {
        match self {
            Self::Standard(b) => b.as_ref(),
            Self::Recovery(_) => None,
        }
    }
    pub(in crate::transaction) fn recovery(&self) -> Option<&RecoveryData> {
        match self {
            Self::Recovery(data) => Some(data),
            Self::Standard(_) => None,
        }
    }
    #[cfg(any(feature = "circuits", test))]
    pub(in crate::transaction) fn into_standard(self) -> Option<B> {
        match self {
            Self::Standard(b) => b,
            Self::Recovery(_) => None,
        }
    }
    pub(in crate::transaction) fn map_standard<C>(
        self,
        f: impl FnOnce(Option<B>) -> Option<C>,
    ) -> PoolBundle<C> {
        match self {
            Self::Standard(b) => PoolBundle::Standard(f(b)),
            Self::Recovery(data) => PoolBundle::Recovery(data),
        }
    }
    pub(in crate::transaction) fn try_map_standard<C, E>(
        self,
        f: impl FnOnce(Option<B>) -> Result<Option<C>, E>,
    ) -> Result<PoolBundle<C>, E> {
        match self {
            Self::Standard(b) => f(b).map(PoolBundle::Standard),
            Self::Recovery(data) => Ok(PoolBundle::Recovery(data)),
        }
    }
}
