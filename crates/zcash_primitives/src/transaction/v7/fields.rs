//! The parts of a v7 transaction that earlier transaction versions do not have.

use alloc::vec::Vec;
use core::num::NonZeroI64;

use zcash_protocol::value::ZatBalance;

use super::{
    bonsai_joinsplit::{BonsaiJoinSplits, OrchardKeySwitch},
    coinbase::CoinbaseBundle,
    envelope::ValuePoolDelta,
    registry::BundleId,
};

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

/// The active shielded bundles, including those with a zero balance and no
/// value pool delta. Both digest maps use these exact variants.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShieldedBundleIds {
    /// Ordinary Sapling or a Sapling withdrawal.
    pub sapling: Option<BundleId>,
    /// Ordinary Orchard or the Orchard spends of a key switch.
    pub orchard: Option<BundleId>,
    /// Ordinary Ironwood or Bonsai JoinSplits.
    pub ironwood: Option<BundleId>,
}

/// The value balances of a v7 transaction's shielded bundles, which are their entries
/// in `mValuePoolDeltas`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ShieldedBalances {
    pub(crate) ids: ShieldedBundleIds,
    pub(crate) sapling: ZatBalance,
    pub(crate) orchard: ZatBalance,
    pub(crate) ironwood: ZatBalance,
}

impl Default for ShieldedBalances {
    fn default() -> Self {
        Self {
            ids: ShieldedBundleIds::default(),
            sapling: ZatBalance::zero(),
            orchard: ZatBalance::zero(),
            ironwood: ZatBalance::zero(),
        }
    }
}

/// Assembles `mValuePoolDeltas` in encoding order, eliding zero values.
pub(crate) fn value_pool_deltas(
    value_deltas: &ValueDeltas,
    shielded: &ShieldedBalances,
) -> Vec<ValuePoolDelta> {
    [
        (Some(BundleId::TRANSPARENT), value_deltas.transparent),
        (Some(BundleId::COINBASE), value_deltas.coinbase),
        (shielded.ids.sapling, shielded.sapling),
        (shielded.ids.orchard, shielded.orchard),
        (shielded.ids.ironwood, shielded.ironwood),
        (Some(BundleId::FEE), value_deltas.fee),
        (Some(BundleId::NSM), value_deltas.nsm),
    ]
    .into_iter()
    .filter_map(|(bundle, value)| {
        Some(ValuePoolDelta {
            bundle: bundle?,
            value: NonZeroI64::new(i64::from(value))?,
        })
    })
    .collect()
}

/// The root and two nullifiers in wire order. The borrowed view can expose
/// these as a contiguous byte slice without keeping a second encoding.
#[derive(Clone, Debug)]
pub struct SaplingWithdrawal {
    pub(super) fields: [[u8; 32]; 3],
    pub(super) proof: Vec<u8>,
    pub(in crate::transaction) balance: ZatBalance,
}

// Only a standard bundle changes authorization state. Mapping must still
// call the closure for a vacant slot, but never replace a signed recovery.
macro_rules! pool_bundle {
    ($name:ident, $($variant:ident($data:ty)),+) => {
        #[derive(Clone, Debug)]
        pub(in crate::transaction) enum $name<B> {
            Standard(B),
            $($variant($data),)+
        }

        impl<B> $name<B> {
            pub(in crate::transaction) fn standard(&self) -> Option<&B> {
                match self {
                    Self::Standard(bundle) => Some(bundle),
                    $(Self::$variant(_) => None,)+
                }
            }

            #[cfg(any(feature = "circuits", test))]
            pub(in crate::transaction) fn into_standard(self) -> Option<B> {
                match self {
                    Self::Standard(bundle) => Some(bundle),
                    $(Self::$variant(_) => None,)+
                }
            }

            pub(in crate::transaction) fn map_standard<C>(
                slot: Option<Self>,
                f: impl FnOnce(Option<B>) -> Option<C>,
            ) -> Option<$name<C>> {
                match Self::try_map_standard(slot, |b| Ok::<_, core::convert::Infallible>(f(b))) {
                    Ok(mapped) => mapped,
                    Err(never) => match never {},
                }
            }

            pub(in crate::transaction) fn try_map_standard<C, E>(
                slot: Option<Self>,
                f: impl FnOnce(Option<B>) -> Result<Option<C>, E>,
            ) -> Result<Option<$name<C>>, E> {
                match slot {
                    $(Some(Self::$variant(data)) => Ok(Some($name::$variant(data))),)+
                    Some(Self::Standard(b)) => f(Some(b)).map(|b| b.map($name::Standard)),
                    None => f(None).map(|b| b.map($name::Standard)),
                }
            }
        }
    };
}

pool_bundle!(SaplingBundle, Withdrawal(SaplingWithdrawal));
pool_bundle!(OrchardBundle, KeySwitch(OrchardKeySwitch));
pool_bundle!(IronwoodBundle, Bonsai(alloc::boxed::Box<BonsaiJoinSplits>));
