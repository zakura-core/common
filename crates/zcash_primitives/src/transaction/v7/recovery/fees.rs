//! Regtest relay estimates. These never determine whether a transaction decodes or verifies.

use super::Recovery;
use crate::transaction::v7::ironwood_joinsplit::{JoinSplit, JoinSplitShape};
use zcash_protocol::value::Zatoshis;

/// Counts a wallet can quote before proving, or a node can read from a transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecoveryFeeInputs {
    /// One withdrawal with one PQ transparent output.
    SaplingWithdrawal,
    /// One authorization for all the JoinSplits and optional Orchard spends.
    KeySwitch {
        /// Number of ten-input Ironwood JoinSplits.
        joinsplits: usize,
        /// Number of Orchard proofs, including any padded inputs in each proof.
        orchard_spends: usize,
    },
    /// A nonempty payment can use either or both sizes.
    BonsaiPayment {
        /// Number of two-input JoinSplits.
        two: usize,
        /// Number of five-input JoinSplits.
        five: usize,
    },
}

impl RecoveryFeeInputs {
    pub(in crate::transaction::v7) fn from_shapes(
        shapes: impl Iterator<Item = Option<JoinSplitShape>>,
        orchard_spends: usize,
    ) -> Option<Self> {
        let (mut switches, mut two, mut five) = (0usize, 0usize, 0usize);
        for shape in shapes {
            let count = match shape? {
                JoinSplitShape::KeySwitch10x2 => &mut switches,
                JoinSplitShape::Payment2x2 => &mut two,
                JoinSplitShape::Payment5x5 => &mut five,
            };
            *count = count.checked_add(1)?;
        }
        match (switches, two, five) {
            (0, 0, 0) => None,
            (0, _, _) if orchard_spends == 0 => Some(Self::BonsaiPayment { two, five }),
            (_, 0, 0) => Some(Self::KeySwitch {
                joinsplits: switches,
                orchard_spends,
            }),
            _ => None,
        }
    }

    /// Returns the Regtest action count, or `None` for an empty operation or overflow.
    ///
    /// JoinSplit weights budget 500 bytes per action. Measured proof sizes were
    /// 56 kB for authorization, 81 kB per switch, 83 kB per Orchard spend and
    /// 71/78 kB for payments. Recalibrate if proofs or payloads change.
    pub fn logical_actions(self) -> Option<u32> {
        let weighted = |count: usize, weight| u32::try_from(count).ok()?.checked_mul(weight);
        match self {
            // Zakura counts the 42-byte output as two 34-byte actions, with no proof surcharge.
            Self::SaplingWithdrawal => Some(2),
            Self::KeySwitch { joinsplits: 0, .. } | Self::BonsaiPayment { two: 0, five: 0 } => None,
            Self::KeySwitch {
                joinsplits,
                orchard_spends,
            } => 120u32
                .checked_add(weighted(joinsplits, 180)?)?
                .checked_add(weighted(orchard_spends, 170)?),
            Self::BonsaiPayment { two, five } => {
                weighted(two, 160)?.checked_add(weighted(five, 200)?)
            }
        }
    }

    /// The Regtest relay quote in zatoshis. Consensus checks fees independently.
    pub fn minimum_fee(self) -> Option<Zatoshis> {
        Zatoshis::from_u64(400 * u64::from(self.logical_actions()?)).ok()
    }
}

impl Recovery<'_> {
    /// The same counts used to quote the transaction before proving.
    /// Inconsistent manually assembled views return `None`.
    pub fn fee_inputs(self) -> Option<RecoveryFeeInputs> {
        let (ironwood, orchard_spends) = match self {
            Self::SaplingWithdrawal { .. } => return Some(RecoveryFeeInputs::SaplingWithdrawal),
            Self::KeySwitch { ironwood, orchard } if ironwood.commitment().is_some() => {
                (ironwood, orchard.map_or(0, |b| b.spends().len()))
            }
            Self::BonsaiPayment { ironwood } if ironwood.commitment().is_none() => (ironwood, 0),
            _ => return None,
        };
        RecoveryFeeInputs::from_shapes(
            ironwood.joinsplits().iter().map(JoinSplit::shape),
            orchard_spends,
        )
    }
}
