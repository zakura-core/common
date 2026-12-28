//! Regtest relay estimates. These never determine whether a transaction decodes or verifies.

use super::{Operation, transaction::UnsignedTransparent};
use crate::transaction::v7::ironwood_joinsplit::{JoinSplit, JoinSplitShape};
use crate::transaction::{
    fees::{
        transparent::OutputView,
        zip317::{FeeRule, TransparentUsage},
    },
    pq::pq_input_size,
    v7::{PqParts, PqSighashVariant, PqTxOut},
};
use transparent::bundle::{Authorized, Bundle};
use zcash_protocol::value::Zatoshis;

/// Counts a wallet can quote before proving, or a node can read from a transaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeeInputs {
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
    Payment {
        /// Number of two-input JoinSplits.
        two: usize,
        /// Number of five-input JoinSplits.
        five: usize,
    },
    /// A payment whose transparent bundle adds actions to the proof budget.
    PaymentWithTransparent {
        /// Number of two-input JoinSplits.
        two: usize,
        /// Number of five-input JoinSplits.
        five: usize,
        /// ZIP 317 actions after weighting and rounding the transparent bundle once.
        transparent_actions: u32,
    },
}

impl FeeInputs {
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
            (0, _, _) if orchard_spends == 0 => Some(Self::Payment { two, five }),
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
            // Zakura budgets 140 actions for the full withdrawal, including its proof.
            Self::SaplingWithdrawal => Some(140),
            Self::KeySwitch { joinsplits: 0, .. } | Self::Payment { two: 0, five: 0 } => None,
            Self::KeySwitch {
                joinsplits,
                orchard_spends,
            } => 120u32
                .checked_add(weighted(joinsplits, 180)?)?
                .checked_add(weighted(orchard_spends, 170)?),
            Self::PaymentWithTransparent {
                two,
                five,
                transparent_actions,
            } => Self::Payment { two, five }
                .logical_actions()?
                .checked_add(transparent_actions),
            Self::Payment { two, five } => weighted(two, 160)?.checked_add(weighted(five, 200)?),
        }
    }

    /// The Regtest relay quote in zatoshis. Consensus checks fees independently.
    pub fn minimum_fee(self) -> Option<Zatoshis> {
        Zatoshis::from_u64(400 * u64::from(self.logical_actions()?)).ok()
    }
}

impl Operation<'_> {
    /// The same counts used to quote the transaction before proving.
    /// Inconsistent manually assembled views return `None`.
    pub fn fee_inputs(self) -> Option<FeeInputs> {
        let (ironwood, orchard_spends) = match self {
            Self::SaplingWithdrawal { .. } => return Some(FeeInputs::SaplingWithdrawal),
            Self::KeySwitch { ironwood, orchard } if ironwood.commitment().is_some() => {
                (ironwood, orchard.map_or(0, |b| b.spends().len()))
            }
            Self::Payment { ironwood, .. } if ironwood.commitment().is_none() => (ironwood, 0),
            _ => return None,
        };
        let inputs = FeeInputs::from_shapes(
            ironwood.joinsplits().iter().map(JoinSplit::shape),
            orchard_spends,
        )?;
        if let Self::Payment { legacy, pq, .. } = self {
            let legacy_scripts = legacy
                .into_iter()
                .flat_map(|b| &b.vin)
                .map(|i| i.script_sig().0.0.len());
            let pq_scripts = pq
                .into_iter()
                .flat_map(PqParts::inputs)
                .map(|i| i.script_sig().0.0.len());
            payment_inputs(inputs, legacy, pq, legacy_scripts, pq_scripts)
        } else {
            Some(inputs)
        }
    }
}

impl UnsignedTransparent {
    /// Quote a payment before proving. Supply the raw scriptSig lengths in input order
    /// without CompactSize prefixes. For a shared PQ signature, include a zero for each
    /// input after the first. Missing or extra lengths and overflow return `None`.
    pub fn payment_fee_inputs(
        &self,
        two: usize,
        five: usize,
        legacy_script_lengths: &[usize],
        pq_script_lengths: &[usize],
    ) -> Option<FeeInputs> {
        let legacy = self.parts.bundle.as_ref();
        let pq = self.parts.pq.as_ref();
        if legacy_script_lengths.len() != legacy.map_or(0, |b| b.vin.len())
            || pq_script_lengths.len() != pq.map_or(0, |b| b.inputs().len())
        {
            return None;
        }
        if let Some(pq) = pq.filter(|b| b.sighash_variant() == PqSighashVariant::Shared) {
            crate::transaction::v7::pq_transparent::check_shared_layout(
                zcash_protocol::consensus::BranchId::Nu9,
                legacy_script_lengths.len(),
                pq.inputs()
                    .iter()
                    .zip(pq_script_lengths)
                    .map(|(i, &len)| (i.sequence(), Some(len))),
            )
            .ok()?;
        }
        payment_inputs(
            FeeInputs::Payment { two, five },
            legacy,
            pq,
            legacy_script_lengths.iter().copied(),
            pq_script_lengths.iter().copied(),
        )
    }
}

// Both kinds of v7 input encode an outpoint, a sequence, sighash information
// and a length-prefixed script. Model the bytes in PQ units until the last division.
fn payment_inputs(
    payment: FeeInputs,
    legacy: Option<&Bundle<Authorized>>,
    pq: Option<&PqParts<Authorized>>,
    legacy_scripts: impl Iterator<Item = usize>,
    pq_scripts: impl Iterator<Item = usize>,
) -> Option<FeeInputs> {
    let FeeInputs::Payment { two, five } = payment else {
        return None;
    };
    let input_size = |len: usize| {
        // Reject an impossible estimate before adding the encoded input overhead.
        (len <= zcash_protocol::encoding::MAX_COMPACT_SIZE as usize).then(|| pq_input_size(len))
    };
    let mut usage = TransparentUsage::default();
    for len in legacy_scripts {
        usage.legacy_input(input_size(len)?);
    }
    let shared = pq.is_some_and(|b| b.sighash_variant() == PqSighashVariant::Shared);
    for (i, len) in pq_scripts.enumerate() {
        usage.pq_input(input_size(len)?, shared && i > 0);
    }
    for out in legacy.into_iter().flat_map(|b| &b.vout) {
        usage.output(out.serialized_size())?;
    }
    for _ in pq.into_iter().flat_map(PqParts::outputs) {
        usage.output(PqTxOut::SERIALIZED_SIZE)?;
    }
    let actions = usage.actions(&FeeRule::standard().with_pq_consolidation_discount(), true)?;
    let inputs = if actions == 0 {
        payment
    } else {
        FeeInputs::PaymentWithTransparent {
            two,
            five,
            transparent_actions: u32::try_from(actions).ok()?,
        }
    };
    inputs.logical_actions()?;
    Some(inputs)
}
