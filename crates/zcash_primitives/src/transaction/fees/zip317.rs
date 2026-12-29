//! Types related to implementing a [`FeeRule`] provides [ZIP 317] fee calculation.
//!
//! [`FeeRule`]: crate::transaction::fees::FeeRule
//! [ZIP 317]: https//zips.z.cash/zip-0317
use alloc::vec::Vec;
use core::cmp::max;

use ::transparent::bundle::OutPoint;
use zcash_protocol::{
    consensus::{self, BlockHeight},
    value::{BalanceError, Zatoshis},
};

use crate::transaction::fees::{IronwoodFeeInputs, transparent};

/// The standard [ZIP 317] marginal fee.
///
/// [ZIP 317]: https//zips.z.cash/zip-0317
pub const MARGINAL_FEE: Zatoshis = Zatoshis::const_from_u64(5_000);

/// The minimum number of logical actions that must be paid according to [ZIP 317].
///
/// [ZIP 317]: https//zips.z.cash/zip-0317
pub const GRACE_ACTIONS: usize = 2;

/// The standard size of a P2PKH input, in bytes, according to [ZIP 317].
///
/// [ZIP 317]: https//zips.z.cash/zip-0317
pub const P2PKH_STANDARD_INPUT_SIZE: usize = 150;

/// Number of legacy transparent input bytes covered by one standard fee action.
pub const TRANSPARENT_INPUT_BYTES_PER_ACTION: usize = 160;

/// ZIP 317 revision 3 weights a legacy byte like five PQ bytes.
pub const PQ_INPUT_BYTES_PER_ACTION: usize = 800;

/// The standard size of a P2PKH output, in bytes, according to [ZIP 317].
///
/// [ZIP 317]: https//zips.z.cash/zip-0317
pub const P2PKH_STANDARD_OUTPUT_SIZE: usize = 34;

/// Charges one logical action plus four for each historical 1,600-byte Action payload.
/// Returns `None` if the logical action count would overflow `usize`.
pub fn ironwood_logical_actions(ironwood: IronwoodFeeInputs) -> Option<usize> {
    ironwood
        .action_count
        .checked_mul(if ironwood.has_opaque_payloads { 5 } else { 1 })
}

/// The minimum conventional fee computed from the standard [ZIP 317] constants. Equivalent to
/// `MARGINAL_FEE * GRACE_ACTIONS`.
///
/// [ZIP 317]: https//zips.z.cash/zip-0317
pub const MINIMUM_FEE: Zatoshis = Zatoshis::const_from_u64(10_000);

/// A [`FeeRule`] implementation that implements the [ZIP 317] fee rule.
///
/// This fee rule supports Ironwood, Orchard, Sapling, and (P2PKH only) transparent
/// inputs. Returns an error if a coin containing a non-P2PKH script is provided as an input.
///
/// This fee rule may slightly overestimate fees in case where the user is attempting
/// to spend a large number of transparent inputs. This is intentional and is relied
/// on for the correctness of transaction construction algorithms in the
/// `zcash_client_backend` crate.
///
/// [`FeeRule`]: crate::transaction::fees::FeeRule
/// [ZIP 317]: https//zips.z.cash/zip-0317
#[derive(Clone, Debug)]
pub struct FeeRule {
    marginal_fee: Zatoshis,
    grace_actions: usize,
    discount_consolidation: bool,
    input_bytes_per_action_override: Option<usize>,
    p2pkh_standard_output_size: usize,
}

impl FeeRule {
    /// Construct a new FeeRule using the standard [ZIP 317] constants.
    ///
    /// [ZIP 317]: https//zips.z.cash/zip-0317
    pub fn standard() -> Self {
        Self {
            marginal_fee: MARGINAL_FEE,
            grace_actions: GRACE_ACTIONS,
            discount_consolidation: false,
            input_bytes_per_action_override: None,
            p2pkh_standard_output_size: P2PKH_STANDARD_OUTPUT_SIZE,
        }
    }

    /// Apply Zakura's relay discount for removing more PQ coins than the
    /// number of transparent outputs created. Standard ZIP 317 leaves it off.
    pub fn with_pq_consolidation_discount(mut self) -> Self {
        self.discount_consolidation = true;
        self
    }

    /// Override the marginal fee while retaining the target height's ZIP 317 sizes.
    #[cfg(feature = "non-standard-fees")]
    pub fn with_marginal_fee(self, marginal_fee: Zatoshis) -> Self {
        Self {
            marginal_fee,
            ..self
        }
    }

    /// Construct a new FeeRule instance with the specified parameter values.
    ///
    /// Using this fee rule with
    /// ```compile_fail
    /// marginal_fee < 5000 || grace_actions < 2
    ///     || p2pkh_standard_input_size > TRANSPARENT_INPUT_BYTES_PER_ACTION
    ///     || p2pkh_standard_output_size > P2PKH_STANDARD_OUTPUT_SIZE
    /// ```
    /// violates ZIP 317, and might cause transactions built with it to fail.
    ///
    /// Returns `None` if either `p2pkh_standard_input_size` or `p2pkh_standard_output_size` are
    /// zero.
    #[cfg(feature = "non-standard-fees")]
    pub fn non_standard(
        marginal_fee: Zatoshis,
        grace_actions: usize,
        p2pkh_standard_input_size: usize,
        p2pkh_standard_output_size: usize,
    ) -> Option<Self> {
        if p2pkh_standard_input_size == 0 || p2pkh_standard_output_size == 0 {
            None
        } else {
            Some(Self {
                marginal_fee,
                grace_actions,
                discount_consolidation: false,
                input_bytes_per_action_override: Some(p2pkh_standard_input_size),
                p2pkh_standard_output_size,
            })
        }
    }

    /// Returns the ZIP 317 marginal fee.
    pub fn marginal_fee(&self) -> Zatoshis {
        self.marginal_fee
    }
    /// Returns the ZIP 317 number of grace actions
    pub fn grace_actions(&self) -> usize {
        self.grace_actions
    }
    /// Returns the configured input divisor before NU8.
    pub fn p2pkh_standard_input_size(&self) -> usize {
        self.input_bytes_per_action_override
            .unwrap_or(P2PKH_STANDARD_INPUT_SIZE)
    }
    /// Returns the ZIP 317 standard P2PKH output size
    pub fn p2pkh_standard_output_size(&self) -> usize {
        self.p2pkh_standard_output_size
    }
}

/// Errors that can occur in ZIP 317 fee computation
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FeeError {
    /// An overflow or underflow of amount computation occurred.
    Balance(BalanceError),
    /// Transparent inputs provided to the fee calculation included coins that pay to
    /// unknown P2SH redeem scripts.
    UnknownP2shInputs(Vec<OutPoint>),
    /// The target height precedes activation of shared PQ authorization.
    SharedPqInactive,
}

impl From<BalanceError> for FeeError {
    fn from(err: BalanceError) -> Self {
        FeeError::Balance(err)
    }
}

impl core::fmt::Display for FeeError {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match &self {
            FeeError::Balance(e) => write!(
                f,
                "A balance calculation violated amount validity bounds: {e}."
            ),
            FeeError::SharedPqInactive => f.write_str("Shared PQ authorization requires NU9."),
            FeeError::UnknownP2shInputs(_) => {
                write!(f, "Only P2PKH or known-P2SH inputs are supported.")
            }
        }
    }
}

impl super::FeeRule for FeeRule {
    type Error = FeeError;

    fn fee_required<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = transparent::InputSize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood: IronwoodFeeInputs,
    ) -> Result<Zatoshis, Self::Error> {
        self.fee_required_with_pq(
            params,
            target_height,
            transparent_input_sizes,
            [],
            transparent_output_sizes,
            sapling_input_count,
            sapling_output_count,
            orchard_action_count,
            ironwood,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn fee_required_with_pq<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = transparent::InputSize>,
        pq_input_sizes: impl IntoIterator<Item = usize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood: IronwoodFeeInputs,
    ) -> Result<Zatoshis, Self::Error> {
        self.fee_required_with_shared_pq(
            params,
            target_height,
            transparent_input_sizes,
            pq_input_sizes,
            [],
            transparent_output_sizes,
            sapling_input_count,
            sapling_output_count,
            orchard_action_count,
            ironwood,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn fee_required_with_shared_pq<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = transparent::InputSize>,
        pq_input_sizes: impl IntoIterator<Item = usize>,
        shared_pq_input_sizes: impl IntoIterator<Item = usize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood: IronwoodFeeInputs,
    ) -> Result<Zatoshis, Self::Error> {
        let mut shared_pq_input_sizes = shared_pq_input_sizes.into_iter().peekable();
        if shared_pq_input_sizes.peek().is_some()
            && !crate::transaction::v7::pq_transparent::shares_pq_authorization(
                consensus::BranchId::for_height(params, target_height),
            )
        {
            return Err(FeeError::SharedPqInactive);
        }
        self.fee_for_upgrade(
            consensus::nu8_activation_height(params).is_some_and(|h| h <= target_height),
            transparent_input_sizes,
            pq_input_sizes,
            shared_pq_input_sizes,
            transparent_output_sizes,
            sapling_input_count,
            sapling_output_count,
            orchard_action_count,
            ironwood,
        )
    }
}

/// Serialized sizes, before rounding or applying the transaction's grace actions.
#[derive(Default)]
pub(crate) struct TransparentUsage {
    legacy: u128,
    pq: u128,
    shared: u128,
    pq_count: usize,
    outputs: usize,
    output_bytes: usize,
}

impl TransparentUsage {
    pub(crate) fn legacy_input(&mut self, bytes: usize) {
        self.legacy += bytes as u128;
    }

    pub(crate) fn pq_input(&mut self, bytes: usize, shares_previous_signature: bool) {
        self.pq_count += 1;
        if shares_previous_signature {
            self.shared += bytes as u128;
        } else {
            self.pq += bytes as u128;
        }
    }

    pub(crate) fn output(&mut self, bytes: usize) -> Option<()> {
        self.outputs += 1;
        self.output_bytes = self.output_bytes.checked_add(bytes)?;
        Some(())
    }

    pub(crate) fn actions(self, rule: &FeeRule, nu8_active: bool) -> Option<usize> {
        let input_size = rule
            .input_bytes_per_action_override
            .unwrap_or(if nu8_active {
                TRANSPARENT_INPUT_BYTES_PER_ACTION
            } else {
                P2PKH_STANDARD_INPUT_SIZE
            });
        let weight = if nu8_active {
            (PQ_INPUT_BYTES_PER_ACTION / TRANSPARENT_INPUT_BYTES_PER_ACTION) as u128
        } else {
            1
        };
        // Later shared inputs count at the legacy rate but remain PQ coins
        // for the discount. Every transparent output offsets one removal.
        let pq = self.pq.checked_add(self.shared.checked_mul(weight)?)?;
        let credit = if rule.discount_consolidation
            && nu8_active
            && self.pq_count >= 2
            && self.pq_count > self.outputs
        {
            pq.checked_mul((self.pq_count - self.outputs) as u128)? / (2 * self.pq_count as u128)
        } else {
            0
        };
        let bytes = self.legacy.checked_mul(weight)?.checked_add(pq - credit)?;
        let inputs = usize::try_from(bytes.div_ceil(input_size as u128 * weight)).ok()?;
        Some(max(
            inputs,
            self.output_bytes.div_ceil(rule.p2pkh_standard_output_size),
        ))
    }
}

impl FeeRule {
    /// ZIP 317 Revision 3 weights legacy and PQ inputs from NU8. Revision 4
    /// adds the later shared inputs from NU9. The caller checks activation before
    /// supplying them. The transparent input term is
    /// `ceiling((5 T + P + 5 S) / 800)` input actions, where `T` is the total size of the
    /// legacy inputs (`transparent_input_sizes`), `P` that of the PQ inputs that carry an
    /// input script (`pq_input_sizes`: every PQ input that signs alone, or the first of a
    /// shared authorization), and `S` that of the later inputs of a shared authorization
    /// (`shared_pq_input_sizes`), which carry no signature and so count at the legacy
    /// rate of 160 bytes per action. All inputs are combined before rounding up.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn fee_for_upgrade(
        &self,
        nu8_active: bool,
        transparent_input_sizes: impl IntoIterator<Item = transparent::InputSize>,
        pq_input_sizes: impl IntoIterator<Item = usize>,
        shared_pq_input_sizes: impl IntoIterator<Item = usize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood: IronwoodFeeInputs,
    ) -> Result<Zatoshis, FeeError> {
        let mut usage = TransparentUsage::default();
        let mut unknown_p2sh_outpoints = vec![];
        for size in transparent_input_sizes {
            match size {
                transparent::InputSize::Known(bytes) => usage.legacy_input(bytes),
                transparent::InputSize::Unknown(outpoint) => unknown_p2sh_outpoints.push(outpoint),
            }
        }
        if !unknown_p2sh_outpoints.is_empty() {
            return Err(FeeError::UnknownP2shInputs(unknown_p2sh_outpoints));
        }
        for bytes in pq_input_sizes {
            usage.pq_input(bytes, false);
        }
        for bytes in shared_pq_input_sizes {
            usage.pq_input(bytes, true);
        }
        for bytes in transparent_output_sizes {
            usage.output(bytes).ok_or(BalanceError::Overflow)?;
        }
        let logical_actions = [
            usage
                .actions(self, nu8_active)
                .ok_or(BalanceError::Overflow)?,
            max(sapling_input_count, sapling_output_count),
            orchard_action_count,
            ironwood_logical_actions(ironwood).ok_or(BalanceError::Overflow)?,
        ]
        .into_iter()
        .try_fold(0usize, usize::checked_add)
        .ok_or(BalanceError::Overflow)?;

        (self.marginal_fee * max(self.grace_actions, logical_actions))
            .ok_or_else(|| BalanceError::Overflow.into())
    }
}

#[cfg(test)]
mod tests {
    use core::iter;

    use zcash_protocol::{consensus::BlockHeight, value::Zatoshis};

    use super::{FeeRule, MARGINAL_FEE, ironwood_logical_actions};
    use crate::transaction::fees::{FeeRule as _, IronwoodFeeInputs, transparent::InputSize};

    fn fee_for(orchard_action_count: usize, ironwood: IronwoodFeeInputs) -> Zatoshis {
        FeeRule::standard()
            .fee_required(
                &zcash_protocol::consensus::MAIN_NETWORK,
                BlockHeight::from_u32(1_000_000),
                iter::empty::<InputSize>(),
                iter::empty::<usize>(),
                0,
                0,
                orchard_action_count,
                ironwood,
            )
            .unwrap()
    }

    #[test]
    fn payload_count_overflow_is_detected_before_pricing() {
        // A zero marginal fee isolates count overflow from monetary overflow.
        let rule = FeeRule {
            marginal_fee: Zatoshis::ZERO,
            ..FeeRule::standard()
        };
        let result = rule.fee_required(
            &zcash_protocol::consensus::MAIN_NETWORK,
            BlockHeight::from_u32(1_000_000),
            [],
            [],
            0,
            0,
            0,
            IronwoodFeeInputs {
                action_count: usize::MAX / 2 + 1,
                has_opaque_payloads: true,
            },
        );
        assert_eq!(
            result,
            Err(super::FeeError::Balance(
                zcash_protocol::value::BalanceError::Overflow
            ))
        );
    }

    /// Counts too large to add up make the fee computation fail, not panic.
    #[test]
    fn overflowing_counts_are_an_error() {
        let fee = |transparent_output_sizes: [usize; 2], orchard_action_count| {
            FeeRule::standard().fee_required(
                &zcash_protocol::consensus::MAIN_NETWORK,
                BlockHeight::from_u32(1_000_000),
                iter::empty::<InputSize>(),
                transparent_output_sizes,
                0,
                0,
                orchard_action_count,
                IronwoodFeeInputs::without_payloads(usize::MAX),
            )
        };
        assert!(fee([0, 0], 1).is_err());
        assert!(fee([usize::MAX, 1], 0).is_err());
    }

    /// From NU9 the later inputs of a shared authorization count as legacy input bytes,
    /// five times the weight of PQ input bytes, and every input is combined before
    /// rounding up to whole actions. Inputs that sign alone are unchanged.
    #[test]
    fn consolidation_only_discounts_pq_bytes_when_requested() {
        let quote = |rule: FeeRule, outputs: &[usize]| {
            rule.fee_for_upgrade(
                true,
                [InputSize::Known(160)],
                [2400],
                [160],
                outputs.iter().copied(),
                0,
                0,
                0,
                IronwoodFeeInputs::default(),
            )
            .unwrap()
        };
        let discounted = || FeeRule::standard().with_pq_consolidation_discount();
        // One legacy action and four PQ actions, including the shared input.
        assert_eq!(
            quote(FeeRule::standard(), &[]),
            (MARGINAL_FEE * 5usize).unwrap()
        );
        for (outputs, actions) in [(&[][..], 3usize), (&[34][..], 4), (&[34, 34][..], 5)] {
            assert_eq!(
                quote(discounted(), outputs),
                (MARGINAL_FEE * actions).unwrap()
            );
        }
    }

    #[test]
    fn later_shared_inputs_count_at_the_legacy_rate() {
        use zcash_protocol::local_consensus::LocalNetwork;
        let height = BlockHeight::from_u32(101);
        let network = LocalNetwork {
            overwinter: None,
            sapling: None,
            blossom: None,
            heartwood: None,
            canopy: None,
            nu5: None,
            nu6: None,
            nu6_1: None,
            nu6_2: None,
            nu6_3: None,
            nu7: None,
            nu8: Some(height - 1),
            nu9: Some(height),
        };
        let quote = |target, legacy: &[usize], pq: &[usize], shared: &[usize]| {
            FeeRule::standard().fee_required_with_shared_pq(
                &network,
                target,
                legacy.iter().map(|&size| InputSize::Known(size)),
                pq.iter().copied(),
                shared.iter().copied(),
                [],
                0,
                0,
                0,
                IronwoodFeeInputs::default(),
            )
        };
        assert_eq!(
            quote(height - 1, &[], &[7_903], &[43]),
            Err(super::FeeError::SharedPqInactive)
        );
        assert_eq!(
            quote(height - 1, &[], &[7_903], &[]),
            quote(height, &[], &[7_903], &[])
        );
        assert_eq!(
            quote(height + 1, &[], &[7_903], &[43]),
            quote(height, &[], &[7_903], &[43])
        );
        let fee = |legacy: &[usize], pq: &[usize], shared: &[usize]| {
            quote(height, legacy, pq, shared).unwrap()
        };
        let actions = |count: usize| (MARGINAL_FEE * count).unwrap();
        // Ten single-key inputs sharing one authorization: (7,903 + 5 * 9 * 43) / 800.
        assert_eq!(fee(&[], &[7_903], &[43; 9]), actions(13));
        // Two Ironwood actions with payloads add ten logical actions
        // to the thirteen for the shared inputs.
        let ironwood = IronwoodFeeInputs {
            action_count: 2,
            has_opaque_payloads: true,
        };
        assert_eq!(
            FeeRule::standard()
                .fee_required_with_shared_pq(
                    &network,
                    height,
                    [],
                    [7_903],
                    [43; 9],
                    [],
                    0,
                    0,
                    0,
                    ironwood,
                )
                .unwrap(),
            actions(23)
        );
        // 512 of them: (7,903 + 5 * 511 * 43) / 800.
        assert_eq!(fee(&[], &[7_903], &[43; 511]), actions(148));
        // The first input is rounded together with the later ones: five single-key inputs
        // are 7,903 + 5 * 4 * 43 = 8,763 bytes, 11 actions, where rounding the first
        // input's 7,903 and the later inputs' 860 apart would give 10 + 2.
        assert_eq!(7_903 + 5 * 4 * 43, 8_763);
        assert_eq!(fee(&[], &[7_903], &[43; 4]), actions(11));
        // Two single-key inputs: 7,903 + 5 * 43 = 8,118 bytes, 11 actions.
        assert_eq!(fee(&[], &[7_903], &[43]), actions(11));
        // A later shared input weighs what a legacy input of its size does.
        assert_eq!(fee(&[], &[7_903], &[43; 9]), fee(&[43; 9], &[7_903], &[]));
        // Legacy and shared bytes are combined before rounding: 5 * (200 + 120) = 1,600 is
        // two actions, where rounding each up apart would give 2 + 1.
        assert_eq!(fee(&[200], &[], &[120]), actions(2));
        assert_eq!(fee(&[200, 120], &[], &[]), actions(2));
        // Without later shared inputs the fee is the one before this rule.
        let before = FeeRule::standard()
            .fee_required_with_pq(
                &network,
                height,
                [],
                [7_903; 10],
                [],
                0,
                0,
                0,
                IronwoodFeeInputs::default(),
            )
            .unwrap();
        assert_eq!(fee(&[], &[7_903; 10], &[]), before);
        assert_eq!(before, actions(99));
    }

    #[test]
    fn transparent_input_divisor_changes_at_nu8() {
        use zcash_protocol::consensus::{NetworkUpgrade, Parameters, TEST_NETWORK};
        let activation = TEST_NETWORK.activation_height(NetworkUpgrade::Nu8).unwrap();
        let fee = |height| {
            FeeRule::standard()
                .fee_required(
                    &TEST_NETWORK,
                    height,
                    [InputSize::Known(320)],
                    [],
                    0,
                    0,
                    0,
                    IronwoodFeeInputs::default(),
                )
                .unwrap()
        };
        assert_eq!(fee(activation - 1), (MARGINAL_FEE * 3usize).unwrap());
        assert_eq!(fee(activation), (MARGINAL_FEE * 2usize).unwrap());
    }

    #[test]
    fn mixed_inputs_share_partial_actions_at_nu8() {
        use zcash_protocol::consensus::{NetworkUpgrade, Parameters, TEST_NETWORK};
        let activation = TEST_NETWORK.activation_height(NetworkUpgrade::Nu8).unwrap();
        let actions = |legacy, pq, ironwood| {
            FeeRule::standard()
                .fee_required_with_pq(
                    &TEST_NETWORK,
                    activation,
                    [InputSize::Known(legacy)],
                    [pq],
                    [42],
                    0,
                    0,
                    0,
                    IronwoodFeeInputs::without_payloads(ironwood),
                )
                .unwrap()
                .into_u64()
                / MARGINAL_FEE.into_u64()
        };
        // 300 legacy bytes plus 900 PQ bytes exactly fill three actions.
        assert_eq!(actions(300, 900, 0), 3);
        assert_eq!(actions(300, 901, 0), 4);
        assert_eq!(actions(301, 900, 0), 4);
        assert_eq!(actions(0, 7903, 2), 12);
        assert_eq!(actions(0, 1, 0), 2);
    }

    /// Sizes too large to count give an overflow error rather than a panic: 160 legacy
    /// inputs of the largest size are exactly the most input actions there can be, so one
    /// more Orchard action, or one more output byte, overflows the count.
    #[test]
    fn action_counts_too_large_to_add_overflow() {
        use zcash_protocol::{
            consensus::{NetworkUpgrade, Parameters, TEST_NETWORK},
            value::BalanceError,
        };

        use crate::transaction::fees::zip317::FeeError;
        let height = TEST_NETWORK.activation_height(NetworkUpgrade::Nu8).unwrap();
        let fee = |outputs: &[usize], orchard_action_count| {
            FeeRule::standard().fee_required_with_pq(
                &TEST_NETWORK,
                height,
                iter::repeat_n(InputSize::Known(usize::MAX), 160),
                [],
                outputs.iter().copied(),
                0,
                0,
                orchard_action_count,
                IronwoodFeeInputs::default(),
            )
        };
        let overflow = Some(FeeError::Balance(BalanceError::Overflow));
        assert_eq!(fee(&[], 1).err(), overflow);
        assert_eq!(fee(&[usize::MAX, 1], 0).err(), overflow);
    }

    #[test]
    fn ironwood_actions_charged_marginal_fee() {
        // Five Ironwood actions exceed the grace allowance, so each is charged the
        // marginal fee.
        assert_eq!(
            fee_for(0, IronwoodFeeInputs::without_payloads(5)),
            (MARGINAL_FEE * 5usize).unwrap()
        );
    }

    #[test]
    fn ironwood_actions_combine_with_orchard() {
        // Orchard and Ironwood actions are summed into the logical action count.
        assert_eq!(
            fee_for(2, IronwoodFeeInputs::without_payloads(3)),
            (MARGINAL_FEE * 5usize).unwrap()
        );
    }

    #[test]
    fn fee_rule_prices_ironwood_payloads_before_combining_pools() {
        let ironwood = IronwoodFeeInputs {
            action_count: 2,
            has_opaque_payloads: true,
        };
        // Two Ironwood Actions cost ten logical actions, plus one Orchard Action.
        assert_eq!(fee_for(1, ironwood), (MARGINAL_FEE * 11usize).unwrap());
    }

    #[test]
    fn variant_two_prices_padding_too() {
        assert_eq!(
            ironwood_logical_actions(IronwoodFeeInputs {
                action_count: 2,
                has_opaque_payloads: true
            }),
            Some(10)
        );
        assert_eq!(
            ironwood_logical_actions(IronwoodFeeInputs::without_payloads(2)),
            Some(2)
        );
    }
}
