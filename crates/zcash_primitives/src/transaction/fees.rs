//! Abstractions and types related to fee calculations.

use crate::transaction::fees::transparent::InputSize;
use zcash_protocol::{
    consensus::{self, BlockHeight},
    value::Zatoshis,
};

#[cfg(any(test, feature = "non-standard-fees"))]
pub mod fixed;
pub mod transparent;
pub mod zip317;

/// A trait that represents the ability to compute the fees that must be paid
/// by a transaction having a specified set of inputs and outputs.
pub trait FeeRule {
    type Error;

    /// Computes the total fee required for a transaction given the provided inputs and outputs.
    ///
    /// Implementations of this method should compute the fee amount given exactly the inputs and
    /// outputs specified, and should NOT compute speculative fees given any additional change
    /// outputs that may need to be created in order for inputs and outputs to balance.
    ///
    /// `ironwood_logical_actions` counts the Ironwood bundle's logical actions, not its
    /// actions: one per action, plus, for a bundle of the delivery variant, the chunks of
    /// its delivery entries ([`zip317::ironwood_logical_actions`]). A caller that passes
    /// the bare number of actions underpays for a bundle of the delivery variant.
    #[allow(clippy::too_many_arguments)]
    fn fee_required<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = InputSize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood_logical_actions: usize,
    ) -> Result<Zatoshis, Self::Error>;

    /// Compute a fee with the encoded sizes of PQ inputs separate from legacy inputs.
    /// By default, count both at full size, as before ZIP 317 revision 3.
    #[allow(clippy::too_many_arguments)]
    fn fee_required_with_pq<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = InputSize>,
        pq_input_sizes: impl IntoIterator<Item = usize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood_logical_actions: usize,
    ) -> Result<Zatoshis, Self::Error> {
        self.fee_required(
            params,
            target_height,
            transparent_input_sizes
                .into_iter()
                .chain(pq_input_sizes.into_iter().map(InputSize::Known)),
            transparent_output_sizes,
            sapling_input_count,
            sapling_output_count,
            orchard_action_count,
            ironwood_logical_actions,
        )
    }
}
