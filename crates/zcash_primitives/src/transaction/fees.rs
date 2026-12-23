//! Abstractions and types related to fee calculations.

use crate::transaction::fees::transparent::InputSize;
use orchard::bundle::opaque_payloads::OpaquePayloadLen;
use zcash_protocol::{
    consensus::{self, BlockHeight},
    value::Zatoshis,
};

#[cfg(any(test, feature = "non-standard-fees"))]
pub mod fixed;
pub mod transparent;
pub mod zip317;

/// The physical dimensions of an Ironwood bundle before applying a fee rule.
/// The default describes a transaction without an Ironwood bundle.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IronwoodFeeInputs {
    /// Number of Actions, including padding.
    pub action_count: usize,
    /// Length shared by all payloads. An empty payload has length zero, while
    /// a bundle without opaque payloads has no length.
    pub opaque_payload_len: Option<OpaquePayloadLen>,
}

impl IronwoodFeeInputs {
    /// Describes an Ironwood bundle without opaque payloads.
    pub fn without_payloads(action_count: usize) -> Self {
        Self {
            action_count,
            opaque_payload_len: None,
        }
    }
}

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
    /// Pass the actual Ironwood Action count and optional payload length.
    /// The fee rule accounts for any payload charges.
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
        ironwood: IronwoodFeeInputs,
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
        ironwood: IronwoodFeeInputs,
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
            ironwood,
        )
    }

    /// Compute a fee for a transaction whose PQ inputs may share one authorization.
    ///
    /// `pq_input_sizes` are the encoded sizes of the PQ inputs that carry an input script:
    /// every PQ input that signs alone, or the first input of a shared authorization.
    /// `shared_pq_input_sizes` are the encoded sizes of the later inputs of a shared
    /// authorization, each 43 bytes, and are empty without one.
    ///
    /// The ZIP 317 implementation rejects later shared inputs before NU9.
    /// By default, count the later shared inputs as legacy transparent input bytes, the
    /// weight ZIP TBD (shared authorization of PQ transparent inputs) gives them: each
    /// carries no signature, but still costs a coin lookup and a state update.
    #[allow(clippy::too_many_arguments)]
    fn fee_required_with_shared_pq<P: consensus::Parameters>(
        &self,
        params: &P,
        target_height: BlockHeight,
        transparent_input_sizes: impl IntoIterator<Item = InputSize>,
        pq_input_sizes: impl IntoIterator<Item = usize>,
        shared_pq_input_sizes: impl IntoIterator<Item = usize>,
        transparent_output_sizes: impl IntoIterator<Item = usize>,
        sapling_input_count: usize,
        sapling_output_count: usize,
        orchard_action_count: usize,
        ironwood: IronwoodFeeInputs,
    ) -> Result<Zatoshis, Self::Error> {
        self.fee_required_with_pq(
            params,
            target_height,
            transparent_input_sizes
                .into_iter()
                .chain(shared_pq_input_sizes.into_iter().map(InputSize::Known)),
            pq_input_sizes,
            transparent_output_sizes,
            sapling_input_count,
            sapling_output_count,
            orchard_action_count,
            ironwood,
        )
    }
}
