//! Proof offsets used by the verifier fixture drivers.

use crate::fingerprint::Stage;

use super::{HinokiKey, HinokiProof, reductions::fp64_bit_sumcheck};

impl HinokiProof {
    /// Byte offset in [`Self::to_bytes`] at which `stage` starts to read its own part of the
    /// proof, so that a change there leaves the stages before it as they were. The
    /// public-input check reads no proof bytes. The proof starts with the root and the
    /// binding values, which the transcripts absorb, and the part of
    /// [`Stage::CircuitWork`] is the nonce after them.
    pub fn stage_offset(&self, key: &HinokiKey, stage: Stage) -> Option<usize> {
        let stream_length = size_of::<u32>();
        let nonce = size_of_val(&self.root.0) + size_of_val(&self.binding.values);
        let pallas = nonce + size_of::<u64>() + stream_length;
        let bits = pallas + self.pallas.len();
        let reduction =
            bits + fp64_bit_sumcheck::Proof::encoded_len(key.shape.log_bits()) + stream_length;
        let ring_switch = reduction + self.opening.reduction.len() + stream_length;
        let (_, prefix) = key.binary_masks.proof_lengths(
            key.opening,
            key.relation.binary.gate_count(),
            key.relation.compact_opening_work(),
        );
        match stage {
            Stage::Instance => None,
            Stage::CircuitWork => Some(nonce),
            Stage::PallasReduction => Some(pallas),
            Stage::BitSumcheck => Some(bits),
            Stage::Fp64Reduction => Some(reduction),
            Stage::RingSwitch => Some(ring_switch),
            Stage::Opening => Some(ring_switch + prefix),
        }
    }
}
