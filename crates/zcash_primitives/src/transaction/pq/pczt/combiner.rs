use alloc::collections::BTreeMap;

use super::{Bundle, Input, Output};

impl Bundle {
    /// Merges another PCZT's PQ section into this one. This is used by the Combiner role.
    ///
    /// Both sections must have the same inputs and outputs: the same coins, bodies and
    /// sequence numbers, in the same order. Every PQ signature digest commits to all of
    /// them, so a section cannot gain an input or output once any input is signed.
    /// An omitted sequence number is the final one, so it matches an explicit
    /// `0xffffffff` and no other value.
    /// Each optional field is taken from whichever section sets it, and the signatures and
    /// key origins of an input are the union of both sections', keyed by public key. This
    /// is how the signatures and ZIP 48 key origins of the cosigners of a threshold input
    /// come together. Every origin of both sections is in the tree of the body's kind, and
    /// the bodies are equal, so the union is too.
    ///
    /// Returns `None` if the sections differ in their inputs or outputs, or if both set a
    /// field, or a signature or key origin for one key, to different values. Two origins
    /// for one key that differ in any field, the tree included, conflict. Two valid
    /// signatures with different bytes conflict: Bonsai signing is deterministic, but a
    /// signer may pick another valid randomizer. For the same reason, a merged input's
    /// `scriptSig` conflicts with its signatures unless the Spend Finalizer would write
    /// that `scriptSig` from those signatures.
    pub fn merge(mut self, other: Self) -> Option<Self> {
        // Destructure `other` to ensure we handle everything.
        let Self { inputs, outputs } = other;
        if self.inputs.len() != inputs.len() || self.outputs.len() != outputs.len() {
            return None;
        }

        for (lhs, rhs) in self.inputs.iter_mut().zip(inputs) {
            // Compare the sequence numbers that the digests commit to. Merging the optional
            // fields alone would let an explicit value replace an omitted one, and change
            // the sequence number that an existing signature commits to.
            if lhs.effective_sequence() != rhs.effective_sequence() {
                return None;
            }

            // Destructure `rhs` to ensure we handle everything.
            let Input {
                prevout_txid,
                prevout_index,
                sequence,
                coin,
                body,
                key_origins,
                partial_signatures,
                script_sig,
                proprietary,
            } = rhs;

            if lhs.prevout_txid != prevout_txid
                || lhs.prevout_index != prevout_index
                || lhs.coin != coin
                || lhs.body != body
            {
                return None;
            }

            if !(merge_optional(&mut lhs.sequence, sequence)
                && merge_map(&mut lhs.key_origins, key_origins)
                && merge_map(&mut lhs.partial_signatures, partial_signatures)
                && merge_optional(&mut lhs.script_sig, script_sig)
                && merge_map(&mut lhs.proprietary, proprietary)
                && lhs.script_sig_agrees_with_signatures())
            {
                return None;
            }
        }

        for (lhs, rhs) in self.outputs.iter_mut().zip(outputs) {
            // Destructure `rhs` to ensure we handle everything.
            let Output {
                txout,
                key_origin,
                proprietary,
            } = rhs;

            if lhs.txout != txout {
                return None;
            }

            if !(merge_optional(&mut lhs.key_origin, key_origin)
                && merge_map(&mut lhs.proprietary, proprietary))
            {
                return None;
            }
        }

        Some(self)
    }
}

/// Merges `rhs` into `lhs`. Returns `false` if both are set and differ.
fn merge_optional<T: PartialEq>(lhs: &mut Option<T>, rhs: Option<T>) -> bool {
    match (&lhs, rhs) {
        (_, None) => true,
        (None, Some(rhs)) => {
            *lhs = Some(rhs);
            true
        }
        (Some(lhs), Some(rhs)) => *lhs == rhs,
    }
}

/// Merges `rhs` into `lhs`. Returns `false` if a key is in both with different values.
fn merge_map<K: Ord, V: PartialEq>(lhs: &mut BTreeMap<K, V>, rhs: BTreeMap<K, V>) -> bool {
    for (key, rhs_value) in rhs {
        match lhs.get(&key) {
            Some(lhs_value) if *lhs_value != rhs_value => return false,
            Some(_) => (),
            None => {
                lhs.insert(key, rhs_value);
            }
        }
    }
    true
}
