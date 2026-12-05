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
    /// Each optional field is taken from whichever section sets it, such as the signature
    /// of an input that only one signer could sign.
    ///
    /// Returns `None` if the sections differ in their inputs or outputs, or if both set a
    /// field to different values. Two valid signatures with different bytes conflict:
    /// Bonsai signing is deterministic, but a signer may pick another valid randomizer.
    /// For the same reason, a merged input's `scriptSig` conflicts with its signature
    /// unless the Spend Finalizer would write that `scriptSig` from that signature.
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
                key_origin,
                signature,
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
                && merge_optional(&mut lhs.key_origin, key_origin)
                && merge_optional(&mut lhs.signature, signature)
                && merge_optional(&mut lhs.script_sig, script_sig)
                && merge_map(&mut lhs.proprietary, proprietary)
                && lhs.script_sig_agrees_with_signature())
            {
                return None;
            }
        }

        for (lhs, rhs) in self.outputs.iter_mut().zip(outputs) {
            // Destructure `rhs` to ensure we handle everything.
            let Output {
                txout,
                key_origin,
                user_address,
                proprietary,
            } = rhs;

            if lhs.txout != txout {
                return None;
            }

            if !(merge_optional(&mut lhs.key_origin, key_origin)
                && merge_optional(&mut lhs.user_address, user_address)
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
