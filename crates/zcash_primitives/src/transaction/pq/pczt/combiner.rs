use alloc::collections::BTreeMap;

use zcash_script::pq;

use super::{Bundle, Input, Output, parse};

impl Bundle {
    /// Merges another PCZT's PQ section into this one. This is used by the Combiner role.
    ///
    /// Both sections must have the same inputs and outputs: the same coins and effective
    /// sequence numbers, in the same order. Every PQ signature digest commits to all of
    /// them, so a section cannot gain an input or output once any input is signed.
    /// An omitted sequence number is the final one, so it matches an explicit
    /// `0xffffffff` and no other value.
    /// Each optional field (`required_time_lock_time`, `required_height_lock_time`,
    /// `input_script`, `body`, `user_address`) is taken from whichever section sets it, and
    /// map fields (`partial_signatures`, `key_origins`, `proprietary`) merge by key union.
    ///
    /// Returns `None` if the sections differ in their inputs or outputs, if both set a
    /// field or map entry to different values, or if merging an absent `body` with a
    /// present one reveals a key, key-tree, or `input_script` conflict. Two valid
    /// signatures with different bytes conflict: Bonsai signing is deterministic, but a
    /// signer may pick another valid randomizer.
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
                required_time_lock_time,
                required_height_lock_time,
                input_script,
                coin,
                body,
                partial_signatures,
                key_origins,
                proprietary,
            } = rhs;

            if lhs.prevout_txid != prevout_txid
                || lhs.prevout_index != prevout_index
                || lhs.coin != coin
            {
                return None;
            }

            if !(merge_optional(&mut lhs.sequence, sequence)
                && merge_optional(&mut lhs.required_time_lock_time, required_time_lock_time)
                && merge_optional(
                    &mut lhs.required_height_lock_time,
                    required_height_lock_time,
                )
                && merge_optional(&mut lhs.input_script, input_script)
                && merge_optional(&mut lhs.body, body)
                && merge_map(&mut lhs.partial_signatures, partial_signatures)
                && merge_map(&mut lhs.key_origins, key_origins)
                && merge_map(&mut lhs.proprietary, proprietary))
            {
                return None;
            }

            // If one side supplied `body` while the other had redacted it, ensure the
            // merged `input_script`, `key_origins`, and `partial_signatures` still agree
            // with `body`.
            if let Some(body) = lhs.body.as_deref() {
                if lhs.input_script.as_ref().is_some_and(|script| {
                    !pq::SpendingInput::scan(&script.0.0)
                        .is_ok_and(|scanned| scanned.body() == body)
                }) {
                    return None;
                }
                if parse::check_keys_against_body(
                    lhs.coin.parameters(),
                    Some(body),
                    &lhs.key_origins,
                    Some(&lhs.partial_signatures),
                )
                .is_err()
                {
                    return None;
                }
            }
        }

        for (lhs, rhs) in self.outputs.iter_mut().zip(outputs) {
            // Destructure `rhs` to ensure we handle everything.
            let Output {
                txout,
                body,
                key_origins,
                user_address,
                proprietary,
            } = rhs;

            if lhs.txout != txout {
                return None;
            }

            if !(merge_optional(&mut lhs.body, body)
                && merge_map(&mut lhs.key_origins, key_origins)
                && merge_optional(&mut lhs.user_address, user_address)
                && merge_map(&mut lhs.proprietary, proprietary))
            {
                return None;
            }

            if parse::check_keys_against_body(
                lhs.txout.parameters(),
                lhs.body.as_deref(),
                &lhs.key_origins,
                None,
            )
            .is_err()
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
