use alloc::{collections::BTreeMap, vec::Vec};

use zcash_script::pq;

use super::{Bundle, Input, Output, SHARED_AUTHORIZATION_KEY, parse};

impl Bundle {
    /// Merges another PCZT's PQ section into this one. This is used by the Combiner role.
    ///
    /// Both sections must have the same inputs and outputs: the same coins and effective
    /// sequence numbers, in the same order. Every PQ signature digest commits to all of
    /// them, so a section cannot gain an input or output once any input is signed.
    /// An omitted sequence number is the final one, so it matches an explicit
    /// `0xffffffff` and no other value.
    /// Both required lock-time fields must match, including their presence.
    /// Each optional field (`input_script`, `body`, `user_address`) is taken from whichever section sets it, and
    /// map fields (`partial_signatures`, `key_origins`, `proprietary`) merge by key union.
    ///
    /// Returns `None` if the sections differ in their inputs or outputs, if both set a
    /// field or map entry to different values, or if merging an absent `body` with a
    /// present one reveals a key or `input_script` conflict. Two valid
    /// signatures with different bytes conflict: Bonsai signing is deterministic, but a
    /// signer may pick another valid randomizer.
    ///
    /// The shared authorization marker ([`SHARED_AUTHORIZATION_KEY`]) is compared rather
    /// than merged: this returns `None` if either section, or the merged one, breaks a
    /// condition of shared authorization that the section decides (inputs that disagree
    /// on the marker, or a shared section with a signature or a non-empty script on an
    /// input after the first), or if one section's inputs share one authorization and
    /// the other's do not.
    ///
    /// [`SHARED_AUTHORIZATION_KEY`]: super::SHARED_AUTHORIZATION_KEY
    pub fn merge(mut self, other: Self) -> Option<Self> {
        if self.check_shared_section().is_err() || other.check_shared_section().is_err() {
            return None;
        }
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

            // Proprietary maps merge by key union, which would let a marked input absorb an
            // unmarked one, so the marker is compared on its own.
            if lhs.prevout_txid != prevout_txid
                || lhs.prevout_index != prevout_index
                || lhs.coin != coin
                || lhs.required_time_lock_time != required_time_lock_time
                || lhs.required_height_lock_time != required_height_lock_time
                || lhs.proprietary.get(SHARED_AUTHORIZATION_KEY)
                    != proprietary.get(SHARED_AUTHORIZATION_KEY)
            {
                return None;
            }

            if !(merge_optional(&mut lhs.sequence, sequence)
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
                if parse::check_body_keys(
                    lhs.coin.parameters(),
                    Some(body),
                    lhs.key_origins
                        .keys()
                        .chain(lhs.partial_signatures.keys())
                        .map(Vec::as_slice),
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

            if parse::check_body_keys(
                lhs.txout.parameters(),
                lhs.body.as_deref(),
                lhs.key_origins.keys().map(Vec::as_slice),
            )
            .is_err()
            {
                return None;
            }
        }

        // Only the first input of a shared authorization is signed.
        if self.check_shared_section().is_err() {
            return None;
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
