//! Witness masking for the compact BEEP profile, with a fixed pad placement.
//!
//! The message starts with 3,072 pad words. The first 1,280 hold independent
//! pads. The rest form 16-word groups: the last word of a group holds another
//! independent pad, and the other fifteen are homes. The pad at a home is
//! also added to every word of one group of masked words, which is 16
//! consecutive words before block 88 and a whole final-fold block from there
//! on. The weight at a home is the sum of the weights of the pad's copies,
//! which preserves the opening. A home without copies holds zero.
//!
//! Masking covers whole final-fold blocks. The data sit at the end of those
//! blocks, so a word below the first data word holds its group's pad alone.
//! The key's geometry fixes the placement, and a proof carries no seed for it.
//! Joint hiding for the full Fiat–Shamir transcript remains an open argument.

use alloc::{vec, vec::Vec};
use core::ops::Range;

#[cfg(test)]
use super::random_fields;
use super::{F, FIRST_FOLD_LOG, fill_random_fields};

pub(super) const PAD_WORDS: usize = 3072;
/// The leading pads, which are never copied.
const RESERVED_PAD_WORDS: usize = 1280;
/// The words of one row of the first code. Before block 88 they share a pad.
const GROUP_WORDS: usize = 1 << FIRST_FOLD_LOG;
/// The homes of a group. Its last word holds an independent pad.
const HOME_SLOTS: usize = GROUP_WORDS - 1;
const HOME_GROUPS: usize = (PAD_WORDS - RESERVED_PAD_WORDS) / GROUP_WORDS;
/// The first final-fold block, counted from the start of the message, whose
/// words all share one pad. Each earlier masked block has a pad for every 16
/// words, so each lane of the second code begins with 88 words that carry
/// pads of their own.
const FIRST_BLOCK_PAD: usize = 88;

fn from_packed([lo, hi]: [u64; 2]) -> F {
    F::from_bits(u128::from(lo) | (u128::from(hi) << 64))
}

#[cfg(feature = "hinoki-trace")]
fn trace_masked(data: impl Iterator<Item = F>, message: &[F]) {
    if crate::trace::enabled() {
        let bytes: Vec<_> = data.flat_map(F::to_bytes).collect();
        crate::trace::record("run/data", &bytes);
        crate::trace::fields("run/masked", message);
    }
}

// The pads and the reserve fill whole final-fold blocks at the widest second
// fold. Each level's code dimension then divides the occupied prefix, and
// the homes start on a group.
const _: () = {
    let widest_block = 1 << (FIRST_FOLD_LOG + super::MAX_SECOND_FOLD_LOG);
    assert!(PAD_WORDS.is_multiple_of(widest_block));
    assert!(RESERVED_PAD_WORDS.is_multiple_of(widest_block) && RESERVED_PAD_WORDS < PAD_WORDS);
};

pub(super) struct Layout {
    pub(super) active: usize,
    pub(super) words: usize,
    pub(super) final_lanes: usize,
}

impl Layout {
    /// The pads and the occupied final-fold blocks form the message prefix.
    pub(super) fn message_end(&self) -> usize {
        PAD_WORDS + self.active.next_multiple_of(self.final_lanes)
    }

    /// The end of the masked words that share a pad with 15 others.
    fn lane_end(&self) -> usize {
        self.message_end()
            .min(FIRST_BLOCK_PAD * self.final_lanes)
            .max(PAD_WORDS)
    }

    /// The pads that are added to masked words. Each needs a home.
    fn copied_pads(&self) -> usize {
        let (end, lane_end) = (self.message_end(), self.lane_end());
        (lane_end - PAD_WORDS) / GROUP_WORDS + (end - lane_end) / self.final_lanes
    }

    /// The secret pads of a message: the reserve, the independent pad of each
    /// home group and the copied pads.
    pub(super) fn pads(&self) -> usize {
        RESERVED_PAD_WORDS + HOME_GROUPS + self.copied_pads()
    }

    /// Whether the message fits its domain and every copied pad has a home.
    pub(super) fn fits(&self) -> bool {
        self.final_lanes.is_multiple_of(GROUP_WORDS)
            && PAD_WORDS.is_multiple_of(self.final_lanes)
            && self.message_end() <= self.words
            && self.copied_pads() <= HOME_GROUPS * HOME_SLOTS
    }

    /// The home of each copied pad and the words it is added to, which
    /// together cover the masked blocks in order.
    fn groups(&self) -> impl Iterator<Item = (usize, Range<usize>)> + use<> {
        let (end, lane_end, block) = (self.message_end(), self.lane_end(), self.final_lanes);
        let lane_pads = (PAD_WORDS..lane_end)
            .step_by(GROUP_WORDS)
            .map(|start| start..start + GROUP_WORDS);
        let block_pads = (lane_end..end)
            .step_by(block)
            .map(move |start| start..start + block);
        lane_pads.chain(block_pads).enumerate().map(|(i, group)| {
            let home = RESERVED_PAD_WORDS + (i / HOME_SLOTS) * GROUP_WORDS + i % HOME_SLOTS;
            (home, group)
        })
    }

    #[cfg(feature = "hinoki-trace")]
    pub(super) fn trace_groups(&self) {
        for (home, g) in self.groups() {
            crate::trace::numbers("key/groups", &[home, g.start, g.end]);
        }
    }

    #[cfg(test)]
    pub(super) fn mask(&self, words: &[F]) -> Option<Vec<F>> {
        let (data, unused) = words.split_at_checked(self.active)?;
        if !self.fits() || unused.iter().any(|&word| word != F::ZERO) {
            return None;
        }
        let copied = self.copied_pads();
        let mut message = random_fields(PAD_WORDS)?;
        let (home_groups, _) = message[RESERVED_PAD_WORDS..].as_chunks_mut::<GROUP_WORDS>();
        for (i, group) in home_groups.iter_mut().enumerate() {
            let used = copied.saturating_sub(i * HOME_SLOTS).min(HOME_SLOTS);
            group[used..HOME_SLOTS].fill(F::ZERO);
        }
        message.resize(self.words, F::ZERO);
        let end = self.message_end();
        message[end - self.active..end].copy_from_slice(data);
        for (home, group) in self.groups() {
            let pad = message[home];
            for word in &mut message[group] {
                *word += pad;
            }
        }
        #[cfg(feature = "hinoki-trace")]
        trace_masked(words.iter().copied(), &message);
        Some(message)
    }

    /// Single-pass fused version of [`Self::mask`] that reads packed `u64`
    /// witness pairs and `binary_masks` directly into the allocated padded
    /// message buffer, avoiding intermediate full-message copies and reallocs.
    pub(super) fn mask_witness(&self, witness_words: &[u64], binary_masks: &[F]) -> Option<Vec<F>> {
        let (pairs, rem) = witness_words.as_chunks::<2>();
        if !rem.is_empty() {
            return None;
        }
        let total = pairs.len().checked_add(binary_masks.len())?;
        if total < self.active || !self.fits() {
            return None;
        }
        if self.active < pairs.len() {
            if pairs[self.active..].iter().any(|&[lo, hi]| (lo | hi) != 0)
                || binary_masks.iter().any(|&word| word != F::ZERO)
            {
                return None;
            }
        } else if binary_masks[self.active - pairs.len()..]
            .iter()
            .any(|&word| word != F::ZERO)
        {
            return None;
        }
        let copied = self.copied_pads();
        let mut message = vec![F::ZERO; self.words];
        fill_random_fields(&mut message[..PAD_WORDS])?;
        let (home_groups, _) =
            message[RESERVED_PAD_WORDS..PAD_WORDS].as_chunks_mut::<GROUP_WORDS>();
        for (i, group) in home_groups.iter_mut().enumerate() {
            let used = copied.saturating_sub(i * HOME_SLOTS).min(HOME_SLOTS);
            group[used..HOME_SLOTS].fill(F::ZERO);
        }
        let end = self.message_end();
        let data_start = end - self.active;
        let pairs_len = pairs.len().min(self.active);
        let masks_start = data_start + pairs_len;
        let masks = &binary_masks[..self.active - pairs_len];
        for (home, group) in self.groups() {
            let pad = message[home];
            let g_start = group.start;
            let g_end = group.end;
            let pre_end = g_end.min(data_start);
            if g_start < pre_end {
                message[g_start..pre_end].fill(pad);
            }
            let p_lo = g_start.max(data_start);
            let p_hi = g_end.min(masks_start);
            if p_lo < p_hi {
                let src = &pairs[p_lo - data_start..p_hi - data_start];
                for (dst, &pair) in message[p_lo..p_hi].iter_mut().zip(src) {
                    *dst = from_packed(pair) + pad;
                }
            }
            let m_lo = g_start.max(masks_start);
            let m_hi = g_end.min(end);
            if m_lo < m_hi {
                let src = &masks[m_lo - masks_start..m_hi - masks_start];
                for (dst, &m) in message[m_lo..m_hi].iter_mut().zip(src) {
                    *dst = m + pad;
                }
            }
        }
        #[cfg(feature = "hinoki-trace")]
        trace_masked(
            pairs
                .iter()
                .copied()
                .map(from_packed)
                .chain(binary_masks.iter().copied()),
            &message,
        );
        Some(message)
    }

    pub(super) fn extend_weights(&self, weights: &[F]) -> Option<Vec<F>> {
        let mut physical = self.extend_weights_prefix(weights)?;
        physical.resize(self.words, F::ZERO);
        #[cfg(feature = "hinoki-trace")]
        {
            crate::trace::fields("run/weights", &weights[..self.active]);
            crate::trace::fields("run/physical", &physical);
        }
        Some(physical)
    }

    /// Place the data and mask coefficients in the occupied prefix.
    pub(super) fn extend_weights_prefix(&self, weights: &[F]) -> Option<Vec<F>> {
        let (weights, unused) = weights.split_at_checked(self.active)?;
        if !self.fits() || unused.iter().any(|&weight| weight != F::ZERO) {
            return None;
        }
        let end = self.message_end();
        let mut physical = vec![F::ZERO; end];
        physical[end - self.active..end].copy_from_slice(weights);
        for (home, group) in self.groups() {
            physical[home] = physical[group]
                .iter()
                .fold(F::ZERO, |sum, &weight| sum + weight);
        }
        Some(physical)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::dot;

    const HOMES: usize = HOME_GROUPS * HOME_SLOTS;

    fn layout(active: usize, final_lanes: usize) -> Layout {
        Layout {
            active,
            words: (PAD_WORDS + active.next_multiple_of(final_lanes)).next_power_of_two(),
            final_lanes,
        }
    }

    /// The most data words whose copied pads all have homes.
    fn capacity(final_lanes: usize) -> usize {
        let lane_blocks = FIRST_BLOCK_PAD - PAD_WORDS / final_lanes;
        let lane_pads = lane_blocks * final_lanes / GROUP_WORDS;
        (lane_blocks + HOMES - lane_pads) * final_lanes
    }

    fn values(count: usize, scale: u128, offset: u128) -> Vec<F> {
        (0..count as u128)
            .map(|i| F::from_bits(offset + scale * i))
            .collect()
    }

    /// Mask `layout` and check every word of the message and of the
    /// extended weights against the placement.
    fn check(layout: &Layout) {
        let active = layout.active;
        assert!(layout.fits(), "{active} words");
        let end = layout.message_end();
        let start = end - active;
        let data = values(active, 17, 71);
        let weights = values(active, 31, 91);
        let masked = layout.mask(&data).unwrap();
        let physical = layout.extend_weights(&weights).unwrap();
        assert_eq!(masked.len(), layout.words);
        assert_eq!(dot(&physical, &masked), dot(&weights, &data));

        let mut next = PAD_WORDS;
        let mut homes = vec![false; PAD_WORDS];
        for (home, group) in layout.groups() {
            assert!((RESERVED_PAD_WORDS..PAD_WORDS).contains(&home));
            assert_ne!(home % GROUP_WORDS, HOME_SLOTS);
            assert!(!core::mem::replace(&mut homes[home], true));
            assert_eq!(group.start, next);
            let block = group.start / layout.final_lanes;
            let shared = if block < FIRST_BLOCK_PAD {
                GROUP_WORDS
            } else {
                layout.final_lanes
            };
            assert_eq!(group.len(), shared);
            next = group.end;

            // Every word of the group carries the secret pad at its home.
            let pad = masked[home];
            assert_ne!(pad, F::ZERO, "home {home} of {active} words");
            let mut weight = F::ZERO;
            for word in group {
                let plain = word.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                assert_eq!(masked[word], plain + pad, "word {word} of {active}");
                weight += word.checked_sub(start).map_or(F::ZERO, |i| weights[i]);
                // A word below the first data word carries no opening weight.
                assert_eq!(physical[word] == F::ZERO, word < start);
            }
            assert_eq!(physical[home], weight);
        }
        assert_eq!(next, end);
        assert_eq!(
            layout.copied_pads(),
            homes.iter().filter(|&&used| used).count()
        );
        assert_eq!(
            layout.pads(),
            RESERVED_PAD_WORDS + HOME_GROUPS + layout.copied_pads()
        );

        // The pads outside the homes are random and carry no weight. A home
        // without copies holds zero.
        for (word, used) in homes.into_iter().enumerate() {
            let free = word < RESERVED_PAD_WORDS || word % GROUP_WORDS == HOME_SLOTS;
            assert_eq!(masked[word] == F::ZERO, !free && !used, "pad word {word}");
            assert!(used || physical[word] == F::ZERO);
        }
        assert!(masked[end..].iter().all(|&word| word == F::ZERO));
        assert!(physical[end..].iter().all(|&weight| weight == F::ZERO));
    }

    #[test]
    fn pinned_keys_place_every_pad_and_preserve_the_opening() {
        // The occupied words of the 2×2 and 5×5 Bonsai payments, which fold
        // 16 lanes twice, and of the key switch authorization and a Recovery
        // key on a nearly full domain, which fold 8 lanes the second time.
        for (active, final_lanes, copied_pads) in [
            (61_776, 256, 1382),
            (100_352, 256, 1532),
            (3_700, 128, 232),
            (125_201, 128, 1427),
        ] {
            let layout = layout(active, final_lanes);
            assert_eq!(layout.copied_pads(), copied_pads);
            check(&layout);
        }
    }

    #[test]
    fn masks_every_word_at_unaligned_sizes_and_both_ends_of_the_capacity() {
        for final_lanes in [128, 256] {
            // The last block with a pad for every 16 words.
            let boundary = FIRST_BLOCK_PAD * final_lanes - PAD_WORDS;
            let limit = capacity(final_lanes);
            let mut sizes = vec![0, 1, 15, 16, 17, 127, 128, 129, 255, 256, 257, 4_476, 4_737];
            sizes.extend([
                boundary - 1,
                boundary,
                boundary + 1,
                boundary + final_lanes + 1,
            ]);
            sizes.extend([limit - final_lanes - 1, limit - 1, limit]);
            sizes.extend((1..12).map(|i| 1 + 9_973 * i));
            for active in sizes {
                check(&layout(active, final_lanes));
            }
        }
    }

    #[test]
    fn refuses_exhausted_homes_short_domains_and_words_beyond_the_data() {
        // With 8 lanes at the second fold the homes run out on a domain of
        // 2^18 words, and with 16 lanes they do so later on the same domain.
        assert_eq!([capacity(128), capacity(256)], [157_696, 138_240]);
        for final_lanes in [128, 256] {
            let limit = capacity(final_lanes);
            let mut full = layout(limit, final_lanes);
            assert_eq!(full.copied_pads(), HOMES);
            assert!(full.fits());
            full.active += 1;
            assert_eq!(full.copied_pads(), HOMES + 1);
            assert!(full.message_end() <= full.words);
            assert!(!full.fits());
            assert!(full.mask(&vec![F::ZERO; full.active]).is_none());
            assert!(full.extend_weights(&vec![F::ZERO; full.active]).is_none());

            let mut short = layout(4_476, final_lanes);
            short.words = short.message_end() - 1;
            assert!(!short.fits());
        }
        let layout = layout(4_476, 128);
        let mut words = values(layout.active + 1, 3, 5);
        assert!(layout.mask(&words).is_none());
        assert!(layout.extend_weights(&words).is_none());
        words[layout.active] = F::ZERO;
        assert!(layout.mask(&words).is_some());
        assert!(layout.extend_weights(&words).is_some());
        assert!(layout.mask(&words[..layout.active - 1]).is_none());
    }

    #[test]
    #[cfg(feature = "hinoki-trace")]
    fn fused_masking_preserves_the_synthetic_trace() {
        let layout = layout(3, 128);
        let witness = [1, 2, 3, 4];
        let masks = [F::from_bits(5)];
        let data = [from_packed([1, 2]), from_packed([3, 4]), masks[0]];
        let reference = crate::trace::capture(1, true, || layout.mask(&data).unwrap());
        let fused =
            crate::trace::capture(1, true, || layout.mask_witness(&witness, &masks).unwrap());
        assert_eq!(fused, reference);
    }

    #[test]
    fn mask_witness_matches_mask_across_splits() {
        let pack = |fields: &[F]| -> Vec<u64> {
            let mut u64_words = Vec::with_capacity(2 * fields.len());
            for &w in fields {
                let bits = w.bits();
                u64_words.push(bits as u64);
                u64_words.push((bits >> 64) as u64);
            }
            u64_words
        };
        for (active, final_lanes) in [(0, 128), (17, 128), (4_476, 128), (61_776, 256)] {
            let layout = layout(active, final_lanes);
            let end = layout.message_end();
            let start = end - active;
            let data = values(active, 17, 71);
            let weights = values(active, 31, 91);
            let physical = layout.extend_weights(&weights).unwrap();
            for split in [0, active / 3, active.saturating_sub(5), active] {
                let u64_words = pack(&data[..split]);
                let masked = layout.mask_witness(&u64_words, &data[split..]).unwrap();
                assert_eq!(masked.len(), layout.words);
                assert_eq!(dot(&physical, &masked), dot(&weights, &data));
                let mut used_homes = vec![false; PAD_WORDS];
                for (home, group) in layout.groups() {
                    used_homes[home] = true;
                    let pad = masked[home];
                    for word in group {
                        let plain = word.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                        assert_eq!(masked[word], plain + pad, "word {word} split {split}");
                    }
                }
                for (word, used) in used_homes.into_iter().enumerate() {
                    let free = word < RESERVED_PAD_WORDS || word % GROUP_WORDS == HOME_SLOTS;
                    if !free && !used {
                        assert_eq!(masked[word], F::ZERO, "unused home {word}");
                    }
                }
                assert!(masked[end..].iter().all(|&word| word == F::ZERO));
                #[cfg(feature = "device-key")]
                {
                    let seed = [0x5au8; 32];
                    let via_mask =
                        super::super::with_fixed_randomness(seed, || layout.mask(&data).unwrap());
                    let via_witness = super::super::with_fixed_randomness(seed, || {
                        layout.mask_witness(&u64_words, &data[split..]).unwrap()
                    });
                    assert_eq!(via_witness, via_mask);
                }
            }
        }

        // Rejection paths for `mask_witness`.
        let l = layout(17, 128);
        let data = values(l.active, 3, 5);
        let full_u64 = pack(&data);
        // Odd u64 slice length.
        assert!(l.mask_witness(&full_u64[..1], &data).is_none());
        assert!(l.mask_witness(&full_u64[..3], &data).is_none());
        // Short total length.
        assert!(
            l.mask_witness(&full_u64[..2 * (l.active - 1)], &[])
                .is_none()
        );
        assert!(l.mask_witness(&[], &data[..l.active - 1]).is_none());
        // `!fits()`: exhausted homes and short domain.
        let mut overfull = layout(capacity(128), 128);
        overfull.active += 1;
        assert!(
            overfull
                .mask_witness(&[], &vec![F::ZERO; overfull.active])
                .is_none()
        );
        let mut short_domain = layout(17, 128);
        short_domain.words = short_domain.message_end() - 1;
        assert!(short_domain.mask_witness(&full_u64, &[]).is_none());
        // Trailing words beyond `active` in `pairs` and/or `binary_masks`.
        let mut extra_u64 = full_u64.clone();
        extra_u64.extend_from_slice(&[1, 0]);
        assert!(l.mask_witness(&extra_u64, &[]).is_none());
        extra_u64[2 * l.active] = 0;
        extra_u64[2 * l.active + 1] = 1;
        assert!(l.mask_witness(&extra_u64, &[]).is_none());
        extra_u64[2 * l.active + 1] = 0;
        assert!(l.mask_witness(&extra_u64, &[F::ONE]).is_none());
        assert!(l.mask_witness(&extra_u64, &[F::ZERO]).is_some());
        let mut extra_masks = data[10..].to_vec();
        extra_masks.push(F::ONE);
        assert!(l.mask_witness(&full_u64[..20], &extra_masks).is_none());
        *extra_masks.last_mut().unwrap() = F::ZERO;
        assert!(l.mask_witness(&full_u64[..20], &extra_masks).is_some());
    }
}
