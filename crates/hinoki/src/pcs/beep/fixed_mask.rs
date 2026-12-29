//! Fixed pad placement for testing the two 16-lane payment folds.
//!
//! The first 1,280 pads have no copies. The rest of the pad region is split
//! into 16-word groups, with one independent pad in the last slot of each
//! group. The other slots are homes for pads copied to the occupied blocks.
//! The placement gives a linear mask and matching weight extension. Tests
//! exercise this identity independently of the joint hiding argument.

use alloc::{vec, vec::Vec};
use core::ops::Range;

use super::{
    F, FIRST_FOLD_LOG,
    compact_mask::{Layout, PAD_WORDS},
    random_fields,
};

const RESERVED_PAD_WORDS: usize = 1280;
const GROUP_WORDS: usize = 1 << FIRST_FOLD_LOG;
const BLOCK_WORDS: usize = GROUP_WORDS * GROUP_WORDS;
const HOME_SLOTS: usize = GROUP_WORDS - 1;
const HOME_GROUPS: usize = (PAD_WORDS - RESERVED_PAD_WORDS) / GROUP_WORDS;
/// The first occupied block that shares one pad across all 256 words.
const FIRST_BLOCK_PAD: usize = 88;

pub(super) struct FixedLayout {
    active: usize,
    words: usize,
    end: usize,
    lane_end: usize,
    copied_pads: usize,
}

impl FixedLayout {
    pub(super) fn new(layout: &Layout) -> Option<Self> {
        if layout.final_lanes != BLOCK_WORDS {
            return None;
        }
        let end = layout.message_end();
        let lane_end = end.min(FIRST_BLOCK_PAD * BLOCK_WORDS);
        let copied_pads = (lane_end - PAD_WORDS) / GROUP_WORDS + (end - lane_end) / BLOCK_WORDS;
        if end > layout.words || copied_pads > HOME_GROUPS * HOME_SLOTS {
            return None;
        }
        Some(Self {
            active: layout.active,
            words: layout.words,
            end,
            lane_end,
            copied_pads,
        })
    }

    fn groups(&self) -> impl Iterator<Item = (usize, Range<usize>)> {
        let lane_pads = (PAD_WORDS..self.lane_end)
            .step_by(GROUP_WORDS)
            .map(|start| start..start + GROUP_WORDS);
        let block_pads = (self.lane_end..self.end)
            .step_by(BLOCK_WORDS)
            .map(|start| start..start + BLOCK_WORDS);
        lane_pads.chain(block_pads).enumerate().map(|(i, group)| {
            let home = RESERVED_PAD_WORDS + (i / HOME_SLOTS) * GROUP_WORDS + i % HOME_SLOTS;
            (home, group)
        })
    }

    pub(super) fn mask(&self, words: &[F]) -> Option<Vec<F>> {
        let (data, unused) = words.split_at_checked(self.active)?;
        if unused.iter().any(|&word| word != F::ZERO) {
            return None;
        }
        let mut message = random_fields(PAD_WORDS)?;
        for (i, group) in message[RESERVED_PAD_WORDS..]
            .chunks_exact_mut(GROUP_WORDS)
            .enumerate()
        {
            let used = self
                .copied_pads
                .saturating_sub(i * HOME_SLOTS)
                .min(HOME_SLOTS);
            group[used..HOME_SLOTS].fill(F::ZERO);
        }
        message.resize(self.words, F::ZERO);
        message[self.end - self.active..self.end].copy_from_slice(data);
        for (home, group) in self.groups() {
            let pad = message[home];
            for word in &mut message[group] {
                *word += pad;
            }
        }
        Some(message)
    }

    pub(super) fn extend_weights(&self, weights: &[F]) -> Option<Vec<F>> {
        let (weights, unused) = weights.split_at_checked(self.active)?;
        if unused.iter().any(|&weight| weight != F::ZERO) {
            return None;
        }
        let mut physical = vec![F::ZERO; self.words];
        physical[self.end - self.active..self.end].copy_from_slice(weights);
        for (home, group) in self.groups() {
            physical[home] = physical[group]
                .iter()
                .fold(F::ZERO, |sum, &weight| sum + weight);
        }
        Some(physical)
    }
}

mod tests {
    use super::*;
    use crate::binary_field::dot;

    #[test]
    fn payment_layouts_have_distinct_homes_and_preserve_the_opening() {
        // Standard BEEP geometry for 2×2 and 5×5 Bonsai payments.
        for (active, words, copied_pads) in [(61_776, 1 << 16, 1382), (100_352, 1 << 17, 1532)] {
            let seeded = Layout {
                active,
                words,
                final_lanes: BLOCK_WORDS,
            };
            let fixed = FixedLayout::new(&seeded).unwrap();
            assert_eq!(fixed.end, seeded.message_end());
            assert_eq!(fixed.copied_pads, copied_pads);

            let mut next_slot = PAD_WORDS;
            let mut homes = vec![false; PAD_WORDS];
            for (home, group) in fixed.groups() {
                assert!((RESERVED_PAD_WORDS..PAD_WORDS).contains(&home));
                assert_ne!(home % GROUP_WORDS, HOME_SLOTS);
                assert!(!core::mem::replace(&mut homes[home], true));
                assert_eq!(group.start, next_slot);
                assert_eq!(
                    group.len(),
                    if group.start < fixed.lane_end {
                        GROUP_WORDS
                    } else {
                        BLOCK_WORDS
                    }
                );
                next_slot = group.end;
            }
            assert_eq!(next_slot, fixed.end);

            let data: Vec<_> = (0..active)
                .map(|i| F::from_bits(71 + 17 * i as u128))
                .collect();
            let weights: Vec<_> = (0..active)
                .map(|i| F::from_bits(91 + 31 * i as u128))
                .collect();
            let masked = fixed.mask(&data).unwrap();
            let physical = fixed.extend_weights(&weights).unwrap();
            assert_eq!(dot(&physical, &masked), dot(&weights, &data));
            assert!(physical[..RESERVED_PAD_WORDS].iter().all(|&w| w == F::ZERO));
            assert!(masked[fixed.end..].iter().all(|&w| w == F::ZERO));
            for (home, used) in homes.into_iter().enumerate().skip(RESERVED_PAD_WORDS) {
                if !used && home % GROUP_WORDS != HOME_SLOTS {
                    assert_eq!(masked[home], F::ZERO);
                }
            }
        }
    }

    #[test]
    fn refuses_unsupported_geometry_and_exhausted_home_slots() {
        let lane_pads = (FIRST_BLOCK_PAD * BLOCK_WORDS - PAD_WORDS) / GROUP_WORDS;
        let limit = FIRST_BLOCK_PAD * BLOCK_WORDS - PAD_WORDS
            + (HOME_GROUPS * HOME_SLOTS - lane_pads) * BLOCK_WORDS;
        let mut seeded = Layout {
            active: limit,
            words: 1 << 18,
            final_lanes: BLOCK_WORDS,
        };
        assert!(FixedLayout::new(&seeded).is_some());
        seeded.active += 1;
        assert!(FixedLayout::new(&seeded).is_none());
        seeded.active = BLOCK_WORDS;
        seeded.final_lanes /= 2;
        assert!(FixedLayout::new(&seeded).is_none());
    }
}
