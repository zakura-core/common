//! Lane-aware witness masking for the compact BEEP profile.
//!
//! The public masking seed selects a pad index and nonzero multiplier for
//! each data word. The prover adds the scaled secret pad to the word. A matching
//! coefficient at the pad's anchor preserves the opening. The lane rule covers
//! the tested Boolean fold schedules.
//! Joint hiding for the full Fiat–Shamir transcript remains an open argument.
//!
//! Masking covers whole final-fold blocks. The final message sends one
//! combination of each block, and the row at the zero point opens the first
//! pad of every lane. A data word alone in its block would rest on a single
//! pad, so the words below the first data word in its block are masked too.
//! The first 1,280 pads occupy independent coordinates and are never lent to
//! data words.
//!
//! A reserved pad masks only the word that holds it. A linear function of
//! the folded message reaches the reserve only through the folded words that
//! hold it. It reaches every other pad through the data words that borrow it.
//! [`pads_after_folds`] counts the pads such a value can rest on.

use super::{F, Seed, random_fields};
use alloc::{vec, vec::Vec};
#[cfg(feature = "std")]
use std::io::{BufReader, Read};

pub(super) const PAD_WORDS: usize = 3072;
/// The pads at the front of the message that no data word borrows. Each of
/// the first tree's 16 lanes holds 80 of them as coefficients of its own, so
/// they cover a lane's first-level values while a profile reads at most 80
/// points of the lane.
pub(super) const RESERVED_PAD_WORDS: usize = 1280;
/// Labels the stream that selects pads and scales. The transcript frame and
/// the key digest do not name the selection rule, so this label alone keeps
/// proofs made under different rules apart. Change it with the rule.
const STREAM_DOMAIN: &str = "Halo2 BEEP compact mixer v2";

// The pads fill whole final-fold blocks at the widest second fold. A pad's
// lane is then its index modulo the lane count, and each level's code
// dimension divides the occupied prefix.
const _: () = {
    let widest_block = 1 << (super::FIRST_FOLD_LOG + super::MAX_SECOND_FOLD_LOG);
    assert!(PAD_WORDS.is_multiple_of(widest_block));
    assert!(RESERVED_PAD_WORDS.is_multiple_of(widest_block) && RESERVED_PAD_WORDS < PAD_WORDS);
    assert!(PAD_WORDS - 1 <= u16::MAX as usize);
};

/// Reads the XOF without a buffer in builds without `std`, for the same bytes.
#[cfg(not(feature = "std"))]
struct BufReader(crate::suite::Reader);

#[cfg(not(feature = "std"))]
impl BufReader {
    /// Starts at the reader's position.
    fn new(stream: crate::suite::Reader) -> Self {
        Self(stream)
    }

    /// Fills `bytes`, which never fails.
    fn read_exact(&mut self, bytes: &mut [u8]) -> Result<(), core::convert::Infallible> {
        self.0.fill(bytes);
        Ok(())
    }
}

#[cfg(feature = "std")]
type Rest = BufReader<crate::suite::Reader>;
#[cfg(not(feature = "std"))]
type Rest = BufReader;

/// The stream of pad indices and multipliers. Workers can generate its
/// first bytes ahead of the reads.
struct Stream {
    ahead: Vec<u8>,
    // The bytes of `ahead` already read.
    read: usize,
    // The stream after `ahead`.
    rest: Rest,
}

impl Stream {
    /// Precomputes the bytes needed for masking without retries when workers
    /// are available.
    #[cfg_attr(not(feature = "multicore"), allow(unused_mut, unused_variables))]
    fn new(mut reader: crate::suite::Reader, expected: usize) -> Self {
        let mut ahead = Vec::new();
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 && !crate::lowmem::active() {
            ahead = vec![0; expected];
            reader.fill_on_workers(&mut ahead);
        }
        Self {
            ahead,
            read: 0,
            rest: BufReader::new(reader),
        }
    }

    #[inline]
    fn read_exact(&mut self, bytes: &mut [u8]) -> Option<()> {
        if let Some(ahead) = self.ahead.get(self.read..self.read + bytes.len()) {
            bytes.copy_from_slice(ahead);
            self.read += bytes.len();
            return Some(());
        }
        self.read_past(bytes)
    }

    /// A read that ends after the bytes made ahead. Only a retry of a zero
    /// scale brings one about when bytes were made ahead.
    #[cold]
    fn read_past(&mut self, bytes: &mut [u8]) -> Option<()> {
        let ahead = &self.ahead[self.read..];
        let (first, rest) = bytes.split_at_mut(ahead.len());
        first.copy_from_slice(ahead);
        self.read = self.ahead.len();
        self.rest.read_exact(rest).ok()
    }
}

/// The pad indices and scales selected from the public masking seed, in lane order.
/// Separate arrays store each pair in 18 bytes.
pub(super) struct MaskPlan {
    layout: Layout,
    pads: Vec<u16>,
    scales: Vec<F>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Layout {
    pub(super) active: usize,
    pub(super) words: usize,
    pub(super) final_lanes: usize,
}

/// The pads that can hide a linear function of the message after `folds`
/// folds. The reserve reaches such a value only through the folded words
/// that hold it. Every other pad reaches it through the data words that
/// borrow it.
pub(super) const fn pads_after_folds(folds: usize) -> usize {
    (PAD_WORDS - RESERVED_PAD_WORDS) + (RESERVED_PAD_WORDS >> folds)
}

impl Layout {
    /// Eligible pads in one lane after excluding the reserve and its own pads.
    /// The count is rounded down, so no lane has fewer.
    pub(super) fn selectable_pads_per_lane(&self) -> usize {
        let candidates = PAD_WORDS - RESERVED_PAD_WORDS;
        candidates - candidates.div_ceil(self.final_lanes)
    }

    /// The mask anchors and occupied final-fold blocks form the message prefix.
    pub(super) fn message_end(&self) -> usize {
        PAD_WORDS + self.active.next_multiple_of(self.final_lanes)
    }

    fn lane_positions(&self, lane: usize, end: usize) -> impl Iterator<Item = usize> {
        (PAD_WORDS + lane..end).step_by(self.final_lanes)
    }

    /// Select distinct pads outside the lane and the reserve. Masking covers
    /// full blocks immediately after the pad anchors.
    fn visit(&self, seed: &Seed, mut visit_mask: impl FnMut(usize, usize, F)) -> Option<()> {
        let end = self.message_end();
        let selectable = self.selectable_pads_per_lane();
        if end > self.words || self.active.div_ceil(self.final_lanes) > selectable {
            return None;
        }
        // This domain label is part of the proof protocol.
        let mut hash = crate::suite::domain(STREAM_DOMAIN);
        hash.update(seed);
        // Read the same byte stream in large chunks so the XOF can fill multiple
        // blocks at once. Keep any unused bytes across lanes and scale retries.
        // Each word reads a pad index and a scale. A zero scale requires another read.
        let expected = (end - PAD_WORDS) * (size_of::<u64>() + size_of::<F>());
        let mut stream = Stream::new(crate::suite::expand(&hash), expected);
        let mut available = Vec::with_capacity(selectable);
        for lane in 0..self.final_lanes {
            available.clear();
            // Keep the eligible pads in index order, skipping this lane.
            let mut start = RESERVED_PAD_WORDS;
            for skip in (RESERVED_PAD_WORDS + lane..PAD_WORDS).step_by(self.final_lanes) {
                available.extend(start..skip);
                start = skip + 1;
            }
            available.extend(start..PAD_WORDS);
            for (i, pos) in self.lane_positions(lane, end).enumerate() {
                let remaining = available.len() - i;
                let mut bytes = [0; 8];
                stream.read_exact(&mut bytes)?;
                let j = i + (u64::from_le_bytes(bytes) % remaining as u64) as usize;
                available.swap(i, j);
                let scale = loop {
                    let mut bytes = [0; size_of::<F>()];
                    stream.read_exact(&mut bytes)?;
                    let scale = F::from_bytes(bytes);
                    if scale != F::ZERO {
                        break scale;
                    }
                };
                visit_mask(pos, available[i], scale);
            }
        }
        Some(())
    }

    fn visit_with_plan(
        &self,
        seed: &Seed,
        plan: Option<&MaskPlan>,
        mut visit_mask: impl FnMut(usize, usize, F),
    ) -> Option<()> {
        let Some(plan) = plan else {
            return self.visit(seed, visit_mask);
        };
        let end = self.message_end();
        if plan.layout != *self
            || plan.pads.len() != end - PAD_WORDS
            || plan.scales.len() != plan.pads.len()
        {
            return None;
        }
        let positions = (0..self.final_lanes).flat_map(|lane| self.lane_positions(lane, end));
        for (pos, (&pad, &scale)) in positions.zip(plan.pads.iter().zip(&plan.scales)) {
            visit_mask(pos, usize::from(pad), scale);
        }
        Some(())
    }

    pub(super) fn mask(&self, words: &[F], seed: &Seed) -> Option<(Vec<F>, Option<MaskPlan>)> {
        let (data, unused) = words.split_at_checked(self.active)?;
        let end = self.message_end();
        if end > self.words || unused.iter().any(|&word| word != F::ZERO) {
            return None;
        }
        let mut message = random_fields(PAD_WORDS)?;
        message.resize(self.words, F::ZERO);
        let start = end - self.active;
        let mut plan = (!crate::lowmem::active()).then(|| MaskPlan {
            layout: *self,
            pads: Vec::with_capacity(end - PAD_WORDS),
            scales: Vec::with_capacity(end - PAD_WORDS),
        });
        let mut record = |pad: usize, scale| {
            if let Some(plan) = &mut plan {
                plan.pads.push(pad as u16);
                plan.scales.push(scale);
            }
        };
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pos_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut pad_val_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit(seed, |pos, pad, scale| {
                record(pad, scale);
                pos_buf[n] = pos;
                scale_buf[n] = scale;
                pad_val_buf[n] = message[pad];
                n += 1;
                if n == STRIP {
                    crate::binary_field::mul_slices(&scale_buf, &pad_val_buf, &mut prod_buf);
                    for k in 0..STRIP {
                        let p = pos_buf[k];
                        let word = p.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                        message[p] = word + prod_buf[k];
                    }
                    n = 0;
                }
            })?;
            if n > 0 {
                crate::binary_field::mul_slices(
                    &scale_buf[..n],
                    &pad_val_buf[..n],
                    &mut prod_buf[..n],
                );
                for k in 0..n {
                    let p = pos_buf[k];
                    let word = p.checked_sub(start).map_or(F::ZERO, |i| data[i]);
                    message[p] = word + prod_buf[k];
                }
            }
            return Some((message, plan));
        }
        self.visit(seed, |pos, pad, scale| {
            record(pad, scale);
            // Words below `start` complete a block and hold no data.
            let word = pos.checked_sub(start).map_or(F::ZERO, |i| data[i]);
            message[pos] = word + scale * message[pad];
        })?;
        Some((message, plan))
    }

    pub(super) fn extend_weights(
        &self,
        weights: &[F],
        seed: &Seed,
        plan: Option<&MaskPlan>,
    ) -> Option<Vec<F>> {
        let (weights, unused) = weights.split_at_checked(self.active)?;
        if unused.iter().any(|&weight| weight != F::ZERO) {
            return None;
        }
        let end = self.message_end();
        let start = end - self.active;
        let mut result = vec![F::ZERO; self.words];
        result.get_mut(start..end)?.copy_from_slice(weights);
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pad_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut w_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit_with_plan(seed, plan, |pos, pad, scale| {
                if let Some(i) = pos.checked_sub(start) {
                    pad_buf[n] = pad;
                    scale_buf[n] = scale;
                    w_buf[n] = weights[i];
                    n += 1;
                    if n == STRIP {
                        crate::binary_field::mul_slices(&scale_buf, &w_buf, &mut prod_buf);
                        for k in 0..STRIP {
                            result[pad_buf[k]] += prod_buf[k];
                        }
                        n = 0;
                    }
                }
            })?;
            if n > 0 {
                crate::binary_field::mul_slices(&scale_buf[..n], &w_buf[..n], &mut prod_buf[..n]);
                for k in 0..n {
                    result[pad_buf[k]] += prod_buf[k];
                }
            }
            return Some(result);
        }
        self.visit_with_plan(seed, plan, |pos, pad, scale| {
            if let Some(i) = pos.checked_sub(start) {
                result[pad] += scale * weights[i];
            }
        })?;
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binary_field::dot;

    #[test]
    fn a_lane_refuses_more_words_than_it_has_eligible_pads() {
        for (final_lanes, eligible) in [(128, 1778), (256, 1785)] {
            let visits = |blocks: usize| {
                let layout = Layout {
                    active: blocks * final_lanes,
                    words: 1 << 19,
                    final_lanes,
                };
                assert_eq!(layout.selectable_pads_per_lane(), eligible);
                let mut count = 0;
                layout.visit(&[9; 32], |_, _, _| count += 1).map(|()| count)
            };
            // The last word of a full lane takes the one pad left.
            assert_eq!(visits(eligible), Some(eligible * final_lanes));
            assert_eq!(visits(eligible + 1), None);
        }
    }

    #[test]
    fn buffered_masking_matches_the_unbuffered_stream() {
        let layout = Layout {
            active: 4737,
            words: 8192,
            final_lanes: 128,
        };
        let seed = [7; 32];
        let mut visits = Vec::new();
        layout
            .visit(&seed, |pos, pad, scale| visits.push((pos, pad, scale)))
            .unwrap();

        // Replay the original small reads independently of the buffered
        // visitor. Each lane ends partway through a buffer for this layout.
        let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v2");
        hash.update(&seed);
        let mut stream = crate::suite::expand(&hash);
        let mut visits = visits.into_iter();
        let first_block = PAD_WORDS / layout.final_lanes;
        let end_block = first_block + layout.active.div_ceil(layout.final_lanes);
        for lane in 0..layout.final_lanes {
            let mut pads: Vec<_> = (RESERVED_PAD_WORDS..PAD_WORDS)
                .filter(|i| i % layout.final_lanes != lane)
                .collect();
            assert_eq!(pads.len(), layout.selectable_pads_per_lane());
            for (i, block) in (first_block..end_block).enumerate() {
                let pos = block * layout.final_lanes + lane;
                let mut index = [0; 8];
                stream.fill(&mut index);
                let offset = u64::from_le_bytes(index) % (pads.len() - i) as u64;
                pads.swap(i, i + offset as usize);
                let mut bytes = [0; 16];
                stream.fill(&mut bytes);
                let scale = F::from_bytes(bytes);
                assert_ne!(scale, F::ZERO, "the fixed seed requires no retries");
                assert_eq!(visits.next(), Some((pos, pads[i], scale)), "word {pos}");
            }
        }
        assert_eq!(visits.next(), None);
    }

    #[test]
    fn a_stream_made_ahead_reads_the_bytes_of_the_stream() {
        let seed = [9; 32];
        // A scale retry makes one read cross the end of the precomputed bytes.
        let reads = [8, 16, 8, 16, 16, 8, 16, 8, 16];
        let mut expected = crate::suite::masks(&seed);
        for ahead in [0, 24, 60, 72, 1 << 15] {
            expected.set_position(0);
            let mut stream = Stream::new(crate::suite::masks(&seed), ahead);
            for _ in 0..(ahead / 24 + 2) {
                for len in reads {
                    let mut bytes = [0; 16];
                    stream.read_exact(&mut bytes[..len]).unwrap();
                    let mut wanted = [0; 16];
                    expected.fill(&mut wanted[..len]);
                    assert_eq!(bytes, wanted, "{ahead} bytes made ahead");
                }
            }
        }
    }

    #[test]
    fn reweights_the_opening_and_assigns_distinct_unrevealed_pads() {
        let layout = Layout {
            active: 4476,
            words: 8192,
            final_lanes: 256,
        };
        let seed = [42; 32];
        let mut seen = vec![vec![false; PAD_WORDS]; layout.final_lanes];
        layout
            .visit(&seed, |pos, pad, scale| {
                let lane = pos % layout.final_lanes;
                assert!((RESERVED_PAD_WORDS..PAD_WORDS).contains(&pad));
                assert_ne!(pad % layout.final_lanes, lane);
                assert_ne!(scale, F::ZERO);
                assert!(!core::mem::replace(&mut seen[lane][pad], true));
            })
            .unwrap();
        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(72 + 891 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(33 + 19 * i as u128))
            .collect();
        let (message, plan) = layout.mask(&values, &seed).unwrap();
        let plan = plan.unwrap();
        let physical = layout.extend_weights(&weights, &seed, Some(&plan)).unwrap();
        assert_eq!(
            physical,
            layout.extend_weights(&weights, &seed, None).unwrap()
        );
        assert!(physical[..RESERVED_PAD_WORDS].iter().all(|&w| w == F::ZERO));
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }

    #[test]
    fn mixes_every_word_of_the_first_occupied_block() {
        // The first data word is the last word of its block.
        let layout = Layout {
            active: 4737,
            words: 8192,
            final_lanes: 128,
        };
        let end = layout.message_end();
        let start = end - layout.active;
        assert_eq!(start, PAD_WORDS + layout.final_lanes - 1);

        let seed = [7; 32];
        let mut mixed = vec![false; layout.words];
        layout
            .visit(&seed, |pos, _, _| {
                assert!(!core::mem::replace(&mut mixed[pos], true));
            })
            .unwrap();
        for (pos, &mixed) in mixed.iter().enumerate() {
            assert_eq!(mixed, (PAD_WORDS..end).contains(&pos));
        }

        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(5 + 77 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(9 + 31 * i as u128))
            .collect();
        let (message, plan) = layout.mask(&values, &seed).unwrap();
        let plan = plan.unwrap();
        let physical = layout.extend_weights(&weights, &seed, Some(&plan)).unwrap();
        assert_eq!(
            physical,
            layout.extend_weights(&weights, &seed, None).unwrap()
        );
        // The added words hold a scaled pad and carry no opening weight.
        layout
            .visit(&seed, |pos, pad, scale| {
                if pos < start {
                    assert_eq!(message[pos], scale * message[pad]);
                    assert_eq!(physical[pos], F::ZERO);
                }
            })
            .unwrap();
        assert!(message[end..].iter().all(|&word| word == F::ZERO));
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }
}
