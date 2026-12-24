//! Lane-aware witness masking for the compact BEEP profile.
//!
//! The public mixer adds a scaled pad to each data word. Its anchor holds
//! the same pad, so assigning a matching coefficient at the anchor preserves
//! the opening. The lane rule covers the tested Boolean fold schedules.
//! Joint hiding for the full Fiat–Shamir transcript remains an open argument.
//!
//! The mixer covers whole final-fold blocks. The final message sends one
//! combination of each block, and the row at the zero point opens the first
//! pad of every lane. A data word alone in its block would rest on a single
//! pad, so the words below the first data word in its block are mixed too.

use super::{F, Seed, random_fields};
#[cfg(feature = "multicore")]
use crate::multicore::prelude::*;
use std::io::{BufReader, Read};

pub(super) const PAD_WORDS: usize = 2048;

pub(super) struct Layout {
    pub(super) active: usize,
    pub(super) words: usize,
    pub(super) final_lanes: usize,
}

#[cfg(feature = "multicore")]
enum ParallelMixerError {
    InvalidLayout,
    ZeroScale,
}

impl Layout {
    /// Select distinct pads within each lane and exclude pads in that lane.
    /// Mixing starts at the block boundary at or below the first data word.
    fn visit(&self, seed: &Seed, mut mix: impl FnMut(usize, usize, F)) -> Option<()> {
        let start = self.words.checked_sub(self.active)?;
        let first_block = start - start % self.final_lanes;
        if first_block < PAD_WORDS {
            return None;
        }
        let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
        hash.update(seed);
        // Read the same byte stream in large chunks so the XOF can fill multiple
        // blocks at once. Keep any unused bytes across lanes and scale retries.
        let mut stream = BufReader::new(crate::suite::expand(&hash));
        let mut available = Vec::with_capacity(PAD_WORDS);
        for lane in 0..self.final_lanes {
            available.clear();
            available.extend((0..PAD_WORDS).filter(|i| i % self.final_lanes != lane));
            let first = first_block + lane;
            for (i, pos) in (first..self.words).step_by(self.final_lanes).enumerate() {
                let remaining = available.len().checked_sub(i).filter(|&n| n > 0)?;
                let mut bytes = [0; 8];
                stream.read_exact(&mut bytes).ok()?;
                let j = i + (u64::from_le_bytes(bytes) % remaining as u64) as usize;
                available.swap(i, j);
                let scale = loop {
                    let mut bytes = [0; size_of::<F>()];
                    stream.read_exact(&mut bytes).ok()?;
                    let scale = F::from_bytes(bytes);
                    if scale != F::ZERO {
                        break scale;
                    }
                };
                mix(pos, available[i], scale);
            }
        }
        Some(())
    }

    pub(super) fn mask(&self, words: &[F], seed: &Seed) -> Option<Vec<F>> {
        let (data, unused) = words.split_at_checked(self.active)?;
        if unused.iter().any(|&word| word != F::ZERO) {
            return None;
        }
        let mut message = random_fields(PAD_WORDS)?;
        message.resize(self.words, F::ZERO);
        let start = self.words - self.active;
        #[cfg(feature = "multicore")]
        if self.final_lanes >= 4
            && self.words.is_multiple_of(self.final_lanes)
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let first_block = start - start % self.final_lanes;
            if first_block < PAD_WORDS {
                return None;
            }
            let blocks_per_lane = (self.words - first_block) / self.final_lanes;
            if blocks_per_lane > 0 {
                let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
                hash.update(seed);
                let base_stream = crate::suite::expand(&hash);
                let pads = &message[..PAD_WORDS];
                let lane_bytes = blocks_per_lane * (8 + size_of::<F>());
                let lanes_per_task = self.final_lanes.div_ceil(12).max(1);
                let use_f = crate::binary_field::opt_f_enabled();
                let lanes_res: Result<Vec<Vec<F>>, ParallelMixerError> = (0..self.final_lanes)
                    .into_par_iter()
                    .with_min_len(lanes_per_task)
                    .map(|lane| {
                        let mut available: Vec<usize> = (0..PAD_WORDS)
                            .filter(|i| i % self.final_lanes != lane)
                            .collect();
                        if blocks_per_lane > available.len() {
                            return Err(ParallelMixerError::InvalidLayout);
                        }
                        let mut stream = base_stream.clone();
                        stream.set_position((lane * lane_bytes) as u64);
                        let mut buf = vec![0u8; lane_bytes];
                        stream.fill(&mut buf);
                        let mut out = Vec::with_capacity(blocks_per_lane);
                        if use_f {
                            const STRIP: usize = 64;
                            let mut word_buf = [F::ZERO; STRIP];
                            let mut scale_buf = [F::ZERO; STRIP];
                            let mut pad_val_buf = [F::ZERO; STRIP];
                            let mut prod_buf = [F::ZERO; STRIP];
                            let mut n = 0usize;
                            for i in 0..blocks_per_lane {
                                let remaining = available.len() - i;
                                let entry = &buf[i * 24..(i + 1) * 24];
                                let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                                let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                                if scale == F::ZERO {
                                    return Err(ParallelMixerError::ZeroScale);
                                }
                                let j = i + (idx % remaining as u64) as usize;
                                available.swap(i, j);
                                let pos = first_block + i * self.final_lanes + lane;
                                word_buf[n] = pos.checked_sub(start).map_or(F::ZERO, |k| data[k]);
                                scale_buf[n] = scale;
                                pad_val_buf[n] = pads[available[i]];
                                n += 1;
                                if n == STRIP {
                                    crate::binary_field::mul_slices(
                                        &scale_buf,
                                        &pad_val_buf,
                                        &mut prod_buf,
                                    );
                                    for k in 0..STRIP {
                                        out.push(word_buf[k] + prod_buf[k]);
                                    }
                                    n = 0;
                                }
                            }
                            if n > 0 {
                                crate::binary_field::mul_slices(
                                    &scale_buf[..n],
                                    &pad_val_buf[..n],
                                    &mut prod_buf[..n],
                                );
                                for k in 0..n {
                                    out.push(word_buf[k] + prod_buf[k]);
                                }
                            }
                        } else {
                            for i in 0..blocks_per_lane {
                                let remaining = available.len() - i;
                                let entry = &buf[i * 24..(i + 1) * 24];
                                let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                                let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                                if scale == F::ZERO {
                                    return Err(ParallelMixerError::ZeroScale);
                                }
                                let j = i + (idx % remaining as u64) as usize;
                                available.swap(i, j);
                                let pos = first_block + i * self.final_lanes + lane;
                                let word = pos.checked_sub(start).map_or(F::ZERO, |k| data[k]);
                                out.push(word + scale * pads[available[i]]);
                            }
                        }
                        Ok(out)
                    })
                    .collect();
                match lanes_res {
                    Ok(lanes) => {
                        for (lane, values) in lanes.into_iter().enumerate() {
                            for (i, val) in values.into_iter().enumerate() {
                                message[first_block + i * self.final_lanes + lane] = val;
                            }
                        }
                        return Some(message);
                    }
                    Err(ParallelMixerError::InvalidLayout) => return None,
                    Err(ParallelMixerError::ZeroScale) => {
                        // Fall through to exact serial visitor on the 2^-128 zero-scale case.
                    }
                }
            }
        }
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pos_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut pad_val_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit(seed, |pos, pad, scale| {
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
            return Some(message);
        }
        self.visit(seed, |pos, pad, scale| {
            // Words below `start` complete a block and hold no data.
            let word = pos.checked_sub(start).map_or(F::ZERO, |i| data[i]);
            message[pos] = word + scale * message[pad];
        })?;
        Some(message)
    }

    pub(super) fn extend_weights(&self, weights: &[F], seed: &Seed) -> Option<Vec<F>> {
        let (weights, unused) = weights.split_at_checked(self.active)?;
        if unused.iter().any(|&weight| weight != F::ZERO) {
            return None;
        }
        let start = self.words - self.active;
        let mut result = vec![F::ZERO; self.words];
        result[start..].copy_from_slice(weights);
        #[cfg(feature = "multicore")]
        if self.final_lanes >= 4
            && self.words.is_multiple_of(self.final_lanes)
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            let first_block = start - start % self.final_lanes;
            if first_block < PAD_WORDS {
                return None;
            }
            let blocks_per_lane = (self.words - first_block) / self.final_lanes;
            if blocks_per_lane > 0 {
                let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
                hash.update(seed);
                let base_stream = crate::suite::expand(&hash);
                let lane_bytes = blocks_per_lane * (8 + size_of::<F>());
                let lanes_per_task = self.final_lanes.div_ceil(12).max(1);
                let num_tasks = self.final_lanes.div_ceil(lanes_per_task);
                let use_f = crate::binary_field::opt_f_enabled();
                let task_accs: Result<Vec<Vec<F>>, ParallelMixerError> = (0..num_tasks)
                    .into_par_iter()
                    .map(|task| {
                        let lane_start = task * lanes_per_task;
                        let lane_end = (lane_start + lanes_per_task).min(self.final_lanes);
                        let mut pad_acc = vec![F::ZERO; PAD_WORDS];
                        let mut available = Vec::with_capacity(PAD_WORDS);
                        let mut buf = vec![0u8; lane_bytes];
                        const STRIP: usize = 64;
                        let mut pad_buf = [0usize; STRIP];
                        let mut scale_buf = [F::ZERO; STRIP];
                        let mut w_buf = [F::ZERO; STRIP];
                        let mut prod_buf = [F::ZERO; STRIP];
                        for lane in lane_start..lane_end {
                            available.clear();
                            available
                                .extend((0..PAD_WORDS).filter(|i| i % self.final_lanes != lane));
                            if blocks_per_lane > available.len() {
                                return Err(ParallelMixerError::InvalidLayout);
                            }
                            let mut stream = base_stream.clone();
                            stream.set_position((lane * lane_bytes) as u64);
                            stream.fill(&mut buf);
                            if use_f {
                                let mut n = 0usize;
                                for i in 0..blocks_per_lane {
                                    let remaining = available.len() - i;
                                    let entry = &buf[i * 24..(i + 1) * 24];
                                    let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                                    let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                                    if scale == F::ZERO {
                                        return Err(ParallelMixerError::ZeroScale);
                                    }
                                    let j = i + (idx % remaining as u64) as usize;
                                    available.swap(i, j);
                                    let pos = first_block + i * self.final_lanes + lane;
                                    if let Some(k) = pos.checked_sub(start) {
                                        pad_buf[n] = available[i];
                                        scale_buf[n] = scale;
                                        w_buf[n] = weights[k];
                                        n += 1;
                                        if n == STRIP {
                                            crate::binary_field::mul_slices(
                                                &scale_buf,
                                                &w_buf,
                                                &mut prod_buf,
                                            );
                                            for m in 0..STRIP {
                                                pad_acc[pad_buf[m]] += prod_buf[m];
                                            }
                                            n = 0;
                                        }
                                    }
                                }
                                if n > 0 {
                                    crate::binary_field::mul_slices(
                                        &scale_buf[..n],
                                        &w_buf[..n],
                                        &mut prod_buf[..n],
                                    );
                                    for m in 0..n {
                                        pad_acc[pad_buf[m]] += prod_buf[m];
                                    }
                                }
                            } else {
                                for i in 0..blocks_per_lane {
                                    let remaining = available.len() - i;
                                    let entry = &buf[i * 24..(i + 1) * 24];
                                    let idx = u64::from_le_bytes(entry[..8].try_into().unwrap());
                                    let scale = F::from_bytes(entry[8..24].try_into().unwrap());
                                    if scale == F::ZERO {
                                        return Err(ParallelMixerError::ZeroScale);
                                    }
                                    let j = i + (idx % remaining as u64) as usize;
                                    available.swap(i, j);
                                    let pos = first_block + i * self.final_lanes + lane;
                                    if let Some(k) = pos.checked_sub(start) {
                                        pad_acc[available[i]] += scale * weights[k];
                                    }
                                }
                            }
                        }
                        Ok(pad_acc)
                    })
                    .collect();
                match task_accs {
                    Ok(accs) => {
                        for acc in accs {
                            for (dst, src) in result[..PAD_WORDS].iter_mut().zip(acc) {
                                *dst += src;
                            }
                        }
                        return Some(result);
                    }
                    Err(ParallelMixerError::InvalidLayout) => return None,
                    Err(ParallelMixerError::ZeroScale) => {
                        // Fall through to exact serial visitor on the 2^-128 zero-scale case.
                    }
                }
            }
        }
        if crate::binary_field::opt_f_enabled() {
            const STRIP: usize = 64;
            let mut pad_buf = [0usize; STRIP];
            let mut scale_buf = [F::ZERO; STRIP];
            let mut w_buf = [F::ZERO; STRIP];
            let mut prod_buf = [F::ZERO; STRIP];
            let mut n = 0usize;
            self.visit(seed, |pos, pad, scale| {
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
        self.visit(seed, |pos, pad, scale| {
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
    fn buffered_mixer_matches_the_unbuffered_stream() {
        let layout = Layout {
            active: 5761,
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
        let mut hash = crate::suite::domain("Halo2 BEEP compact mixer v1");
        hash.update(&seed);
        let mut stream = crate::suite::expand(&hash);
        let mut visits = visits.into_iter();
        let first_block = (layout.words - layout.active) / layout.final_lanes;
        for lane in 0..layout.final_lanes {
            let mut pads: Vec<_> = (0..PAD_WORDS)
                .filter(|i| i % layout.final_lanes != lane)
                .collect();
            for (i, block) in (first_block..layout.words / layout.final_lanes).enumerate() {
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
    fn reweights_the_opening_and_assigns_distinct_unrevealed_pads() {
        let layout = Layout {
            active: 5500,
            words: 8192,
            final_lanes: 256,
        };
        let seed = [42; 32];
        let mut seen = vec![vec![false; PAD_WORDS]; layout.final_lanes];
        layout
            .visit(&seed, |pos, pad, scale| {
                let lane = pos % layout.final_lanes;
                assert_ne!(pad % layout.final_lanes, lane);
                assert_ne!(scale, F::ZERO);
                assert!(!std::mem::replace(&mut seen[lane][pad], true));
            })
            .unwrap();
        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(72 + 891 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(33 + 19 * i as u128))
            .collect();
        let message = layout.mask(&values, &seed).unwrap();
        let physical = layout.extend_weights(&weights, &seed).unwrap();
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }

    #[test]
    fn mixes_every_word_of_the_first_occupied_block() {
        // The first data word is the last word of its block.
        let layout = Layout {
            active: 5761,
            words: 8192,
            final_lanes: 128,
        };
        let start = layout.words - layout.active;
        let first_block = start - start % layout.final_lanes;
        assert_eq!(start, first_block + layout.final_lanes - 1);
        assert!(first_block > PAD_WORDS);

        let seed = [7; 32];
        let mut mixed = vec![false; layout.words];
        layout
            .visit(&seed, |pos, _, _| {
                assert!(!std::mem::replace(&mut mixed[pos], true));
            })
            .unwrap();
        for (pos, &mixed) in mixed.iter().enumerate() {
            assert_eq!(mixed, pos >= first_block);
        }

        let values: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(5 + 77 * i as u128))
            .collect();
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(9 + 31 * i as u128))
            .collect();
        let message = layout.mask(&values, &seed).unwrap();
        let physical = layout.extend_weights(&weights, &seed).unwrap();
        // The added words hold a scaled pad and carry no opening weight.
        layout
            .visit(&seed, |pos, pad, scale| {
                if pos < start {
                    assert_eq!(message[pos], scale * message[pad]);
                    assert_eq!(physical[pos], F::ZERO);
                }
            })
            .unwrap();
        assert!(
            message[PAD_WORDS..first_block]
                .iter()
                .all(|&word| word == F::ZERO)
        );
        assert_eq!(dot(&physical, &message), dot(&weights, &values));
    }

    #[test]
    fn parallel_extend_weights_matches_serial_visit() {
        let layout = Layout {
            active: 5761,
            words: 8192,
            final_lanes: 128,
        };
        let seed = [0x3c; 32];
        let weights: Vec<_> = (0..layout.active)
            .map(|i| F::from_bits(17 + 919 * i as u128))
            .collect();
        let actual = layout.extend_weights(&weights, &seed).unwrap();
        let start = layout.words - layout.active;
        let mut expected = vec![F::ZERO; layout.words];
        expected[start..].copy_from_slice(&weights);
        layout
            .visit(&seed, |pos, pad, scale| {
                if let Some(i) = pos.checked_sub(start) {
                    expected[pad] += scale * weights[i];
                }
            })
            .unwrap();
        assert_eq!(actual, expected);
    }
}
