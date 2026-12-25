//! Put the repeated, binary-only slots first. All remaining slots retain
//! their relative order, including every arithmetic word-addition interval.
use super::{F, Plan, ProductSum, Table, Template, Templates, Weights};
use crate::circuit::{
    binary_circuit::NO_ALIGNED_GROUP,
    relation::{Packed, WordShape},
};
use std::ops::Range;

const WORD_BITS: usize = u64::BITS as usize;

struct Segment {
    source: Range<usize>,
    first: usize,
    stride: usize,
}

pub(crate) struct SlotOrder {
    segments: Vec<Segment>,
    pub(crate) prefix: usize,
}

impl Plan {
    /// Pack grouped slots first, interleaved, from packed address `base`.
    /// Returns why the packing does not apply, so the caller can fall back
    /// to the original slot order or report the reason.
    ///
    /// The factored terminal evaluation splits each group's addresses into
    /// a lane and a slot index. That needs every group's first address to
    /// be a multiple of its width, and the width to fit within `rows`.
    pub(crate) fn slot_order(
        &self,
        rows: usize,
        base: usize,
        binary_only: impl Fn(Range<usize>) -> bool,
    ) -> Result<SlotOrder, &'static str> {
        let layout = self.alignment.as_ref().ok_or(NO_ALIGNED_GROUP)?;
        let mut prefix = 0;
        let mut starts = Vec::new();
        for &id in &layout.groups {
            let width = layout.positions[id].width;
            if width > rows {
                return Err("aligned projection group is wider than the packed rows");
            }
            if !(base + prefix).is_multiple_of(width) {
                return Err("aligned projection group starts at a misaligned packed address");
            }
            starts.push(prefix);
            prefix += width * self.blocks[id].slots.len();
        }
        let mut next = prefix;
        let mut segments = Vec::new();
        for (b, p) in self.blocks.iter().zip(&layout.positions) {
            if b.slots.is_empty() {
                continue;
            }
            let first = if p.width == 1 {
                let start = next;
                next += b.slots.len();
                start
            } else {
                if !binary_only(b.slots.clone()) {
                    return Err("aligned projection group contains a word-addition slot");
                }
                starts[p.group] + p.lane
            };
            segments.push(Segment {
                source: b.slots.clone(),
                first,
                stride: p.width,
            });
        }
        let end = self.blocks.last().map_or(0, |b| b.slots.end);
        assert_eq!(next, end);
        Ok(SlotOrder { segments, prefix })
    }
}

impl SlotOrder {
    pub(crate) fn index(&self, i: usize) -> usize {
        let seg = &self.segments[self.segments.partition_point(|s| s.source.end <= i)];
        seg.first + (i - seg.source.start) * seg.stride
    }

    /// Return `(reordered_index, stride, remaining_in_segment)` for logical slot `i`.
    pub(crate) fn segment_for(&self, i: usize) -> (usize, usize, usize) {
        let seg = &self.segments[self.segments.partition_point(|s| s.source.end <= i)];
        let offset = i - seg.source.start;
        (
            seg.first + offset * seg.stride,
            seg.stride,
            seg.source.end - i,
        )
    }

    pub(crate) fn reorder<T: Copy + Default>(&self, input: &[T]) -> Vec<T> {
        let mut dst = vec![T::default(); input.len()];
        for s in &self.segments {
            let src = &input[s.source.clone()];
            if s.stride == 1 {
                dst[s.first..s.first + src.len()].copy_from_slice(src);
            } else {
                for (i, &x) in src.iter().enumerate() {
                    dst[s.first + i * s.stride] = x;
                }
            }
        }
        dst
    }

    /// Parallel reorder of `u8` witness bits without strided cache-line bouncing across threads.
    #[cfg(feature = "experimental-circuit")]
    pub(crate) fn reorder_u8_par(&self, input: &[u8]) -> Vec<u8> {
        #[cfg(feature = "multicore")]
        if input.len() >= 65_536 && crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            let mut dst = vec![0u8; input.len()];
            // Build non-overlapping output regions: each stride-1 segment is its own region,
            // and all lanes of a strided group `(group_start, stride, len)` form one contiguous region.
            enum Region {
                Copy {
                    dst_start: usize,
                    src_start: usize,
                    len: usize,
                },
                Interleave {
                    dst_start: usize,
                    stride: usize,
                    len: usize,
                    lane_srcs: Vec<usize>,
                },
            }
            impl Region {
                fn dst_start(&self) -> usize {
                    match self {
                        Self::Copy { dst_start, .. } | Self::Interleave { dst_start, .. } => {
                            *dst_start
                        }
                    }
                }
                fn dst_len(&self) -> usize {
                    match self {
                        Self::Copy { len, .. } => *len,
                        Self::Interleave { stride, len, .. } => *stride * *len,
                    }
                }
            }

            let mut groups: std::collections::BTreeMap<(usize, usize), (usize, Vec<usize>)> =
                std::collections::BTreeMap::new();
            let mut regions: Vec<Region> = Vec::with_capacity(self.segments.len());
            for s in &self.segments {
                let len = s.source.len();
                if s.stride == 1 {
                    regions.push(Region::Copy {
                        dst_start: s.first,
                        src_start: s.source.start,
                        len,
                    });
                } else {
                    let lane = s.first % s.stride;
                    let group_start = s.first - lane;
                    let entry = groups
                        .entry((group_start, s.stride))
                        .or_insert_with(|| (len, vec![usize::MAX; s.stride]));
                    debug_assert_eq!(entry.0, len);
                    entry.1[lane] = s.source.start;
                }
            }
            for ((dst_start, stride), (len, lane_srcs)) in groups {
                debug_assert!(lane_srcs.iter().all(|&s| s != usize::MAX));
                regions.push(Region::Interleave {
                    dst_start,
                    stride,
                    len,
                    lane_srcs,
                });
            }
            regions.sort_unstable_by_key(Region::dst_start);

            let mut tasks: Vec<(Region, &mut [u8])> = Vec::with_capacity(regions.len());
            let mut rem = dst.as_mut_slice();
            let mut cur = 0usize;
            for r in regions {
                let gap = r.dst_start() - cur;
                let (_, after_gap) = rem.split_at_mut(gap);
                let (slice, rest) = after_gap.split_at_mut(r.dst_len());
                cur = r.dst_start() + r.dst_len();
                rem = rest;
                tasks.push((r, slice));
            }
            tasks.into_par_iter().for_each(|(r, out)| match r {
                Region::Copy { src_start, len, .. } => {
                    out.copy_from_slice(&input[src_start..src_start + len]);
                }
                Region::Interleave {
                    stride,
                    len,
                    lane_srcs,
                    ..
                } => {
                    let chunk_slots = len.div_ceil(12).max(256);
                    out.par_chunks_mut(chunk_slots * stride)
                        .enumerate()
                        .for_each(|(c_idx, dst_chunk)| {
                            let s0 = c_idx * chunk_slots;
                            let count = dst_chunk.len() / stride;
                            for i in 0..count {
                                let row = &mut dst_chunk[i * stride..(i + 1) * stride];
                                for (dst_byte, &src_base) in row.iter_mut().zip(&lane_srcs) {
                                    *dst_byte = input[src_base + s0 + i];
                                }
                            }
                        });
                }
            });
            return dst;
        }
        self.reorder(input)
    }

    /// Apply the permutation to packed bits. Contiguous segments copy
    /// whole words and interleaved segments spread a word into their lanes.
    pub(crate) fn reorder_packed(
        &self,
        input: &Packed,
        len: usize,
    ) -> Result<Packed, &'static str> {
        let mut dst = Packed::new(len);
        for segment in &self.segments {
            match segment.stride {
                1 => {
                    for offset in (0..segment.source.len()).step_by(WORD_BITS) {
                        let width = (segment.source.len() - offset).min(WORD_BITS) as u8;
                        let word = input.read(WordShape {
                            bit: segment.source.start + offset,
                            width,
                        });
                        dst.write(
                            WordShape {
                                bit: segment.first + offset,
                                width,
                            },
                            word,
                        )?;
                    }
                }
                2 => interleave::<2>(segment, input, &mut dst),
                4 => interleave::<4>(segment, input, &mut dst),
                8 => interleave::<8>(segment, input, &mut dst),
                16 => interleave::<16>(segment, input, &mut dst),
                32 => interleave::<32>(segment, input, &mut dst),
                stride => {
                    for (i, bit) in segment.source.clone().enumerate() {
                        let to = segment.first + i * stride;
                        dst.words[to / WORD_BITS] |= u64::from(input.bit(bit)) << (to % WORD_BITS);
                    }
                }
            }
        }
        Ok(dst)
    }
}

/// Move the low `64 / STRIDE` bits to positions 0, STRIDE, 2 * STRIDE, etc.
/// Each step splits a group in two and fills the gaps with zeros.
#[inline]
fn spread<const STRIDE: usize>(mut word: u64) -> u64 {
    let mut half = WORD_BITS / STRIDE / 2;
    while half > 0 {
        let repeat = u64::MAX / ((1 << (half * STRIDE)) - 1);
        let mask = repeat * ((1 << half) - 1);
        word = (word | (word << ((STRIDE - 1) * half))) & mask;
        half /= 2;
    }
    word
}

fn interleave<const STRIDE: usize>(segment: &Segment, input: &Packed, dst: &mut Packed) {
    let bits_per_word = WORD_BITS / STRIDE;
    let mask = (1 << bits_per_word) - 1;
    let shift = segment.first % WORD_BITS;
    let words = &mut dst.words[segment.first / WORD_BITS..];
    let mut index = 0;
    for offset in (0..segment.source.len()).step_by(WORD_BITS) {
        let width = (segment.source.len() - offset).min(WORD_BITS);
        let word = input.read(WordShape {
            bit: segment.source.start + offset,
            width: width as u8,
        });
        for bit in (0..width).step_by(bits_per_word) {
            let take = (width - bit).min(bits_per_word);
            let spaced = spread::<STRIDE>((word >> bit) & mask);
            words[index] |= spaced << shift;
            // An unaligned lane can spill into the next word.
            if shift + (take - 1) * STRIDE >= WORD_BITS {
                words[index + 1] |= spaced >> (WORD_BITS - shift);
            }
            index += 1;
        }
    }
}

pub(in crate::circuit::binary_circuit::projection) struct Shared {
    #[cfg(test)]
    pub(super) storage: super::tests::StoragePaths,
    pub(super) templates: Templates,
    pub(super) updates: Vec<(usize, Vec<(usize, F)>)>,
}

impl Shared {
    // Packed address = base + width * local_slot + lane. The low row
    // coordinates select the lane for every slot in this group. Contract
    // those coordinates with each lane scale just once.
    pub(in crate::circuit::binary_circuit::projection) fn evaluate(
        &self,
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
    ) -> F {
        match &self.templates {
            Templates::Ordinary(t) => {
                self.evaluate_templates(t, plan, rows, columns, address, true)
            }
            Templates::Layered(t) => self.evaluate_templates(t, plan, rows, columns, address, true),
        }
    }

    #[cfg(all(feature = "multicore", feature = "experimental-circuit"))]
    pub(in crate::circuit::binary_circuit::projection) fn evaluate_serial(
        &self,
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
    ) -> F {
        match &self.templates {
            Templates::Ordinary(t) => {
                self.evaluate_templates(t, plan, rows, columns, address, false)
            }
            Templates::Layered(t) => {
                self.evaluate_templates(t, plan, rows, columns, address, false)
            }
        }
    }

    fn evaluate_templates<const N: usize>(
        &self,
        templates: &[Template<N>],
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
        allow_par: bool,
    ) -> F {
        if cfg!(feature = "experimental-circuit") || crate::binary_field::opt_f_enabled() {
            return self
                .evaluate_templates_fast(templates, plan, rows, columns, address, allow_par);
        }
        let layout = plan.alignment.as_ref().unwrap();
        let mut result = ProductSum::default();
        let mut lanes = vec![];
        let mut high = vec![];
        for (&id, t) in layout.groups.iter().zip(templates) {
            let slots = &plan.blocks[id].slots;
            let width = t.scales.len();
            if lanes.len() != width {
                (lanes, high) = Table(rows, columns).split(width);
            }
            let base = address(slots.start);
            // `Plan::slot_order` refuses any layout that breaks this.
            assert_eq!(base % width, 0, "misaligned shared slot group");
            let mut scales = [F::ZERO; N];
            for (scale, &lane) in t.scales.iter().zip(&lanes) {
                for (out, &x) in scales.iter_mut().zip(scale) {
                    *out += lane * x;
                }
            }
            let mut pos = base / width;
            let mut offset = 0;
            while offset < slots.len() {
                let row = pos % high.len();
                let count = (slots.len() - offset).min(high.len() - row);
                let mut part = ProductSum::default();
                let mut terms: [ProductSum; N] = std::array::from_fn(|_| ProductSum::default());
                let coefficients = &t.components[1 + offset..1 + offset + count];
                for (entry, &weight) in coefficients.iter().zip(&high[row..row + count]) {
                    for (term, x) in terms.iter_mut().zip(entry.0) {
                        term.add(x, weight);
                    }
                }
                for (term, scale) in terms.into_iter().zip(scales) {
                    part.add(term.sum(), scale);
                }
                result.add(part.sum(), columns[pos / high.len()]);
                offset += count;
                pos += count;
            }
        }
        for (id, updates) in &self.updates {
            let first = address(plan.blocks[*id].slots.start);
            let stride = layout.positions[*id].width;
            for &(register, weight) in updates {
                result.add(
                    weight,
                    Table(rows, columns).at(first + (register - 1) * stride),
                );
            }
        }
        result.sum()
    }

    fn evaluate_templates_fast<const N: usize>(
        &self,
        templates: &[Template<N>],
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
        allow_par: bool,
    ) -> F {
        #[cfg(not(feature = "multicore"))]
        let _ = allow_par;
        let layout = plan.alignment.as_ref().unwrap();
        // Split `rows` once per distinct group width (typically 1 or 2 widths).
        let mut splits: Vec<(usize, Vec<F>, Vec<F>)> = Vec::new();
        let find_split = |splits: &mut Vec<(usize, Vec<F>, Vec<F>)>, width: usize| -> usize {
            if let Some(pos) = splits.iter().position(|(w, _, _)| *w == width) {
                return pos;
            }
            let (lanes, high) = Table(rows, columns).split(width);
            splits.push((width, lanes, high));
            splits.len() - 1
        };

        let mut group_scales: Vec<[F; N]> = Vec::with_capacity(templates.len());
        let mut tmpl_tasks: Vec<(usize, usize, usize, usize, usize, usize)> = Vec::new();
        const CHUNK: usize = 2048;
        for (g_idx, (&id, t)) in layout.groups.iter().zip(templates).enumerate() {
            let slots = &plan.blocks[id].slots;
            let width = t.scales.len();
            let split_idx = find_split(&mut splits, width);
            let lanes = &splits[split_idx].1;
            let high_len = splits[split_idx].2.len();
            let base = address(slots.start);
            // `Plan::slot_order` refuses any layout that breaks this.
            assert_eq!(base % width, 0, "misaligned shared slot group");
            let mut scales = [F::ZERO; N];
            for (scale, &lane) in t.scales.iter().zip(lanes) {
                for (out, &x) in scales.iter_mut().zip(scale) {
                    *out += lane * x;
                }
            }
            group_scales.push(scales);
            let mut pos = base / width;
            let mut offset = 0;
            while offset < slots.len() {
                let row = pos % high_len;
                let col = pos / high_len;
                let count = (slots.len() - offset).min(high_len - row);
                let mut done = 0;
                while done < count {
                    let take = (count - done).min(CHUNK);
                    tmpl_tasks.push((g_idx, split_idx, offset + done, row + done, take, col));
                    done += take;
                }
                offset += count;
                pos += count;
            }
        }

        // Pre-resolve block first addresses & split indices so update blocks run cleanly in parallel.
        let mut update_meta: Vec<(usize, usize, usize, usize)> =
            Vec::with_capacity(self.updates.len());
        for (idx, (id, _)) in self.updates.iter().enumerate() {
            let first = address(plan.blocks[*id].slots.start);
            let width = layout.positions[*id].width;
            let split_idx = find_split(&mut splits, width);
            update_meta.push((idx, first, width, split_idx));
        }

        let eval_tmpl_task = |&(g_idx, split_idx, offset, row, take, col): &(
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
        )|
         -> F {
            let high = &splits[split_idx].2;
            let coeffs = &templates[g_idx].components[1 + offset..1 + offset + take];
            let dots = super::super::execute::dot_components(coeffs, &high[row..row + take]);
            let mut part = ProductSum::default();
            for (d, s) in dots.into_iter().zip(group_scales[g_idx]) {
                part.add(d, s);
            }
            part.sum() * columns[col]
        };

        let eval_update_block =
            |&(idx, first, width, split_idx): &(usize, usize, usize, usize)| -> F {
                let (_, updates) = &self.updates[idx];
                if updates.is_empty() {
                    return F::ZERO;
                }
                let (_, lanes, high) = &splits[split_idx];
                let high_len = high.len();
                let high_mask = high_len - 1;
                let high_shift = high_len.trailing_zeros();
                let lane = first % width;
                let base_pos = first / width;
                let lane_weight = lanes[lane];

                const STRIP: usize = 64;
                let mut w_buf = [F::ZERO; STRIP];
                let mut h_buf = [F::ZERO; STRIP];
                let mut n = 0usize;
                let mut cur_col = usize::MAX;
                let mut col_sum = ProductSum::default();
                let mut block_acc = ProductSum::default();
                for &(register, weight) in updates {
                    let pos = base_pos + (register - 1);
                    let col = pos >> high_shift;
                    if col != cur_col {
                        if n > 0 {
                            col_sum.add_pairs(&w_buf[..n], &h_buf[..n]);
                            n = 0;
                        }
                        if cur_col != usize::MAX {
                            block_acc.add(std::mem::take(&mut col_sum).sum(), columns[cur_col]);
                        }
                        cur_col = col;
                    }
                    w_buf[n] = weight;
                    h_buf[n] = high[pos & high_mask];
                    n += 1;
                    if n == STRIP {
                        col_sum.add_pairs(&w_buf, &h_buf);
                        n = 0;
                    }
                }
                if n > 0 {
                    col_sum.add_pairs(&w_buf[..n], &h_buf[..n]);
                }
                if cur_col != usize::MAX {
                    block_acc.add(col_sum.sum(), columns[cur_col]);
                }
                block_acc.sum() * lane_weight
            };

        #[cfg(feature = "multicore")]
        if allow_par
            && cfg!(feature = "experimental-circuit")
            && crate::multicore::current_num_threads() > 1
        {
            use crate::multicore::prelude::*;
            let (tmpl_sum, upd_sum) = crate::multicore::join(
                || {
                    tmpl_tasks
                        .par_iter()
                        .map(eval_tmpl_task)
                        .reduce(|| F::ZERO, |a, b| a + b)
                },
                || {
                    let min_len = update_meta.len().div_ceil(12).max(2);
                    update_meta
                        .par_iter()
                        .with_min_len(min_len)
                        .map(eval_update_block)
                        .reduce(|| F::ZERO, |a, b| a + b)
                },
            );
            return tmpl_sum + upd_sum;
        }
        let tmpl_sum = tmpl_tasks
            .iter()
            .fold(F::ZERO, |acc, task| acc + eval_tmpl_task(task));
        let upd_sum = update_meta
            .iter()
            .fold(F::ZERO, |acc, meta| acc + eval_update_block(meta));
        tmpl_sum + upd_sum
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_order_matches_bit_order_at_unaligned_boundaries() {
        for stride in [2, 4, 8, 16, 32, 64, 128] {
            let group_start = 6;
            let lane_len = 69;
            let group_end = group_start + stride * lane_len;
            let len = group_end + 75;
            let mut segments = vec![
                Segment {
                    source: 0..3,
                    first: 0,
                    stride: 2,
                },
                Segment {
                    source: 3..6,
                    first: 1,
                    stride: 2,
                },
            ];
            segments.extend((0..stride).map(|lane| {
                let start = group_start + lane * lane_len;
                Segment {
                    source: start..start + lane_len,
                    first: group_start + lane,
                    stride,
                }
            }));
            segments.push(Segment {
                source: group_end..len,
                first: group_end,
                stride: 1,
            });
            let order = SlotOrder {
                segments,
                prefix: group_end,
            };

            let bits: Vec<_> = (0..len)
                .map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 60 & 1 != 0)
                .collect();
            let mut packed = Packed::new(len);
            for (bit, &value) in bits.iter().enumerate() {
                packed
                    .write(WordShape { bit, width: 1 }, u64::from(value))
                    .unwrap();
            }
            let actual = order.reorder_packed(&packed, len).unwrap();
            for (bit, expected) in order.reorder(&bits).into_iter().enumerate() {
                assert_eq!(actual.bit(bit), expected, "stride {stride}, bit {bit}");
            }
        }
    }
}
