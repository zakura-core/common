//! Put the repeated, binary-only slots first. All remaining slots retain
//! their relative order, including every arithmetic word-addition interval.
use super::{Components, F, Plan, ProductSum, Table, Template, Templates, Weights};
use crate::circuit::binary_circuit::{Bits, NO_ALIGNED_GROUP};
use crate::multicore::{TheBestReduce, prelude::*};
use std::ops::Range;

const LANES_PER_BYTE: usize = u8::BITS as usize;
const BYTE_PATTERNS: usize = 1 << LANES_PER_BYTE;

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

    /// Write the order for a key digest: the slots each segment takes, the
    /// place of its first and the distance between its places.
    pub(crate) fn absorb(&self, hash: &mut crate::transcript::BufferedHasher<'_>) {
        let number = |hash: &mut crate::transcript::BufferedHasher<'_>, n: usize| {
            hash.update(&(n as u64).to_le_bytes());
        };
        number(hash, self.prefix);
        number(hash, self.segments.len());
        for segment in &self.segments {
            for n in [
                segment.source.start,
                segment.source.end,
                segment.first,
                segment.stride,
            ] {
                number(hash, n);
            }
        }
    }

    /// Where the order puts the slots `slots`, as runs of places, for slots
    /// that no group interleaves.
    ///
    /// # Panics
    ///
    /// Panics if a group interleaves one of them.
    pub(crate) fn places(&self, slots: Range<usize>, visit: &mut impl FnMut(Range<usize>)) {
        let mut at = self
            .segments
            .partition_point(|s| s.source.end <= slots.start);
        let mut next = slots.start;
        while next < slots.end {
            let segment = &self.segments[at];
            assert_eq!(segment.stride, 1, "a grouped slot is binary-only");
            let end = slots.end.min(segment.source.end);
            let first = segment.first + (next - segment.source.start);
            visit(first..first + (end - next));
            next = end;
            at += 1;
        }
    }

    #[cfg(test)]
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
}

impl SlotOrder {
    /// The first `len` bits of `input` in this order, as [`Self::reorder`]
    /// gives them.
    ///
    /// The blocks of a group take turns: bit `i` of lane `l` goes to
    /// `first + i * width + l`. Read as a matrix with a row for each lane,
    /// that writes the columns one after another, so the lanes are moved a
    /// square of bits at a time by transposing it.
    pub(crate) fn reorder_bits(&self, input: &Bits, len: usize) -> Bits {
        let mut output = Bits::new(len);
        // The lanes of a group, by where the group starts.
        let mut groups = std::collections::BTreeMap::<_, Vec<&Segment>>::new();
        for segment in &self.segments {
            if segment.stride == 1 {
                output.copy(
                    segment.first,
                    input,
                    segment.source.start,
                    segment.source.len(),
                );
            } else {
                let start = segment.first - segment.first % segment.stride;
                let key = (start, segment.stride, segment.source.len());
                groups.entry(key).or_default().push(segment);
            }
        }
        let mut rows = [0u64; SQUARE];
        for ((start, width, slots), mut lanes) in groups {
            lanes.sort_unstable_by_key(|lane| lane.first);
            let whole = width.is_power_of_two()
                && lanes.len() == width
                && lanes
                    .iter()
                    .zip(start..)
                    .all(|(lane, first)| lane.first == first);
            if !whole {
                // Not every lane of the group: move its bits one by one.
                for lane in lanes {
                    for (i, bit) in lane.source.clone().enumerate() {
                        output.set(lane.first + i * width, input.get(bit));
                    }
                }
                continue;
            }
            let side = width.min(SQUARE);
            for lanes in lanes.chunks(side) {
                let lane = lanes[0].first - start;
                for slot in (0..slots).step_by(side) {
                    let count = (slots - slot).min(side);
                    for (row, lane) in rows.iter_mut().zip(lanes) {
                        *row = input.window(lane.source.start + slot, count);
                    }
                    transpose(&mut rows[..side]);
                    for (i, &row) in rows[..count].iter().enumerate() {
                        output.write(start + (slot + i) * width + lane, side, row);
                    }
                }
            }
        }
        output
    }
}

/// The most lanes moved at once: the bits of a word.
const SQUARE: usize = u64::BITS as usize;

/// Transpose a square matrix of bits with a row in the low bits of each
/// word: a power of two of rows, at most a word's bits. Swaps the
/// off-diagonal blocks of every square of twice the size, from the halves
/// of the matrix down to single bits.
fn transpose(rows: &mut [u64]) {
    let side = rows.len();
    debug_assert!(side.is_power_of_two() && side <= SQUARE);
    let mut half = side / 2;
    // The low `half` bits of every `2 * half`.
    let mut mask = u64::MAX >> (SQUARE - side) >> half;
    while half != 0 {
        for low in (0..side).filter(|row| row & half == 0) {
            let swap = (rows[low] >> half ^ rows[low + half]) & mask;
            rows[low + half] ^= swap;
            rows[low] ^= swap << half;
        }
        half /= 2;
        mask ^= mask << half;
    }
}

pub(in crate::circuit::binary_circuit::projection) struct Shared {
    #[cfg(test)]
    pub(super) storage: super::tests::StoragePaths,
    pub(super) templates: Templates,
    pub(super) updates: Vec<(usize, Vec<(usize, F)>)>,
}

impl Shared {
    /// Visit the extra slot contributions from other blocks.
    pub(in crate::circuit::binary_circuit::projection) fn for_each_update(
        &self,
        plan: &Plan,
        address: &impl Fn(usize) -> usize,
        mut visit: impl FnMut(usize, F),
    ) {
        let layout = plan.alignment.as_ref().unwrap();
        for (id, updates) in &self.updates {
            let first = address(plan.blocks[*id].slots.start);
            let stride = layout.positions[*id].width;
            for &(register, weight) in updates {
                visit(first + (register - 1) * stride, weight);
            }
        }
    }

    /// Prepare a column writer with the low row coordinates already folded
    /// into the shared lane scales.
    pub(in crate::circuit::binary_circuit::projection) fn with_column_writer<T>(
        &self,
        plan: &Plan,
        low: &[F],
        address: &impl Fn(usize) -> usize,
        use_writer: impl FnOnce(&(dyn Fn(usize, &mut [F]) + Sync)) -> T,
    ) -> T {
        match &self.templates {
            Templates::Ordinary(t) => Self::with_template_writer(t, plan, low, address, use_writer),
            Templates::Layered(t) => Self::with_template_writer(t, plan, low, address, use_writer),
        }
    }

    fn with_template_writer<const N: usize, T>(
        templates: &[Template<N>],
        plan: &Plan,
        low: &[F],
        address: &impl Fn(usize) -> usize,
        use_writer: impl FnOnce(&(dyn Fn(usize, &mut [F]) + Sync)) -> T,
    ) -> T {
        let layout = plan.alignment.as_ref().unwrap();
        let groups: Vec<_> = layout
            .groups
            .iter()
            .zip(templates)
            .map(|(&id, template)| {
                let slots = &plan.blocks[id].slots;
                let start = address(slots.start) / low.len();
                assert!(template.scales.len().is_multiple_of(low.len()));
                let scales: Vec<_> = template
                    .scales
                    .chunks_exact(low.len())
                    .map(|lanes| {
                        let mut sums: [ProductSum; N] =
                            std::array::from_fn(|_| ProductSum::default());
                        for (lane, &weight) in lanes.iter().zip(low) {
                            for (sum, &coordinate) in sums.iter_mut().zip(lane) {
                                sum.add(coordinate, weight);
                            }
                        }
                        sums.map(ProductSum::sum)
                    })
                    .collect();
                (start..start + slots.len() * scales.len(), template, scales)
            })
            .collect();
        use_writer(&|index, column| {
            let first = index * column.len();
            for (group, template, scales) in &groups {
                let start = group.start.max(first);
                let end = group.end.min(first + column.len());
                if start >= end {
                    continue;
                }
                let width = scales.len();
                let lanes = column[start - first..end - first].chunks_mut(width);
                let slot = 1 + (start - group.start) / width;
                for (lanes, terms) in lanes.zip(&template.components[slot..]) {
                    for (weight, scales) in lanes.iter_mut().zip(scales.iter()) {
                        *weight = terms.scaled(scales);
                    }
                }
            }
        })
    }

    /// Accumulate the shared slot components by witness-byte pattern before
    /// multiplying them by their lane scales.
    pub(in crate::circuit::binary_circuit::projection) fn byte_patterns(
        &self,
        plan: &Plan,
        address: &impl Fn(usize) -> usize,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Vec<[F; LANES_PER_BYTE]> {
        match &self.templates {
            Templates::Ordinary(t) => Self::template_patterns(t, plan, address, witness),
            Templates::Layered(t) => Self::template_patterns(t, plan, address, witness),
        }
    }

    fn template_patterns<const N: usize>(
        templates: &[Template<N>],
        plan: &Plan,
        address: &impl Fn(usize) -> usize,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Vec<[F; LANES_PER_BYTE]> {
        const SLOTS_PER_TASK: usize = 1 << 14;
        let layout = plan.alignment.as_ref().unwrap();
        let tasks: Vec<_> = layout
            .groups
            .iter()
            .zip(templates)
            .flat_map(|(&id, template)| {
                let slots = &plan.blocks[id].slots;
                let first = address(slots.start) / LANES_PER_BYTE;
                let bytes = template.scales.len() / LANES_PER_BYTE;
                template.components[1..1 + slots.len()]
                    .chunks(SLOTS_PER_TASK)
                    .enumerate()
                    .map(move |(task, components)| {
                        (
                            first + task * SLOTS_PER_TASK * bytes,
                            &template.scales,
                            components,
                        )
                    })
            })
            .collect();

        tasks
            .into_par_iter()
            .map(|(first, scales, components)| {
                let bytes = scales.len() / LANES_PER_BYTE;
                let mut buckets = vec![[Components([F::ZERO; N]); BYTE_PATTERNS]; bytes];
                for (slot, &component) in components.iter().enumerate() {
                    let start = first + slot * bytes;
                    for (i, bucket) in buckets.iter_mut().enumerate() {
                        bucket[usize::from(witness(start + i))] += component;
                    }
                }
                let mut patterns = vec![[F::ZERO; LANES_PER_BYTE]; BYTE_PATTERNS];
                for (bucket, lanes) in buckets
                    .into_iter()
                    .zip(scales.as_chunks::<LANES_PER_BYTE>().0)
                {
                    for (out, sum) in patterns.iter_mut().zip(bucket) {
                        if sum.0 != [F::ZERO; N] {
                            for (out, scale) in out.iter_mut().zip(lanes) {
                                *out += sum.scaled(scale);
                            }
                        }
                    }
                }
                patterns
            })
            .the_best_reduce(
                || vec![[F::ZERO; LANES_PER_BYTE]; BYTE_PATTERNS],
                |mut a, b| {
                    for (out, row) in a.iter_mut().zip(b) {
                        for (out, weight) in out.iter_mut().zip(row) {
                            *out += weight;
                        }
                    }
                    a
                },
            )
    }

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
            Templates::Ordinary(t) => self.evaluate_templates(t, plan, rows, columns, address),
            Templates::Layered(t) => self.evaluate_templates(t, plan, rows, columns, address),
        }
    }

    fn evaluate_templates<const N: usize>(
        &self,
        templates: &[Template<N>],
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
    ) -> F {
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
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deterministic stream of bits and small numbers.
    struct Stream(u64);

    impl Stream {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) as usize % below
        }
    }

    #[test]
    fn a_transposed_square_of_bits_swaps_rows_and_columns() {
        let mut stream = Stream(3);
        for side in [1, 2, 4, 8, 16, 32, 64] {
            let low = u64::MAX >> (64 - side);
            // A draw fits the word of a 32-bit target.
            let rows: Vec<u64> = (0..side)
                .map(|_| (0..4).fold(0, |row, _| row << 16 | stream.next(1 << 16) as u64) & low)
                .collect();
            let mut transposed = rows.clone();
            transpose(&mut transposed);
            for (row, bits) in rows.iter().enumerate() {
                for (column, turned) in transposed.iter().enumerate() {
                    assert_eq!(turned >> row & 1, bits >> column & 1);
                }
            }
        }
    }

    #[test]
    fn bits_are_reordered_as_slots_are() {
        let mut stream = Stream(11);
        // Groups of every width, with slot counts that fill no square, among
        // blocks that keep their order. The last group lacks a lane.
        let mut segments = Vec::new();
        let (mut source, mut first) = (0, 0);
        let mut plain = |segments: &mut Vec<Segment>, source: &mut usize, first: &mut usize| {
            let len = stream.next(200);
            segments.push(Segment {
                source: *source..*source + len,
                first: *first,
                stride: 1,
            });
            *source += len;
            *first += len;
        };
        let mut sizes = Stream(5);
        for (group, width) in [8, 16, 32, 64, 128, 256, 8].into_iter().enumerate() {
            plain(&mut segments, &mut source, &mut first);
            // A group starts at a multiple of its width.
            first = first.next_multiple_of(width);
            let slots = 1 + sizes.next(150);
            let lanes = if group == 6 { width - 1 } else { width };
            // The lanes of a group need not follow one another.
            let mut order: Vec<usize> = (0..lanes).collect();
            order.rotate_left(sizes.next(lanes));
            for lane in order {
                segments.push(Segment {
                    source: source..source + slots,
                    first: first + lane,
                    stride: width,
                });
                source += slots;
            }
            first += slots * width;
        }
        plain(&mut segments, &mut source, &mut first);
        let order = SlotOrder {
            segments,
            prefix: 0,
        };
        // The order maps the slots into a larger space only in this test:
        // give both sides room for the last address.
        let len = first;
        let mut values = vec![false; len];
        let mut bits = Bits::new(len);
        let mut fill = Stream(17);
        for (i, value) in values.iter_mut().enumerate().take(source) {
            *value = fill.next(2) == 1;
            bits.set(i, *value);
        }
        let expected = order.reorder(&values);
        assert_eq!(order.reorder_bits(&bits, len).unpack(len), expected);
    }
}
