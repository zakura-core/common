//! Put the repeated, binary-only slots first. All remaining slots retain
//! their relative order, including every arithmetic word-addition interval.
use super::super::transpose;
use super::{Components, F, Plan, ProductSum, Table, Template, Templates, gf_simd};
use crate::circuit::binary_circuit::{Bits, NO_ALIGNED_GROUP};
use crate::multicore::{TheBestReduce, prelude::*};
use std::ops::Range;
use zakura_simd::{Operation, Simd};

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

/// The components of the shared slots, summed by the witness byte of their
/// block of eight rows before they are multiplied by their lane scales.
///
/// Blocks pair up, an even one with the odd one after it. A byte of a slot
/// has three sums for each value of a witness byte: the components of its
/// even blocks that have that byte, the same for its odd blocks, and the
/// components of all its blocks whose pair has that byte.
pub(crate) struct BytePatterns<'a>(Patterns<'a>);

enum Patterns<'a> {
    Ordinary(Vec<GroupPatterns<'a, 3>>),
    Layered(Vec<GroupPatterns<'a, 7>>),
}

struct GroupPatterns<'a, const N: usize> {
    // The scales of the lanes of each byte of a slot.
    lanes: &'a [[[F; N]; LANES_PER_BYTE]],
    // Whether each pair of blocks lies in one slot. Then a byte of a slot
    // has one table: its blocks are all even or all odd, and the components
    // they have by their own byte are those that the other byte of the pair
    // has by the byte of its pair. Otherwise there is a table of each of the
    // three sums for each byte.
    paired_in_slot: bool,
    buckets: Vec<[Components<N>; BYTE_PATTERNS]>,
}

impl BytePatterns<'_> {
    /// Add to `sums[bit][row]` the weights in each row of a block, over the
    /// blocks whose witness byte has the bit.
    pub(crate) fn add_bit_sums(&self, sums: &mut [[F; LANES_PER_BYTE]]) {
        match &self.0 {
            Patterns::Ordinary(groups) => groups.iter().for_each(|g| g.add_bit_sums(sums)),
            Patterns::Layered(groups) => groups.iter().for_each(|g| g.add_bit_sums(sums)),
        }
    }

    /// The three sums for each witness byte, with the rows of a block bound
    /// by `low`.
    pub(crate) fn bound(&self, low: &[F; LANES_PER_BYTE]) -> [Vec<F>; 3] {
        match &self.0 {
            Patterns::Ordinary(groups) => GroupPatterns::bound(groups, low),
            Patterns::Layered(groups) => GroupPatterns::bound(groups, low),
        }
    }
}

impl<const N: usize> GroupPatterns<'_, N> {
    fn add_bit_sums(&self, sums: &mut [[F; LANES_PER_BYTE]]) {
        let bytes = self.lanes.len();
        // The even and the odd blocks, and not the pairs.
        let own = if self.paired_in_slot {
            bytes
        } else {
            2 * bytes
        };
        for (i, bucket) in self.buckets.iter().take(own).enumerate() {
            let mut by_bit = [Components([F::ZERO; N]); LANES_PER_BYTE];
            for (byte, &component) in bucket.iter().enumerate() {
                if component.0 != [F::ZERO; N] {
                    for (bit, sum) in by_bit.iter_mut().enumerate() {
                        if byte >> bit & 1 != 0 {
                            *sum += component;
                        }
                    }
                }
            }
            for (sums, component) in sums.iter_mut().zip(by_bit) {
                for (sum, scale) in sums.iter_mut().zip(&self.lanes[i % bytes]) {
                    *sum += component.scaled(scale);
                }
            }
        }
    }

    fn bound(groups: &[Self], low: &[F; LANES_PER_BYTE]) -> [Vec<F>; 3] {
        let empty = || std::array::from_fn(|_| vec![F::ZERO; BYTE_PATTERNS]);
        groups
            .into_par_iter()
            .map(|group| {
                let mut sums = empty();
                group.add_bound(low, &mut sums);
                sums
            })
            .the_best_reduce(empty, |mut a, b| {
                for (a, b) in a.iter_mut().zip(b) {
                    for (a, b) in a.iter_mut().zip(b) {
                        *a += b;
                    }
                }
                a
            })
    }

    fn add_bound(&self, low: &[F; LANES_PER_BYTE], sums: &mut [Vec<F>; 3]) {
        let bytes = self.lanes.len();
        let scales: Vec<[F; N]> = (self.lanes.iter())
            .map(|lanes| {
                let mut sums: [ProductSum; N] = std::array::from_fn(|_| ProductSum::default());
                for (lane, &weight) in lanes.iter().zip(low) {
                    for (sum, &coordinate) in sums.iter_mut().zip(lane) {
                        sum.add(coordinate, weight);
                    }
                }
                sums.map(ProductSum::sum)
            })
            .collect();
        let mut add = |sum: usize, bucket: &[Components<N>; BYTE_PATTERNS], scale: &[F; N]| {
            for (sum, component) in sums[sum].iter_mut().zip(bucket) {
                if component.0 != [F::ZERO; N] {
                    *sum += component.scaled(scale);
                }
            }
        };
        for (i, bucket) in self.buckets.iter().enumerate() {
            if self.paired_in_slot {
                add(i % 2, bucket, &scales[i]);
                add(2, bucket, &scales[i ^ 1]);
            } else {
                add(i / bytes, bucket, &scales[i % bytes]);
            }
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
        // The lanes of a slot, folded by the low coordinates. A slot at least
        // as wide as the fold has a weight for each `low.len()` lanes. A
        // narrower one has a single weight, which depends on where in the
        // fold the slot lies, and shares its row with its neighbours.
        let fold = |lanes: &[[F; N]], low: &[F]| {
            let mut sums: [ProductSum; N] = std::array::from_fn(|_| ProductSum::default());
            for (lane, &weight) in lanes.iter().zip(low) {
                for (sum, &coordinate) in sums.iter_mut().zip(lane) {
                    sum.add(coordinate, weight);
                }
            }
            sums.map(ProductSum::sum)
        };
        let groups: Vec<_> = layout
            .groups
            .iter()
            .zip(templates)
            .map(|(&id, template)| {
                let slots = &plan.blocks[id].slots;
                let width = template.scales.len();
                let first = address(slots.start);
                let scales: Vec<_> = if width.is_multiple_of(low.len()) {
                    assert!(first.is_multiple_of(low.len()));
                    (template.scales.chunks_exact(low.len()))
                        .map(|lanes| fold(lanes, low))
                        .collect()
                } else {
                    assert!(low.len().is_multiple_of(width) && first.is_multiple_of(width));
                    (low.chunks_exact(width))
                        .map(|low| fold(&template.scales, low))
                        .collect()
                };
                (first, slots.len(), width, template, scales)
            })
            .collect();
        let fold = low.len();
        use_writer(&|index, column| {
            let rows = index * column.len()..(index + 1) * column.len();
            for (first, slots, width, template, scales) in &groups {
                if width.is_multiple_of(fold) {
                    let start = first / fold;
                    let group = start..start + slots * scales.len();
                    let start = group.start.max(rows.start);
                    let end = group.end.min(rows.end);
                    if start >= end {
                        continue;
                    }
                    let per_slot = scales.len();
                    let lanes = column[start - rows.start..end - rows.start].chunks_mut(per_slot);
                    let slot = 1 + (start - group.start) / per_slot;
                    for (lanes, terms) in lanes.zip(&template.components[slot..]) {
                        for (weight, scales) in lanes.iter_mut().zip(scales.iter()) {
                            *weight = terms.scaled(scales);
                        }
                    }
                } else {
                    // Slot `i` is in row `(first + i * width) / fold`.
                    let per_row = fold / width;
                    let place = first / width;
                    let from = (rows.start * per_row).max(place) - place;
                    let to = (rows.end * per_row).min(place + slots).max(place) - place;
                    for i in from..to {
                        let at = place + i;
                        column[at / per_row - rows.start] +=
                            template.components[1 + i].scaled(&scales[at % per_row]);
                    }
                }
            }
        })
    }

    /// Sum the components of the shared slots by the witness byte of their
    /// block of eight rows.
    pub(in crate::circuit::binary_circuit::projection) fn byte_patterns(
        &self,
        plan: &Plan,
        address: &impl Fn(usize) -> usize,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> BytePatterns<'_> {
        BytePatterns(match &self.templates {
            Templates::Ordinary(t) => {
                Patterns::Ordinary(Self::template_patterns(t, plan, address, witness))
            }
            Templates::Layered(t) => {
                Patterns::Layered(Self::template_patterns(t, plan, address, witness))
            }
        })
    }

    fn template_patterns<'a, const N: usize>(
        templates: &'a [Template<N>],
        plan: &Plan,
        address: &impl Fn(usize) -> usize,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Vec<GroupPatterns<'a, N>> {
        let layout = plan.alignment.as_ref().unwrap();
        // A group is a task: the groups differ less in their work than in
        // their slots, since the widest have the fewest.
        let tasks: Vec<_> = layout
            .groups
            .iter()
            .zip(templates)
            .map(|(&id, template)| {
                let slots = &plan.blocks[id].slots;
                let first = address(slots.start) / LANES_PER_BYTE;
                (first, template, &template.components[1..1 + slots.len()])
            })
            .collect();
        let zero = [Components([F::ZERO; N]); BYTE_PATTERNS];
        tasks
            .into_par_iter()
            .map(|(first, template, components)| {
                let (lanes, _) = template.scales.as_chunks();
                let bytes = lanes.len();
                let paired_in_slot = first.is_multiple_of(2) && bytes.is_multiple_of(2);
                let buckets = if paired_in_slot {
                    let mut buckets = vec![zero; bytes];
                    for (slot, &component) in components.iter().enumerate() {
                        let start = first + slot * bytes;
                        for (i, bucket) in buckets.iter_mut().enumerate() {
                            bucket[usize::from(witness(start + i))] += component;
                        }
                    }
                    buckets
                } else {
                    let mut buckets = vec![zero; 3 * bytes];
                    for (slot, &component) in components.iter().enumerate() {
                        let start = first + slot * bytes;
                        for i in 0..bytes {
                            let block = start + i;
                            buckets[(block % 2) * bytes + i][usize::from(witness(block))] +=
                                component;
                            buckets[2 * bytes + i][usize::from(witness(block ^ 1))] += component;
                        }
                    }
                    buckets
                };
                GroupPatterns {
                    lanes,
                    paired_in_slot,
                    buckets,
                }
            })
            .collect()
    }

    // Packed address = base + width * local_slot + lane. The low row
    // coordinates select the lane for every slot in this group. Contract
    // those coordinates with each lane scale just once.
    #[cfg(test)]
    pub(in crate::circuit::binary_circuit::projection) fn evaluate(
        &self,
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
    ) -> F {
        let mut sums = Vec::with_capacity(columns.len());
        sums.resize_with(columns.len(), ProductSum::default);
        let value = self.evaluate_into(plan, rows, columns, &mut sums, address);
        let mut total = ProductSum::default();
        for (sum, &column) in sums.into_iter().zip(columns) {
            total.add(sum.sum(), column);
        }
        value + total.sum()
    }

    pub(in crate::circuit::binary_circuit::projection) fn evaluate_into(
        &self,
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        sums: &mut [ProductSum],
        address: impl Fn(usize) -> usize,
    ) -> F {
        match &self.templates {
            Templates::Ordinary(t) => {
                self.evaluate_templates_into(t, plan, rows, columns, sums, address)
            }
            Templates::Layered(t) => {
                self.evaluate_templates_into(t, plan, rows, columns, sums, address)
            }
        }
    }

    fn evaluate_templates_into<const N: usize>(
        &self,
        templates: &[Template<N>],
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        sums: &mut [ProductSum],
        address: impl Fn(usize) -> usize,
    ) -> F {
        struct EvalOp<'a, const N: usize, A: Fn(usize) -> usize> {
            templates: &'a [Template<N>],
            plan: &'a Plan,
            rows: &'a [F],
            columns: &'a [F],
            address: A,
        }
        impl<const N: usize, A: Fn(usize) -> usize, S: Simd> Operation<S> for EvalOp<'_, N, A> {
            type Output = F;
            fn portable(self, s: S) -> F {
                let layout = self.plan.alignment.as_ref().unwrap();
                let poly = gf_simd::poly_vec(s);
                let l = S::U128_LANES;
                let mut result = ProductSum::default();
                let mut lanes = vec![];
                let mut high = vec![];
                for (&id, t) in layout.groups.iter().zip(self.templates) {
                    let slots = &self.plan.blocks[id].slots;
                    let width = t.scales.len();
                    if lanes.len() != width {
                        (lanes, high) = Table(self.rows, self.columns).split(width);
                    }
                    let base = (self.address)(slots.start);
                    // `Plan::slot_order` refuses any layout that breaks this.
                    assert_eq!(base % width, 0, "misaligned shared slot group");
                    let mut scales = [F::ZERO; N];
                    for (scale, &lane) in t.scales.iter().zip(&lanes) {
                        for (out, &x) in scales.iter_mut().zip(scale) {
                            *out += lane * x;
                        }
                    }
                    let packed_scales = gf_simd::PackedScales::pack(s, &scales, t.terms);
                    let mut pos = base / width;
                    let mut offset = 0;
                    while offset < slots.len() {
                        let row = pos % high.len();
                        let count = (slots.len() - offset).min(high.len() - row);
                        let coefficients = &t.components[1 + offset..1 + offset + count];
                        let weights = &high[row..row + count];
                        let part = if S::U128_LANES == 1 {
                            if t.terms == 3 {
                                let mut terms: [ProductSum; 3] = Default::default();
                                for (entry, &weight) in coefficients.iter().zip(weights) {
                                    terms[0].add(entry.0[0], weight);
                                    terms[1].add(entry.0[1], weight);
                                    terms[2].add(entry.0[2], weight);
                                }
                                let mut p = ProductSum::default();
                                for (term, &scale) in terms.into_iter().zip(&scales[..3]) {
                                    p.add(term.sum(), scale);
                                }
                                p.sum()
                            } else {
                                let mut terms: [ProductSum; 7] = Default::default();
                                for (entry, &weight) in coefficients.iter().zip(weights) {
                                    for (term, &x) in terms.iter_mut().zip(&entry.0[..7]) {
                                        term.add(x, weight);
                                    }
                                }
                                let mut p = ProductSum::default();
                                for (term, &scale) in terms.into_iter().zip(&scales[..7]) {
                                    p.add(term.sum(), scale);
                                }
                                p.sum()
                            }
                        } else if S::U128_LANES == 2 && t.terms == 7 {
                            let zero = s.u128_zero();
                            let (mut lo0, mut lo1, mut lo2, mut lo3) = (zero, zero, zero, zero);
                            let (mut m0, mut m1, mut m2, mut m3) = (zero, zero, zero, zero);
                            let (mut hi0, mut hi1, mut hi2, mut hi3) = (zero, zero, zero, zero);
                            for (entry, &weight) in coefficients.iter().zip(weights) {
                                let wv = s.u128_splat(weight.bits());
                                let wx = gf_simd::prep_kara(s, wv);
                                let raw = F::slice_as_u128(&entry.0[..7]);
                                let a0 = s.u128_load(&raw[0..2]);
                                let a1 = s.u128_load(&raw[2..4]);
                                let a2 = s.u128_load(&raw[4..6]);
                                let a3 = gf_simd::load_vec(s, &raw[6..7]);
                                gf_simd::acc_kara_pre(
                                    s,
                                    &mut lo0,
                                    &mut m0,
                                    &mut hi0,
                                    a0,
                                    gf_simd::prep_kara(s, a0),
                                    wv,
                                    wx,
                                );
                                gf_simd::acc_kara_pre(
                                    s,
                                    &mut lo1,
                                    &mut m1,
                                    &mut hi1,
                                    a1,
                                    gf_simd::prep_kara(s, a1),
                                    wv,
                                    wx,
                                );
                                gf_simd::acc_kara_pre(
                                    s,
                                    &mut lo2,
                                    &mut m2,
                                    &mut hi2,
                                    a2,
                                    gf_simd::prep_kara(s, a2),
                                    wv,
                                    wx,
                                );
                                gf_simd::acc_kara_pre(
                                    s,
                                    &mut lo3,
                                    &mut m3,
                                    &mut hi3,
                                    a3,
                                    gf_simd::prep_kara(s, a3),
                                    wv,
                                    wx,
                                );
                            }
                            let mut reduced = [0u128; 8];
                            s.u128_store(
                                gf_simd::reduce_kara(s, lo0, m0, hi0, poly),
                                &mut reduced[0..2],
                            );
                            s.u128_store(
                                gf_simd::reduce_kara(s, lo1, m1, hi1, poly),
                                &mut reduced[2..4],
                            );
                            s.u128_store(
                                gf_simd::reduce_kara(s, lo2, m2, hi2, poly),
                                &mut reduced[4..6],
                            );
                            s.u128_store(
                                gf_simd::reduce_kara(s, lo3, m3, hi3, poly),
                                &mut reduced[6..8],
                            );
                            let term_fields: [F; 7] =
                                std::array::from_fn(|i| F::from_bits(reduced[i]));
                            packed_scales.dot(s, &term_fields, &scales[..7], 7, poly)
                        } else {
                            let vecs = t.terms.div_ceil(l);
                            let zero = s.u128_zero();
                            let mut lo = [zero; 4];
                            let mut mid = [zero; 4];
                            let mut hi = [zero; 4];
                            for (entry, &weight) in coefficients.iter().zip(weights) {
                                let wv = s.u128_splat(weight.bits());
                                let wx = gf_simd::prep_kara(s, wv);
                                let raw = F::slice_as_u128(&entry.0[..t.terms]);
                                for v in 0..vecs {
                                    let a = gf_simd::load_vec(s, &raw[v * l..]);
                                    let ax = gf_simd::prep_kara(s, a);
                                    gf_simd::acc_kara_pre(
                                        s,
                                        &mut lo[v],
                                        &mut mid[v],
                                        &mut hi[v],
                                        a,
                                        ax,
                                        wv,
                                        wx,
                                    );
                                }
                            }
                            let mut reduced = [0u128; 8];
                            for v in 0..vecs {
                                let r = gf_simd::reduce_kara(s, lo[v], mid[v], hi[v], poly);
                                let start = v * l;
                                let take = (t.terms - start).min(l);
                                gf_simd::store_vec(s, r, &mut reduced[start..start + take]);
                            }
                            let term_fields: [F; 7] =
                                std::array::from_fn(|i| F::from_bits(reduced[i]));
                            packed_scales.dot(
                                s,
                                &term_fields[..t.terms],
                                &scales[..t.terms],
                                t.terms,
                                poly,
                            )
                        };
                        result.add(part, self.columns[pos / high.len()]);
                        offset += count;
                        pos += count;
                    }
                }
                result.sum()
            }
        }
        let shared = zakura_simd::dispatch(EvalOp {
            templates,
            plan,
            rows,
            columns,
            address: &address,
        });
        if !self.updates.is_empty() {
            // Batch gathers per block to overlap L2 loads of `rows` and feed
            // `ProductSum::add_pairs` when updates stay in one column.
            let layout = plan.alignment.as_ref().unwrap();
            let row_log = rows.len().ilog2();
            let row_mask = rows.len() - 1;
            const BATCH: usize = 16;
            let mut w_buf = [F::ZERO; BATCH];
            let mut r_buf = [F::ZERO; BATCH];
            let mut cols = [0usize; BATCH];
            for (id, updates) in &self.updates {
                let first = address(plan.blocks[*id].slots.start);
                let stride = layout.positions[*id].width;
                for chunk in updates.chunks(BATCH) {
                    let n = chunk.len();
                    for (k, &(register, weight)) in chunk.iter().enumerate() {
                        let bit = first + (register - 1) * stride;
                        cols[k] = bit >> row_log;
                        w_buf[k] = weight;
                        r_buf[k] = rows[bit & row_mask];
                    }
                    let col0 = cols[0];
                    if cols[..n].iter().all(|&c| c == col0) {
                        sums[col0].add_pairs(&w_buf[..n], &r_buf[..n]);
                    } else {
                        for k in 0..n {
                            sums[cols[k]].add(w_buf[k], r_buf[k]);
                        }
                    }
                }
            }
        }
        shared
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
