//! Put the repeated, binary-only slots first. All remaining slots retain
//! their relative order, including every arithmetic word-addition interval.
use super::{F, Plan, ProductSum, Table, Template, Templates, Weights};
use crate::circuit::binary_circuit::NO_ALIGNED_GROUP;
use crate::multicore::prelude::*;
use std::ops::Range;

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

pub(in crate::circuit::binary_circuit::projection) struct Shared {
    #[cfg(test)]
    pub(super) storage: super::tests::StoragePaths,
    pub(super) templates: Templates,
    pub(super) updates: Vec<(usize, Vec<(usize, F)>)>,
}

impl Shared {
    /// Add the weights of the grouped slots to the packed `columns`, where
    /// `address` counts from the first of them.
    pub(in crate::circuit::binary_circuit::projection) fn write(
        &self,
        plan: &Plan,
        columns: &mut [Vec<F>],
        address: impl Fn(usize) -> usize,
    ) {
        match &self.templates {
            Templates::Ordinary(t) => Self::write_templates(t, plan, columns, &address),
            Templates::Layered(t) => Self::write_templates(t, plan, columns, &address),
        }
        let layout = plan.alignment.as_ref().unwrap();
        for (id, updates) in &self.updates {
            let first = address(plan.blocks[*id].slots.start);
            let stride = layout.positions[*id].width;
            for &(register, weight) in updates {
                let at = first + (register - 1) * stride;
                let rows = columns[0].len();
                columns[at / rows][at % rows] += weight;
            }
        }
    }

    /// Add the weights that all lanes of a group take from its template.
    /// Consecutive addresses are the lanes of one slot, and a column starts
    /// at a first lane, so each column fills its part of a group in order.
    fn write_templates<const N: usize>(
        templates: &[Template<N>],
        plan: &Plan,
        columns: &mut [Vec<F>],
        address: &impl Fn(usize) -> usize,
    ) {
        let layout = plan.alignment.as_ref().unwrap();
        let groups: Vec<_> = layout
            .groups
            .iter()
            .zip(templates)
            .map(|(&id, t)| {
                let slots = &plan.blocks[id].slots;
                let start = address(slots.start);
                (start..start + slots.len() * t.scales.len(), t)
            })
            .collect();
        let columns: Vec<_> = columns.iter_mut().enumerate().collect();
        columns.into_par_iter().for_each(|(i, column)| {
            let first = i * column.len();
            for (group, t) in &groups {
                let start = group.start.max(first);
                let end = group.end.min(first + column.len());
                if start >= end {
                    continue;
                }
                let width = t.scales.len();
                let lanes = column[start - first..end - first].chunks_mut(width);
                let slot = 1 + (start - group.start) / width;
                for (lanes, terms) in lanes.zip(&t.components[slot..]) {
                    for (weight, scales) in lanes.iter_mut().zip(&t.scales) {
                        *weight += terms.scaled(scales);
                    }
                }
            }
        });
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
