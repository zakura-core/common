//! Interleave repeated blocks over the low coordinates of both sumchecks.
//! Only the index assignments are part of the key. All weights are proof-local.

#[cfg(feature = "parallel-projection")]
pub(super) mod parallel;
pub(super) mod slots;
use super::{
    Plan, ProjectedSlots,
    execute::{Components, Weights},
};
use crate::{
    binary_field::{F128 as F, ProductSum},
    multicore::prelude::*,
    transcript::BufferedHasher,
};
use std::collections::HashMap;

/// Where a block's gates and products are in their sumchecks. Those of the
/// blocks of a group take turns, `width` apart from the `lane` of each.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Position {
    pub(super) gate: usize,
    pub(super) product: usize,
    pub(super) width: usize,
    pub(super) lane: usize,
    group: usize,
    pub(super) hidden: usize,
}

#[derive(Debug)]
pub(super) struct Layout {
    positions: Vec<Position>,
    groups: Vec<usize>,
    // A block can contribute to a temporary product of its own or through
    // an import of a derived register in an earlier block.
    temporary_dependencies: Vec<bool>,
    // Reverse-topological waves of ungrouped (`width == 1`) blocks induced by
    // derived-register imports. Blocks in wave 0 receive no derived
    // contributions and are sorted by descending `work_len` for LPT scheduling.
    #[cfg(feature = "multicore")]
    waves: Vec<Vec<usize>>,
    // Whether block `i` has any import targeting a derived register of an
    // earlier block with `temporary_dependencies[owner]`.
    has_derived_temp_imports: Vec<bool>,
    // Total ungrouped registers + grouped imports, used to decide when
    // multicore Phase 2 beats the low-memory serial in-place path.
    #[cfg(feature = "multicore")]
    phase2_work: usize,
    // Template group indices sorted by descending `work_len` for LPT scheduling.
    group_order: Vec<usize>,
    // Block IDs belonging to each group, in lane order `0..width`.
    #[cfg(feature = "multicore")]
    group_members: Vec<Vec<usize>>,
    // Starting offset of block `i`'s exports in a flat exports buffer, and total exports.
    #[cfg(feature = "multicore")]
    export_offsets: Vec<usize>,
    #[cfg(feature = "multicore")]
    total_exports: usize,
    // Precomputed incoming imports targeting block `owner`, as `(flat_export_idx, register)`.
    #[cfg(feature = "multicore")]
    incoming_slots: Vec<Vec<(u32, u32)>>,
    #[cfg(feature = "multicore")]
    incoming_derived: Vec<Vec<(u32, u32)>>,
    #[cfg(feature = "parallel-projection")]
    parallel: Option<parallel::Schedule>,
}

impl Plan {
    pub(super) fn grouped(&self, i: usize) -> bool {
        self.alignment
            .as_ref()
            .is_some_and(|a| a.positions[i].width > 1)
    }

    /// Where block `i` is in the sumchecks, with or without alignment.
    pub(super) fn position(&self, i: usize) -> Position {
        if let Some(layout) = &self.alignment {
            return layout.positions[i];
        }
        let block = &self.blocks[i];
        Position {
            gate: block.gate,
            product: block.product,
            width: 1,
            lane: 0,
            group: 0,
            hidden: block.hidden_start,
        }
    }

    pub(crate) fn is_aligned(&self) -> bool {
        self.alignment.is_some()
    }

    /// Groups formed, blocks in them, and the witness slots of those blocks.
    pub(in crate::circuit::binary_circuit) fn alignment_counts(&self) -> [usize; 3] {
        let Some(layout) = &self.alignment else {
            return [0; 3];
        };
        let (mut blocks, mut slots) = (0, 0);
        for (b, p) in self.blocks.iter().zip(&layout.positions) {
            if p.width > 1 {
                blocks += 1;
                slots += b.slots.len();
            }
        }
        [layout.groups.len(), blocks, slots]
    }

    pub(in crate::circuit::binary_circuit) fn align(&mut self) {
        let (gates, products, hidden_count) = (self.gates, self.products, self.temporaries);
        // A shared block must have no incoming derived contributions.
        // Writes to its final witness slots can still arrive independently.
        let mut candidates = HashMap::<_, Vec<usize>>::new();
        // Whether a block has one is all that is asked here, and a circuit
        // has an import for most of its gates. So this does not make the
        // list of what each block receives, which aligned execution has no
        // use for.
        let mut receives_derived = vec![false; self.blocks.len()];
        let mut temporary_dependencies = Vec::with_capacity(self.blocks.len());
        for block in &self.blocks {
            let mut needed = block.hidden_len != 0;
            for &(owner, register) in &block.imports {
                if !self.is_slot(owner, register) {
                    receives_derived[owner] = true;
                    needed |= temporary_dependencies[owner];
                }
            }
            temporary_dependencies.push(needed);
        }
        for (i, b) in self.blocks.iter().enumerate() {
            let end = self.blocks.get(i + 1);
            let ng = end.map_or(gates, |b| b.gate) - b.gate;
            let np = end.map_or(products, |b| b.product) - b.product;
            if ng < 64 || np < 64 || receives_derived[i] {
                continue;
            }
            // Program identity determines equality, never the order of blocks.
            let key = (
                ng,
                np,
                b.slots.len(),
                b.derived.len(),
                b.imports.len(),
                b.layered.as_ptr(),
                b.gates.as_ptr(),
                b.definitions.as_ptr(),
            );
            candidates.entry(key).or_default().push(i);
        }
        let mut runs = vec![];
        for members in candidates.values() {
            let mut rest = &members[..];
            // A lane must fit the low half of each factored equality table.
            // Keep the original layout for circuits without temporary products.
            let limit = if self.blocks[members[0]].hidden_len == 0 {
                64
            } else {
                let low = |n: usize| 1usize << n.next_power_of_two().ilog2().div_ceil(2);
                256.min(low(gates))
                    .min(low(products))
                    .min(low(hidden_count))
            };
            while rest.len() >= 8 && limit >= 8 {
                let width = 1 << rest.len().min(limit).ilog2();
                runs.push(&rest[..width]);
                rest = &rest[width..];
            }
        }
        if runs.is_empty() {
            return;
        }
        // Descending powers of two make every base a multiple of its width.
        runs.sort_unstable_by_key(|ids| (std::cmp::Reverse(ids.len()), ids[0]));
        let mut positions = vec![Position::default(); self.blocks.len()];
        let mut groups = vec![];
        let (mut gate, mut product) = (0, 0);
        let mut hidden = 0usize;
        let mut place = |ids: &[usize], group: usize, positions: &mut [Position]| {
            let first = ids[0];
            let b = &self.blocks[first];
            let end = self.blocks.get(first + 1);
            let width = ids.len();
            for (lane, &id) in ids.iter().enumerate() {
                positions[id] = Position {
                    gate,
                    product,
                    width,
                    lane,
                    group,
                    hidden,
                };
            }
            hidden += width * b.hidden_len;
            gate += width * (end.map_or(gates, |b| b.gate) - b.gate);
            product += width * (end.map_or(products, |b| b.product) - b.product);
        };
        for ids in runs {
            place(ids, groups.len(), &mut positions);
            groups.push(ids[0]);
        }
        for i in 0..positions.len() {
            if positions[i].width == 0 {
                place(&[i], 0, &mut positions)
            }
        }
        assert_eq!((gate, product, hidden), (gates, products, hidden_count));
        #[cfg(feature = "multicore")]
        let (
            waves,
            phase2_work,
            group_members,
            export_offsets,
            total_exports,
            incoming_slots,
            incoming_derived,
        ) = {
            let mut derived_level = vec![0usize; self.blocks.len()];
            for (source, b) in self.blocks.iter().enumerate().rev() {
                let next = derived_level[source] + 1;
                for &(owner, reg) in &b.imports {
                    if !self.is_slot(owner, reg) {
                        derived_level[owner] = derived_level[owner].max(next);
                    }
                }
            }
            let mut waves: Vec<Vec<usize>> = Vec::new();
            let mut phase2_work = 0usize;
            for (i, (b, p)) in self.blocks.iter().zip(&positions).enumerate() {
                if p.width == 1 {
                    phase2_work += b.work_len();
                    let level = derived_level[i];
                    if waves.len() <= level {
                        waves.resize_with(level + 1, Vec::new);
                    }
                    waves[level].push(i);
                } else {
                    debug_assert_eq!(derived_level[i], 0);
                    phase2_work += b.imports.len();
                }
            }
            for wave in &mut waves {
                wave.sort_unstable_by_key(|&i| std::cmp::Reverse(self.blocks[i].work_len()));
            }
            let mut group_members: Vec<Vec<usize>> = groups
                .iter()
                .map(|&id| vec![0; positions[id].width])
                .collect();
            let mut export_offsets = Vec::with_capacity(self.blocks.len());
            let mut total_exports = 0usize;
            for (i, (b, p)) in self.blocks.iter().zip(&positions).enumerate() {
                if p.width > 1 {
                    group_members[p.group][p.lane] = i;
                }
                export_offsets.push(total_exports);
                total_exports += b.imports.len();
            }
            assert!(total_exports <= u32::MAX as usize);
            let mut incoming_slots = vec![Vec::new(); self.blocks.len()];
            let mut incoming_derived = vec![Vec::new(); self.blocks.len()];
            for (source, b) in self.blocks.iter().enumerate().rev() {
                let base = export_offsets[source];
                for (j, &(owner, reg)) in b.imports.iter().enumerate() {
                    let entry = ((base + j) as u32, reg as u32);
                    if self.is_slot(owner, reg) {
                        incoming_slots[owner].push(entry);
                    } else {
                        incoming_derived[owner].push(entry);
                    }
                }
            }
            (
                waves,
                phase2_work,
                group_members,
                export_offsets,
                total_exports,
                incoming_slots,
                incoming_derived,
            )
        };
        let has_derived_temp_imports = self
            .blocks
            .iter()
            .map(|b| {
                b.imports
                    .iter()
                    .any(|&(owner, reg)| temporary_dependencies[owner] && !self.is_slot(owner, reg))
            })
            .collect();
        let mut group_order: Vec<usize> = (0..groups.len()).collect();
        group_order.sort_unstable_by_key(|&g| std::cmp::Reverse(self.blocks[groups[g]].work_len()));
        // The runs of products are those of the positions before this.
        self.product_runs = Default::default();
        self.alignment = Some(Layout {
            positions,
            groups,
            temporary_dependencies,
            #[cfg(feature = "multicore")]
            waves,
            has_derived_temp_imports,
            #[cfg(feature = "multicore")]
            phase2_work,
            group_order,
            #[cfg(feature = "multicore")]
            group_members,
            #[cfg(feature = "multicore")]
            export_offsets,
            #[cfg(feature = "multicore")]
            total_exports,
            #[cfg(feature = "multicore")]
            incoming_slots,
            #[cfg(feature = "multicore")]
            incoming_derived,
            #[cfg(feature = "parallel-projection")]
            parallel: None,
        });
    }

    pub(in crate::circuit::binary_circuit) fn absorb_alignment(
        &self,
        hash: &mut BufferedHasher<'_>,
    ) {
        if let Some(layout) = &self.alignment {
            hash.update(b"hinoki-interleaved-projections-v1");
            hash.update(&(self.blocks.len() as u64).to_le_bytes());
            for (b, p) in self.blocks.iter().zip(&layout.positions) {
                if b.hidden_len != 0 {
                    hash.update(b"hidden-order-v1");
                    for x in [p.hidden, b.hidden_start, b.hidden_len] {
                        hash.update(&(x as u64).to_le_bytes());
                    }
                }
                for value in [b.gate, b.product, p.gate, p.product, p.width, p.lane] {
                    hash.update(&(value as u64).to_le_bytes());
                }
            }
        }
    }
}

// Factored equality weights with an optional common scale on the high side.
#[derive(Clone, Copy)]
pub(super) struct Table<'a>(pub(super) &'a [F], pub(super) &'a [F]);
impl Weights for Table<'_> {
    #[inline]
    fn at(&self, i: usize) -> F {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        self.0[i & (width - 1)] * self.1[i >> width.trailing_zeros()]
    }
    // Four adjacent weights usually share the same high factor. A run
    // straddling a row boundary must use each index's own high factor.
    #[inline]
    fn four(&self, i: usize) -> [F; 4] {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        let start = i & (width - 1);
        if let Some(row) = self.0[start..].first_chunk::<4>() {
            let scale = self.1[i >> width.trailing_zeros()];
            crate::binary_field::independent_products(*row, [scale; 4])
        } else {
            std::array::from_fn(|k| self.at(i + k))
        }
    }

    #[inline]
    fn four_factored(&self, i: usize) -> Option<([F; 4], F)> {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        let start = i & (width - 1);
        self.0[start..]
            .first_chunk::<4>()
            .map(|&row| (row, self.1[i >> width.trailing_zeros()]))
    }
}

impl Table<'_> {
    // Summing equality weights over a coordinate eliminates that coordinate.
    // This also works at Boolean challenges, with no divisions.
    fn split(self, width: usize) -> (Vec<F>, Vec<F>) {
        assert!(width <= self.0.len());
        let mut lanes = vec![F::ZERO; width];
        let mut low = Vec::new();
        for chunk in self.0.chunks_exact(width) {
            let mut sum = F::ZERO;
            for (lane, &x) in lanes.iter_mut().zip(chunk) {
                *lane += x;
                sum += x
            }
            low.push(sum);
        }
        (lanes, low)
    }
}

struct Template<const N: usize> {
    components: Vec<Components<N>>,
    scales: Vec<[F; N]>,
    active: usize,
}

impl<const N: usize> Components<N> {
    /// The weight in the lane that has these `scales`.
    #[inline]
    fn scaled(&self, scales: &[F; N]) -> F {
        self.scaled_prefix(scales, N)
    }

    /// The weight in the lane that has these `scales`, summing only the first
    /// `active` components (components `active..N` must be zero).
    #[inline(always)]
    pub(super) fn scaled_prefix(&self, scales: &[F; N], active: usize) -> F {
        debug_assert!(self.0[active..].iter().all(|&x| x == F::ZERO));
        if active == 3 {
            self.scaled3(scales)
        } else {
            self.scaled_all(scales)
        }
    }

    #[inline(always)]
    pub(super) fn scaled3(&self, scales: &[F; N]) -> F {
        debug_assert!(self.0[3..].iter().all(|&x| x == F::ZERO));
        let mut sum = ProductSum::default();
        sum.add(self.0[0], scales[0]);
        sum.add(self.0[1], scales[1]);
        sum.add(self.0[2], scales[2]);
        sum.sum()
    }

    #[inline(always)]
    pub(super) fn scaled_all(&self, scales: &[F; N]) -> F {
        let mut sum = ProductSum::default();
        for (&term, &scale) in self.0.iter().zip(scales) {
            sum.add(term, scale);
        }
        sum.sum()
    }

    /// Evaluate 4 components against the same lane `scales` with 4-way
    /// interleaved `ProductSum`s to saturate NEON/PMULL pipelines and hoist
    /// `swap64(scales[k])` across all 4 outputs.
    #[inline(always)]
    fn scaled3_quad(cs: &[Self; 4], scales: &[F; N]) -> [F; 4] {
        let mut s0 = ProductSum::default();
        let mut s1 = ProductSum::default();
        let mut s2 = ProductSum::default();
        let mut s3 = ProductSum::default();
        for (k, &sc) in scales.iter().enumerate().take(3) {
            s0.add(cs[0].0[k], sc);
            s1.add(cs[1].0[k], sc);
            s2.add(cs[2].0[k], sc);
            s3.add(cs[3].0[k], sc);
        }
        [s0.sum(), s1.sum(), s2.sum(), s3.sum()]
    }

    #[inline(always)]
    fn scaled_all_quad(cs: &[Self; 4], scales: &[F; N]) -> [F; 4] {
        let mut s0 = ProductSum::default();
        let mut s1 = ProductSum::default();
        let mut s2 = ProductSum::default();
        let mut s3 = ProductSum::default();
        for (k, &sc) in scales.iter().enumerate() {
            s0.add(cs[0].0[k], sc);
            s1.add(cs[1].0[k], sc);
            s2.add(cs[2].0[k], sc);
            s3.add(cs[3].0[k], sc);
        }
        [s0.sum(), s1.sum(), s2.sum(), s3.sum()]
    }

    #[inline]
    fn scale_slice_into(src: &[Self], dst: &mut [F], scales: &[F; N], use3: bool) {
        debug_assert_eq!(src.len(), dst.len());
        if use3 {
            let (src_q, src_rem) = src.as_chunks::<4>();
            let (dst_q, dst_rem) = dst.as_chunks_mut::<4>();
            for (s, d) in src_q.iter().zip(dst_q) {
                *d = Self::scaled3_quad(s, scales);
            }
            for (s, d) in src_rem.iter().zip(dst_rem) {
                *d = s.scaled3(scales);
            }
        } else {
            let (src_q, src_rem) = src.as_chunks::<4>();
            let (dst_q, dst_rem) = dst.as_chunks_mut::<4>();
            for (s, d) in src_q.iter().zip(dst_q) {
                *d = Self::scaled_all_quad(s, scales);
            }
            for (s, d) in src_rem.iter().zip(dst_rem) {
                *d = s.scaled_all(scales);
            }
        }
    }
}

enum Templates {
    Ordinary(Vec<Template<3>>),
    Layered(Vec<Template<7>>),
}

impl Plan {
    pub(crate) fn aligned_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        self.layer_project(g, l, order, None)
    }

    pub(crate) fn layer_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
        hidden: Option<(&[F], &[F], F, F)>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        // Choose the width once per proof. Ordinary circuits never allocate
        // or evaluate the four additional terms for temporary products.
        match hidden {
            None => self.project_with(g, l, order.is_some(), None, Templates::Ordinary),
            Some(hidden) => {
                self.project_with(g, l, order.is_some(), Some(hidden), Templates::Layered)
            }
        }
    }

    /// The weight that the gates give each temporary product, in the order of
    /// their sumcheck. They are written to `spare`, a finished table whose
    /// allocation is used again if it holds them.
    pub(crate) fn temporary_weights(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        spare: Vec<F>,
    ) -> Option<Vec<F>> {
        let layout = self.alignment.as_ref()?;
        if self.temporaries == 0 {
            return Some(Vec::new());
        }
        let mut weights = spare;
        // Write every slot into `spare_capacity_mut()` without an extra 55+ MiB
        // zero-fill pass, asserting full initialization before `set_len`.
        weights.clear();
        weights.reserve_exact(self.temporaries);
        assert!(weights.capacity() >= self.temporaries);
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);

        // Aligned groups receive no contributions to derived registers.
        // Evaluate their templates once and give each group its own weights.
        let mut needed_groups = vec![false; layout.groups.len()];
        let mut group_needs_imports = vec![false; layout.groups.len()];
        for (i, (&needed, p)) in layout
            .temporary_dependencies
            .iter()
            .zip(&layout.positions)
            .enumerate()
        {
            if needed && p.width > 1 {
                needed_groups[p.group] = true;
                if layout.has_derived_temp_imports[i] {
                    group_needs_imports[p.group] = true;
                }
            }
        }

        let mut remaining = &mut weights.spare_capacity_mut()[..self.temporaries];
        let mut group_jobs: Vec<_> = layout
            .groups
            .iter()
            .enumerate()
            .map(|(g_idx, &i)| {
                let b = &self.blocks[i];
                let p = layout.positions[i];
                if b.hidden_len > 0 {
                    assert!(needed_groups[g_idx], "hidden group must be marked needed");
                }
                let (out, rest) =
                    std::mem::take(&mut remaining).split_at_mut(b.hidden_len * p.width);
                remaining = rest;
                (
                    g_idx,
                    b,
                    p,
                    out,
                    needed_groups[g_idx],
                    group_needs_imports[g_idx],
                )
            })
            .collect();
        let mut ungrp_slices: Vec<Option<&mut [std::mem::MaybeUninit<F>]>> =
            (0..self.blocks.len()).map(|_| None).collect();
        for (i, (b, p)) in self.blocks.iter().zip(&layout.positions).enumerate() {
            if p.width == 1 {
                if b.hidden_len > 0 {
                    assert!(
                        layout.temporary_dependencies[i],
                        "hidden ungrouped block must be marked needed"
                    );
                }
                let (out, rest) = std::mem::take(&mut remaining).split_at_mut(b.hidden_len);
                remaining = rest;
                ungrp_slices[i] = Some(out);
            }
        }
        assert!(remaining.is_empty(), "temporary_weights partition mismatch");

        // Sort group jobs by descending `work_len` so the heaviest template
        // starts first on Rayon workers.
        group_jobs.sort_unstable_by_key(|&(_, b, _, _, _, _)| std::cmp::Reverse(b.work_len()));

        #[cfg(feature = "multicore")]
        let parallel = crate::multicore::current_num_threads() > 1;

        let eval_group = |(g_idx, b, p, out, needed, keep_imports): (
            usize,
            &super::Block,
            Position,
            &mut [std::mem::MaybeUninit<F>],
            bool,
            bool,
        )| {
            if !needed {
                assert!(out.is_empty());
                return (g_idx, None);
            }
            let mut template = b.evaluate_template_base(p, gates, products);
            if b.hidden_len == 0 {
                assert!(out.is_empty());
                b.propagate(&mut template.components);
            } else {
                b.write_temporary_weights_uninit(&mut template, out);
            }
            let saved = keep_imports.then(|| {
                (
                    template.components[b.imports_start()..].to_vec(),
                    template.scales,
                )
            });
            (g_idx, saved)
        };

        let mut pending = vec![Vec::new(); self.blocks.len()];
        #[cfg(feature = "multicore")]
        if parallel {
            let wave0 = layout.waves.first().map_or(&[][..], Vec::as_slice);
            let wave0_jobs: Vec<_> = wave0
                .iter()
                .filter(|&&i| layout.temporary_dependencies[i])
                .map(|&i| (i, ungrp_slices[i].take().unwrap()))
                .collect();
            let (group_results, wave0_imports) = crate::multicore::join(
                || {
                    group_jobs
                        .into_par_iter()
                        .map(eval_group)
                        .collect::<Vec<_>>()
                },
                || {
                    wave0_jobs
                        .into_par_iter()
                        .map_init(Vec::new, |work, (i, out)| {
                            let b = &self.blocks[i];
                            let p = layout.positions[i];
                            work.clear();
                            work.resize(b.work_len(), F::ZERO);
                            b.evaluate_at(work, &gates, &products, p.gate, p.product);
                            if b.hidden_len == 0 {
                                assert!(out.is_empty());
                                b.propagate(work);
                            } else {
                                assert_eq!(out.len(), b.hidden_len);
                                b.layer_propagate_collect(work, |k, w| {
                                    out[k].write(w);
                                });
                            }
                            if layout.has_derived_temp_imports[i] {
                                Some((i, work[b.imports_start()..].to_vec()))
                            } else {
                                None
                            }
                        })
                        .collect::<Vec<_>>()
                },
            );
            let mut groups = vec![None; layout.groups.len()];
            for (g_idx, saved) in group_results {
                groups[g_idx] = saved;
            }
            for item in wave0_imports.into_iter().flatten() {
                let (i, imports) = item;
                self.route_temporary_imports(layout, &self.blocks[i], &mut pending, |j| imports[j]);
            }
            for (i, b) in self.blocks.iter().enumerate().rev() {
                let p = layout.positions[i];
                if p.width > 1
                    && layout.has_derived_temp_imports[i]
                    && layout.temporary_dependencies[i]
                {
                    let (imports, scales) = groups[p.group].as_ref().expect("needed group");
                    self.route_temporary_imports(layout, b, &mut pending, |j| {
                        imports[j].scaled(&scales[p.lane])
                    });
                }
            }
            let mut work = Vec::new();
            for wave in layout.waves.get(1..).unwrap_or(&[]) {
                for &i in wave {
                    if !layout.temporary_dependencies[i] {
                        continue;
                    }
                    let b = &self.blocks[i];
                    let p = layout.positions[i];
                    work.clear();
                    work.resize(b.work_len(), F::ZERO);
                    b.evaluate_at(&mut work, &gates, &products, p.gate, p.product);
                    for (register, weight) in std::mem::take(&mut pending[i]) {
                        work[register] += weight;
                    }
                    if b.hidden_len == 0 {
                        b.propagate(&mut work);
                    } else {
                        let out = ungrp_slices[i].take().unwrap();
                        assert_eq!(out.len(), b.hidden_len);
                        b.layer_propagate_collect(&mut work, |k, w| {
                            out[k].write(w);
                        });
                    }
                    if layout.has_derived_temp_imports[i] {
                        self.route_temporary_imports(layout, b, &mut pending, |j| {
                            work[b.imports_start() + j]
                        });
                    }
                }
            }
            assert!(
                ungrp_slices
                    .iter()
                    .all(|s| s.as_ref().is_none_or(|sl| sl.is_empty())),
                "uninitialized temporary weight slice"
            );
            // SAFETY: Every slice of `weights.spare_capacity_mut()[..self.temporaries]`
            // was partitioned without gaps and every element was written above.
            #[allow(unsafe_code)]
            unsafe {
                weights.set_len(self.temporaries);
            }
            return Some(weights);
        }

        let group_results: Vec<_> = group_jobs.into_iter().map(eval_group).collect();
        let mut groups = vec![None; layout.groups.len()];
        for (g_idx, saved) in group_results {
            groups[g_idx] = saved;
        }
        let mut work = Vec::new();
        for (i, b) in self.blocks.iter().enumerate().rev() {
            if !layout.temporary_dependencies[i] {
                continue;
            }
            let p = layout.positions[i];
            if p.width > 1 {
                if layout.has_derived_temp_imports[i] {
                    let (imports, scales) = groups[p.group].as_ref().expect("needed group");
                    self.route_temporary_imports(layout, b, &mut pending, |j| {
                        imports[j].scaled(&scales[p.lane])
                    });
                }
                continue;
            }

            work.clear();
            work.resize(b.work_len(), F::ZERO);
            b.evaluate_at(&mut work, &gates, &products, p.gate, p.product);
            for (register, weight) in std::mem::take(&mut pending[i]) {
                work[register] += weight;
            }
            if b.hidden_len == 0 {
                b.propagate(&mut work);
            } else {
                let out = ungrp_slices[i].take().unwrap();
                assert_eq!(out.len(), b.hidden_len);
                b.layer_propagate_collect(&mut work, |k, w| {
                    out[k].write(w);
                });
            }
            if layout.has_derived_temp_imports[i] {
                self.route_temporary_imports(layout, b, &mut pending, |j| {
                    work[b.imports_start() + j]
                });
            }
        }
        assert!(
            ungrp_slices
                .iter()
                .all(|s| s.as_ref().is_none_or(|sl| sl.is_empty())),
            "uninitialized temporary weight slice"
        );
        // SAFETY: Every slice of `weights.spare_capacity_mut()[..self.temporaries]`
        // was partitioned without gaps and every element was written above.
        #[allow(unsafe_code)]
        unsafe {
            weights.set_len(self.temporaries);
        }
        Some(weights)
    }

    fn route_temporary_imports(
        &self,
        layout: &Layout,
        block: &super::Block,
        pending: &mut [Vec<(usize, F)>],
        weight: impl Fn(usize) -> F,
    ) {
        for (i, &(owner, register)) in block.imports.iter().enumerate() {
            if layout.temporary_dependencies[owner] && !self.is_slot(owner, register) {
                pending[owner].push((register, weight(i)));
            }
        }
    }

    fn project_with<const N: usize>(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        shared: bool,
        hidden: Option<(&[F], &[F], F, F)>,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);

        // Precompute `hi[r] * left` and `hi[r] * right` once per projection so
        // every temporary product computes `q * left` and `q * right` in
        // parallel with one fewer dependent GF(2^128) multiply.
        let hidden_scaled = hidden.map(|(lo, hi, left, right)| {
            let mut hi_left = vec![F::ZERO; hi.len()];
            let mut hi_right = vec![F::ZERO; hi.len()];
            crate::binary_field::mul_scalar_into(hi, &mut hi_left, left);
            crate::binary_field::mul_scalar_into(hi, &mut hi_right, right);
            (lo, hi_left, hi_right)
        });
        let hidden_ref = hidden_scaled
            .as_ref()
            .map(|(lo, hl, hr)| (*lo, hl.as_slice(), hr.as_slice()));

        let eval_template = |g_idx: usize| -> Option<(usize, Template<N>)> {
            let i = layout.groups[g_idx];
            let b = &self.blocks[i];
            let p = layout.positions[i];
            let template = b.evaluate_template_full::<N>(p, gates, products, hidden_ref)?;
            Some((g_idx, template))
        };

        // The schedule covers circuits without temporary products only.
        #[cfg(feature = "parallel-projection")]
        let use_parallel_tail = layout.parallel.is_some()
            && hidden.is_none()
            && crate::multicore::current_num_threads() > 1;
        #[cfg(all(feature = "multicore", not(feature = "parallel-projection")))]
        let use_parallel_tail = false;

        // Multicore fused Phase 1 + Phase 2 for large circuits (overlaps
        // template evaluation with wave-0 ungrouped blocks, then parallelizes
        // grouped block import expansion across all workers).
        #[cfg(feature = "multicore")]
        if !use_parallel_tail
            && crate::multicore::current_num_threads() > 1
            && layout.phase2_work >= 32_768
        {
            return self.project_with_parallel(
                layout,
                gates,
                products,
                shared,
                hidden_ref,
                eval_template,
                store,
            );
        }

        let mut templates_opt: Vec<Option<Template<N>>> =
            (0..layout.groups.len()).map(|_| None).collect();
        let built: Vec<_> = layout
            .group_order
            .clone()
            .into_par_iter()
            .map(eval_template)
            .collect::<Option<_>>()?;
        for (g_idx, t) in built {
            templates_opt[g_idx] = Some(t);
        }
        let templates: Vec<Template<N>> = templates_opt.into_iter().map(Option::unwrap).collect();

        #[cfg(feature = "parallel-projection")]
        if use_parallel_tail && let Some(schedule) = &layout.parallel {
            let tables = [gates, products];
            return Some(schedule.evaluate(self, layout, tables, shared, templates, store));
        }

        let bits = self
            .blocks
            .iter()
            .zip(&layout.positions)
            .filter(|(_, p)| p.width == 1 || !shared)
            .map(|(b, _)| b.slots.len())
            .sum();
        let mut buffer = Vec::with_capacity(bits);
        let mut scratch = Vec::new();
        #[cfg(test)]
        let mut storage = tests::StoragePaths::default();
        let mut offsets = vec![0; self.blocks.len()];
        let mut updates = Vec::new();
        let mut pending = vec![vec![]; self.blocks.len()];
        let mut constant = F::ZERO;
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let p = layout.positions[i];
            let n = b.slots.len();
            let start = buffer.len();
            offsets[i] = start;
            if p.width == 1 {
                let mut evaluate = |work: &mut [F]| {
                    b.evaluate_at(work, &gates, &products, p.gate, p.product);
                    if b.hidden_len == 0 {
                        constant += b.finish(i, work, &mut pending);
                    } else {
                        for (reg, w) in std::mem::take(&mut pending[i]) {
                            work[reg] += w;
                        }
                        let (lo, hi_left, hi_right) = hidden_ref?;
                        b.layer_propagate_scalar(work, lo, hi_left, hi_right, p.hidden);
                        for (&(owner, r), &w) in b.imports.iter().zip(&work[b.imports_start()..]) {
                            pending[owner].push((r, w));
                        }
                        constant += work[0];
                    }
                    Some(())
                };
                // Keep the returned buffer sized for outputs. Only blocks that
                // outgrow its unfinished tail need separate temporary storage.
                let base = start.saturating_sub(1);
                if b.work_len() > bits - base {
                    scratch.clear();
                    scratch.resize(b.work_len(), F::ZERO);
                    #[cfg(test)]
                    {
                        storage.scratch = true;
                    }
                    evaluate(&mut scratch)?;
                    buffer.extend_from_slice(&scratch[1..1 + n]);
                    continue;
                }

                // Register zero holds the constant. Borrow the last finished
                // slot for it, or shift just the initial block into place.
                buffer.resize(base + b.work_len(), F::ZERO);
                let work = &mut buffer[base..];
                let saved = std::mem::replace(&mut work[0], F::ZERO);
                #[cfg(test)]
                {
                    storage.in_place = true;
                }
                evaluate(work)?;
                if start == 0 {
                    work.copy_within(1..1 + n, 0);
                } else {
                    work[0] = saved;
                }
                buffer.truncate(start + n);
                continue;
            }
            let t = &templates[p.group];
            let scales = &t.scales[p.lane];
            let use3 = t.active == 3;
            let combine = |j: usize| {
                if use3 {
                    t.components[j].scaled3(scales)
                } else {
                    t.components[j].scaled_all(scales)
                }
            };
            constant += combine(0);
            if shared {
                if !pending[i].is_empty() {
                    updates.push((i, std::mem::take(&mut pending[i])));
                }
            } else {
                buffer.resize(start + n, F::ZERO);
                let output = &mut buffer[start..];
                Components::scale_slice_into(&t.components[1..1 + n], output, scales, use3);
                for (register, weight) in std::mem::take(&mut pending[i]) {
                    output[register - 1] += weight;
                }
            }
            // Consecutive imports often all come from the preceding block.
            // Extend by the whole run so its buffer can grow in one allocation.
            let mut first = 1 + n;
            for run in b.imports.chunk_by(|a, b| a.0 == b.0) {
                let dst = &mut pending[run[0].0];
                dst.reserve(run.len());
                let comps = &t.components[first..first + run.len()];
                if use3 {
                    let (c_quads, c_rem) = comps.as_chunks::<4>();
                    let (r_quads, r_rem) = run.as_chunks::<4>();
                    for (cq, rq) in c_quads.iter().zip(r_quads) {
                        let vals = Components::scaled3_quad(cq, scales);
                        for k in 0..4 {
                            dst.push((rq[k].1, vals[k]));
                        }
                    }
                    for (c, &(_, r)) in c_rem.iter().zip(r_rem) {
                        dst.push((r, c.scaled3(scales)));
                    }
                } else {
                    let (c_quads, c_rem) = comps.as_chunks::<4>();
                    let (r_quads, r_rem) = run.as_chunks::<4>();
                    for (cq, rq) in c_quads.iter().zip(r_quads) {
                        let vals = Components::scaled_all_quad(cq, scales);
                        for k in 0..4 {
                            dst.push((rq[k].1, vals[k]));
                        }
                    }
                    for (c, &(_, r)) in c_rem.iter().zip(r_rem) {
                        dst.push((r, c.scaled_all(scales)));
                    }
                }
                first += run.len();
            }
        }
        assert_eq!(buffer.len(), bits);
        Some((
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared: shared.then_some(slots::Shared {
                    templates: store(templates),
                    updates,
                    #[cfg(test)]
                    storage,
                }),
            },
            constant,
        ))
    }

    #[cfg(feature = "multicore")]
    #[allow(clippy::too_many_arguments)]
    fn project_with_parallel<const N: usize>(
        &self,
        layout: &Layout,
        gates: Table<'_>,
        products: Table<'_>,
        shared: bool,
        hidden_ref: Option<(&[F], &[F], &[F])>,
        eval_template: impl Fn(usize) -> Option<(usize, Template<N>)> + Sync,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let mut offsets = vec![0; self.blocks.len()];
        let mut bits = 0usize;
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let p = layout.positions[i];
            offsets[i] = bits;
            if p.width == 1 || !shared {
                bits += b.slots.len();
            }
        }
        let mut buffer = vec![F::ZERO; bits];
        let mut exports = vec![F::ZERO; layout.total_exports];

        let mut constant = F::ZERO;
        let (templates, later_works_vec) = {
            let mut remaining_buf = buffer.as_mut_slice();
            let mut block_outs: Vec<Option<&mut [F]>> =
                (0..self.blocks.len()).map(|_| None).collect();
            for (i, b) in self.blocks.iter().enumerate().rev() {
                let p = layout.positions[i];
                if p.width == 1 || !shared {
                    let (out, rest) =
                        std::mem::take(&mut remaining_buf).split_at_mut(b.slots.len());
                    remaining_buf = rest;
                    block_outs[i] = Some(out);
                }
            }
            debug_assert!(remaining_buf.is_empty());

            let mut remaining_exp = exports.as_mut_slice();
            let mut export_outs: Vec<Option<&mut [F]>> =
                (0..self.blocks.len()).map(|_| None).collect();
            for (i, b) in self.blocks.iter().enumerate() {
                let (out, rest) = std::mem::take(&mut remaining_exp).split_at_mut(b.imports.len());
                remaining_exp = rest;
                export_outs[i] = Some(out);
            }
            debug_assert!(remaining_exp.is_empty());

            let wave0 = layout.waves.first().map_or(&[][..], Vec::as_slice);
            let wave0_jobs: Vec<_> = wave0
                .iter()
                .map(|&i| {
                    (
                        i,
                        block_outs[i].take().unwrap(),
                        export_outs[i].take().unwrap(),
                    )
                })
                .collect();
            let mut later_blocks: Vec<usize> = layout
                .waves
                .get(1..)
                .unwrap_or(&[])
                .iter()
                .flatten()
                .copied()
                .collect();
            later_blocks.sort_unstable_by_key(|&i| std::cmp::Reverse(self.blocks[i].work_len()));
            let group_jobs: Vec<_> = layout
                .group_order
                .iter()
                .map(|&g_idx| {
                    let lanes: Vec<_> = layout.group_members[g_idx]
                        .iter()
                        .map(|&i| (i, block_outs[i].take(), export_outs[i].take().unwrap()))
                        .collect();
                    (g_idx, lanes)
                })
                .collect();
            drop(block_outs);
            drop(export_outs);

            // Overlap:
            // - Branch 1: build each template and immediately expand its lanes in parallel.
            // - Branch 2: evaluate & propagate all wave-0 ungrouped blocks + pre-evaluate later waves.
            let (branch1, branch2) = crate::multicore::join(
                || {
                    group_jobs
                        .into_par_iter()
                        .map(|(g_idx, lanes)| {
                            let (_, t) = eval_template(g_idx)?;
                            let use3 = t.active == 3;
                            let group_const = lanes
                                .into_par_iter()
                                .map(|(i, out, exp_out)| {
                                    let b = &self.blocks[i];
                                    let p = layout.positions[i];
                                    let scales = &t.scales[p.lane];
                                    let n = b.slots.len();
                                    let first = 1 + n;
                                    if let Some(output) = out {
                                        Components::scale_slice_into(
                                            &t.components[1..first],
                                            output,
                                            scales,
                                            use3,
                                        );
                                    }
                                    Components::scale_slice_into(
                                        &t.components[first..first + b.imports.len()],
                                        exp_out,
                                        scales,
                                        use3,
                                    );
                                    if use3 {
                                        t.components[0].scaled3(scales)
                                    } else {
                                        t.components[0].scaled_all(scales)
                                    }
                                })
                                .reduce(|| F::ZERO, |a, b| a + b);
                            Some((g_idx, t, group_const))
                        })
                        .collect::<Option<Vec<_>>>()
                },
                || {
                    let (wave0_const, later_works) = crate::multicore::join(
                        || {
                            wave0_jobs
                                .into_par_iter()
                                .map_init(Vec::new, |work, (i, out, exp_out)| {
                                    let b = &self.blocks[i];
                                    let p = layout.positions[i];
                                    work.clear();
                                    work.resize(b.work_len(), F::ZERO);
                                    b.evaluate_at(work, &gates, &products, p.gate, p.product);
                                    if b.hidden_len == 0 {
                                        b.propagate(work);
                                    } else {
                                        let (lo, hi_left, hi_right) = hidden_ref?;
                                        b.layer_propagate_scalar(
                                            work, lo, hi_left, hi_right, p.hidden,
                                        );
                                    }
                                    out.copy_from_slice(&work[1..1 + b.slots.len()]);
                                    exp_out.copy_from_slice(&work[b.imports_start()..]);
                                    Some(work[0])
                                })
                                .try_reduce(|| F::ZERO, |a, b| Some(a + b))
                        },
                        || {
                            later_blocks
                                .par_iter()
                                .map(|&i| {
                                    let b = &self.blocks[i];
                                    let p = layout.positions[i];
                                    let mut work = vec![F::ZERO; b.work_len()];
                                    b.evaluate_at(&mut work, &gates, &products, p.gate, p.product);
                                    (i, work)
                                })
                                .collect::<Vec<_>>()
                        },
                    );
                    Some((wave0_const?, later_works))
                },
            );
            let built = branch1?;
            let (wave0_const, later_works) = branch2?;
            constant += wave0_const;
            let mut templates_opt: Vec<Option<Template<N>>> =
                (0..layout.groups.len()).map(|_| None).collect();
            for (g_idx, t, g_const) in built {
                constant += g_const;
                templates_opt[g_idx] = Some(t);
            }
            let templates: Vec<Template<N>> =
                templates_opt.into_iter().map(Option::unwrap).collect();
            (templates, later_works)
        };

        // Propagate later waves (`waves[1..]`) in reverse topological order,
        // parallelizing across blocks within each wave.
        if !later_works_vec.is_empty() {
            let mut later_map: Vec<Option<Vec<F>>> = (0..self.blocks.len()).map(|_| None).collect();
            for (i, work) in later_works_vec {
                later_map[i] = Some(work);
            }
            for wave in layout.waves.get(1..).unwrap_or(&[]) {
                let wave_jobs: Vec<_> = wave
                    .iter()
                    .map(|&i| (i, later_map[i].take().unwrap()))
                    .collect();
                let exp_ref = exports.as_slice();
                let run_block = |(i, mut work): (usize, Vec<F>)| {
                    let b = &self.blocks[i];
                    let p = layout.positions[i];
                    for &(exp_idx, reg) in &layout.incoming_derived[i] {
                        work[reg as usize] += exp_ref[exp_idx as usize];
                    }
                    if b.hidden_len == 0 {
                        b.propagate(&mut work);
                    } else {
                        let (lo, hi_left, hi_right) = hidden_ref?;
                        b.layer_propagate_scalar(&mut work, lo, hi_left, hi_right, p.hidden);
                    }
                    Some((i, work))
                };
                let wave_done: Option<Vec<_>> = if wave_jobs.len() > 1 {
                    wave_jobs.into_par_iter().map(run_block).collect()
                } else {
                    wave_jobs.into_iter().map(run_block).collect()
                };
                for (i, work) in wave_done? {
                    let b = &self.blocks[i];
                    let n = b.slots.len();
                    let start = offsets[i];
                    buffer[start..start + n].copy_from_slice(&work[1..1 + n]);
                    let exp_start = layout.export_offsets[i];
                    exports[exp_start..exp_start + b.imports.len()]
                        .copy_from_slice(&work[b.imports_start()..]);
                    constant += work[0];
                }
            }
        }

        // Gather all incoming slot contributions in parallel by target owner.
        let exp_ref = exports.as_slice();
        let mut remaining_buf = buffer.as_mut_slice();
        let mut gather_buf_jobs = Vec::new();
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let p = layout.positions[i];
            if p.width == 1 || !shared {
                let (out, rest) = std::mem::take(&mut remaining_buf).split_at_mut(b.slots.len());
                remaining_buf = rest;
                if !layout.incoming_slots[i].is_empty() {
                    gather_buf_jobs.push((i, out));
                }
            }
        }
        debug_assert!(remaining_buf.is_empty());
        gather_buf_jobs
            .sort_unstable_by_key(|&(i, _)| std::cmp::Reverse(layout.incoming_slots[i].len()));

        let updates = if shared {
            let update_owners: Vec<usize> = (0..self.blocks.len())
                .rev()
                .filter(|&i| layout.positions[i].width > 1 && !layout.incoming_slots[i].is_empty())
                .collect();
            let (_, updates) = crate::multicore::join(
                || {
                    gather_buf_jobs.into_par_iter().for_each(|(i, out)| {
                        for &(exp_idx, reg) in &layout.incoming_slots[i] {
                            out[reg as usize - 1] += exp_ref[exp_idx as usize];
                        }
                    });
                },
                || {
                    update_owners
                        .into_par_iter()
                        .map(|i| {
                            let list: Vec<(usize, F)> = layout.incoming_slots[i]
                                .iter()
                                .map(|&(exp_idx, reg)| (reg as usize, exp_ref[exp_idx as usize]))
                                .collect();
                            (i, list)
                        })
                        .collect()
                },
            );
            updates
        } else {
            gather_buf_jobs.into_par_iter().for_each(|(i, out)| {
                for &(exp_idx, reg) in &layout.incoming_slots[i] {
                    out[reg as usize - 1] += exp_ref[exp_idx as usize];
                }
            });
            Vec::new()
        };

        Some((
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared: shared.then_some(slots::Shared {
                    templates: store(templates),
                    updates,
                    #[cfg(test)]
                    storage: tests::StoragePaths::default(),
                }),
            },
            constant,
        ))
    }
}

impl super::Block {
    fn evaluate_template_base(
        &self,
        position: Position,
        gates: Table<'_>,
        products: Table<'_>,
    ) -> Template<3> {
        let width = position.width;
        let (gs, gl) = gates.split(width);
        let (ls, ll) = products.split(width);
        let scales = gs.into_iter().zip(ls).map(|(x, y)| [x, y, x * y]).collect();
        let mut components = vec![Components([F::ZERO; 3]); self.work_len()];
        self.evaluate_at(
            &mut components,
            &Table(&gl, gates.1),
            &Table(&ll, products.1),
            position.gate / width,
            position.product / width,
        );
        Template {
            components,
            scales,
            active: 3,
        }
    }

    fn evaluate_template_full<const N: usize>(
        &self,
        position: Position,
        gates: Table<'_>,
        products: Table<'_>,
        hidden: Option<(&[F], &[F], &[F])>,
    ) -> Option<Template<N>> {
        let width = position.width;
        let (gs, gl) = gates.split(width);
        let (ls, ll) = products.split(width);
        let (hs, hl) = if self.hidden_len > 0 {
            let (lo, _, _) = hidden?;
            Table(lo, &[]).split(width)
        } else {
            Default::default()
        };
        let scales = gs
            .into_iter()
            .zip(ls)
            .enumerate()
            .map(|(lane, (x, y))| {
                let mut scales = [F::ZERO; N];
                scales[..3].copy_from_slice(&[x, y, x * y]);
                if let Some(&z) = hs.get(lane) {
                    scales[3..].copy_from_slice(&[z, z * x, z * y, z * x * y]);
                }
                scales
            })
            .collect();
        // Always evaluate gates into compact 48-byte `Components<3>` (2.33x
        // smaller than `Components<7>`), since `evaluate_at` never writes
        // components `3..`.
        let mut base = vec![Components([F::ZERO; 3]); self.work_len()];
        self.evaluate_at(
            &mut base,
            &Table(&gl, gates.1),
            &Table(&ll, products.1),
            position.gate / width,
            position.product / width,
        );
        let keep = 1 + self.slots.len();
        let kept_len = keep + self.imports.len();
        let mut components = Vec::with_capacity(kept_len);
        if self.hidden_len == 0 {
            self.propagate(&mut base);
            for &b in base[..keep].iter().chain(&base[self.imports_start()..]) {
                let mut row = [F::ZERO; N];
                row[..3].copy_from_slice(&b.0);
                components.push(Components(row));
            }
            return Some(Template {
                components,
                scales,
                active: N.min(3),
            });
        }
        let (_, hi_left, hi_right) = hidden?;
        let mut extra = vec![[F::ZERO; 4]; self.work_len()];
        self.layer_propagate_split(
            &mut base,
            &mut extra,
            &hl,
            hi_left,
            hi_right,
            position.hidden / width,
        );
        for (&b, &e) in base[..keep].iter().zip(&extra[..keep]).chain(
            base[self.imports_start()..]
                .iter()
                .zip(&extra[self.imports_start()..]),
        ) {
            let mut row = [F::ZERO; N];
            row[..3].copy_from_slice(&b.0);
            row[3..N].copy_from_slice(&e[..N - 3]);
            components.push(Components(row));
        }
        Some(Template {
            components,
            scales,
            active: N,
        })
    }

    #[inline]
    fn write_temporary_row_uninit(
        xs: &[F],
        ys: &[F],
        xys: &[F],
        row: &mut [std::mem::MaybeUninit<F>],
        weight: Components<3>,
    ) {
        let width = xs.len();
        assert_eq!(row.len(), width);
        let [w0, w1, w2] = weight.0;
        let mask = (usize::from(w0 != F::ZERO))
            | (usize::from(w1 != F::ZERO) << 1)
            | (usize::from(w2 != F::ZERO) << 2);
        match mask {
            0 => row.fill(std::mem::MaybeUninit::new(F::ZERO)),
            1 | 2 | 4 => {
                let (src, scalar) = match mask {
                    1 => (xs, w0),
                    2 => (ys, w1),
                    _ => (xys, w2),
                };
                if width <= 256 {
                    let mut tmp = [F::ZERO; 256];
                    crate::binary_field::mul_scalar_into(src, &mut tmp[..width], scalar);
                    for (dst, &val) in row.iter_mut().zip(&tmp[..width]) {
                        dst.write(val);
                    }
                } else {
                    for (dst, &val) in row.iter_mut().zip(src) {
                        dst.write(val * scalar);
                    }
                }
            }
            3 | 5 | 6 => {
                let (a_w, a_s, b_w, b_s) = match mask {
                    3 => (w0, xs, w1, ys),
                    5 => (w0, xs, w2, xys),
                    _ => (w1, ys, w2, xys),
                };
                let (dst_q, dst_rem) = row.as_chunks_mut::<4>();
                let (a_q, a_rem) = a_s.as_chunks::<4>();
                let (b_q, b_rem) = b_s.as_chunks::<4>();
                for ((dst, a), b) in dst_q.iter_mut().zip(a_q).zip(b_q) {
                    let mut sum0 = ProductSum::default();
                    let mut sum1 = ProductSum::default();
                    let mut sum2 = ProductSum::default();
                    let mut sum3 = ProductSum::default();
                    sum0.add(a[0], a_w);
                    sum1.add(a[1], a_w);
                    sum2.add(a[2], a_w);
                    sum3.add(a[3], a_w);
                    sum0.add(b[0], b_w);
                    sum1.add(b[1], b_w);
                    sum2.add(b[2], b_w);
                    sum3.add(b[3], b_w);
                    dst[0].write(sum0.sum());
                    dst[1].write(sum1.sum());
                    dst[2].write(sum2.sum());
                    dst[3].write(sum3.sum());
                }
                for ((dst, &a), &b) in dst_rem.iter_mut().zip(a_rem).zip(b_rem) {
                    let mut sum = ProductSum::default();
                    sum.add(a, a_w);
                    sum.add(b, b_w);
                    dst.write(sum.sum());
                }
            }
            _ => {
                let (dst_q, dst_rem) = row.as_chunks_mut::<4>();
                let (x_q, x_rem) = xs.as_chunks::<4>();
                let (y_q, y_rem) = ys.as_chunks::<4>();
                let (xy_q, xy_rem) = xys.as_chunks::<4>();
                for (((dst, x), y), xy) in dst_q.iter_mut().zip(x_q).zip(y_q).zip(xy_q) {
                    let mut sum0 = ProductSum::default();
                    let mut sum1 = ProductSum::default();
                    let mut sum2 = ProductSum::default();
                    let mut sum3 = ProductSum::default();
                    sum0.add(x[0], w0);
                    sum1.add(x[1], w0);
                    sum2.add(x[2], w0);
                    sum3.add(x[3], w0);
                    sum0.add(y[0], w1);
                    sum1.add(y[1], w1);
                    sum2.add(y[2], w1);
                    sum3.add(y[3], w1);
                    sum0.add(xy[0], w2);
                    sum1.add(xy[1], w2);
                    sum2.add(xy[2], w2);
                    sum3.add(xy[3], w2);
                    dst[0].write(sum0.sum());
                    dst[1].write(sum1.sum());
                    dst[2].write(sum2.sum());
                    dst[3].write(sum3.sum());
                }
                for (((dst, &x), &y), &xy) in dst_rem.iter_mut().zip(x_rem).zip(y_rem).zip(xy_rem) {
                    let mut sum = ProductSum::default();
                    sum.add(x, w0);
                    sum.add(y, w1);
                    sum.add(xy, w2);
                    dst.write(sum.sum());
                }
            }
        }
    }

    /// Propagate a group's template once, then expand its temporary weights
    /// directly into uninitialized rows without a prior zero-fill pass.
    fn write_temporary_weights_uninit(
        &self,
        template: &mut Template<3>,
        out: &mut [std::mem::MaybeUninit<F>],
    ) {
        #[cfg(feature = "multicore")]
        const WEIGHTS_PER_TASK: usize = 1 << 13;
        #[cfg(feature = "multicore")]
        const ZERO: Components<3> = Components([F::ZERO; 3]);
        let scales = &template.scales;
        let width = scales.len();
        assert_eq!(out.len(), self.hidden_len * width);
        let mut xs = Vec::with_capacity(width);
        let mut ys = Vec::with_capacity(width);
        let mut xys = Vec::with_capacity(width);
        for &[x, y, xy] in scales {
            xs.push(x);
            ys.push(y);
            xys.push(xy);
        }
        #[cfg(feature = "multicore")]
        if out.len() >= 2 * WEIGHTS_PER_TASK && crate::multicore::current_num_threads() > 1 {
            let mut rows = vec![ZERO; self.hidden_len];
            self.layer_propagate_collect(&mut template.components, |k, weight| {
                rows[k] = weight;
            });
            let rows_per_task = (WEIGHTS_PER_TASK / width).max(1);
            out.par_chunks_mut(rows_per_task * width)
                .zip(rows.par_chunks(rows_per_task))
                .for_each(|(out, rows)| {
                    for (dst, &weight) in out.chunks_exact_mut(width).zip(rows) {
                        Self::write_temporary_row_uninit(&xs, &ys, &xys, dst, weight);
                    }
                });
            return;
        }
        self.layer_propagate_collect(&mut template.components, |k, weight| {
            Self::write_temporary_row_uninit(
                &xs,
                &ys,
                &xys,
                &mut out[k * width..][..width],
                weight,
            );
        });
    }

    /// Propagate only linear definitions and collect the weight of each
    /// temporary product, skipping both nonlinear factor forms without
    /// scattering zeros.
    fn layer_propagate_collect<C: super::execute::Coefficient>(
        &self,
        work: &mut [C],
        mut on_product: impl FnMut(usize, C),
    ) {
        let mut code = &*self.layered;
        let mut cursor = self.hidden_len;
        for j in (1 + self.slots.len()..self.imports_start()).rev() {
            let w = work[j];
            let header = code[0];
            let nonlinear = header & super::PRODUCT != 0;
            let n = (header & !super::PRODUCT) as usize;
            if !w.is_zero() {
                for &idx in &code[1..1 + n] {
                    work[idx as usize].add_base(w);
                }
            }
            code = &code[1 + n..];
            if nonlinear {
                cursor -= 1;
                on_product(cursor, w);
                let na = (code[0] & !super::PRODUCT) as usize;
                code = &code[1 + na..];
                let nb = (code[0] & !super::PRODUCT) as usize;
                code = &code[1 + nb..];
            }
        }
        assert!(code.is_empty() && cursor == 0);
    }

    /// Sparse split propagation for `Components<7>` templates: keeps `base`
    /// (48 bytes) and `extra` (64 bytes, 1 cache line) separate, updates only
    /// `extra[idx][0]` for `a` and `extra[idx][1..4]` for `b`, and skips zero
    /// `extra` propagation.
    fn layer_propagate_split(
        &self,
        base: &mut [Components<3>],
        extra: &mut [[F; 4]],
        hl: &[F],
        hi_left: &[F],
        hi_right: &[F],
        hidden_base: usize,
    ) {
        let lo_mask = hl.len() - 1;
        let lo_shift = hl.len().trailing_zeros();
        let mut code = &*self.layered;
        let mut cursor = self.hidden_len;
        for j in (1 + self.slots.len()..self.imports_start()).rev() {
            let wb = base[j];
            let we = extra[j];
            let header = code[0];
            let nonlinear = header & super::PRODUCT != 0;
            let n = (header & !super::PRODUCT) as usize;
            let indices = &code[1..1 + n];
            code = &code[1 + n..];
            let wb_nz = (wb.0[0].bits() | wb.0[1].bits() | wb.0[2].bits()) != 0;
            if wb_nz {
                for &idx in indices {
                    let dst = &mut base[idx as usize].0;
                    dst[0] += wb.0[0];
                    dst[1] += wb.0[1];
                    dst[2] += wb.0[2];
                }
            }
            if (we[0].bits() | we[1].bits() | we[2].bits() | we[3].bits()) != 0 {
                for &idx in indices {
                    let dst = &mut extra[idx as usize];
                    dst[0] += we[0];
                    dst[1] += we[1];
                    dst[2] += we[2];
                    dst[3] += we[3];
                }
            }
            if nonlinear {
                cursor -= 1;
                let pos = hidden_base + cursor;
                let lo = hl[pos & lo_mask];
                let hi_idx = pos >> lo_shift;
                let na = (code[0] & !super::PRODUCT) as usize;
                let a_indices = &code[1..1 + na];
                code = &code[1 + na..];
                let nb = (code[0] & !super::PRODUCT) as usize;
                let b_indices = &code[1..1 + nb];
                code = &code[1 + nb..];
                if wb_nz {
                    let [q_left, q_right] = crate::binary_field::independent_products(
                        [lo, lo],
                        [hi_left[hi_idx], hi_right[hi_idx]],
                    );
                    if q_left != F::ZERO {
                        for &idx in a_indices {
                            extra[idx as usize][0] += q_left;
                        }
                    }
                    if q_right != F::ZERO {
                        let [b0, b1, b2] =
                            crate::binary_field::independent_products(wb.0, [q_right; 3]);
                        for &idx in b_indices {
                            let dst = &mut extra[idx as usize];
                            dst[1] += b0;
                            dst[2] += b1;
                            dst[3] += b2;
                        }
                    }
                } else {
                    let q_left = lo * hi_left[hi_idx];
                    if q_left != F::ZERO {
                        for &idx in a_indices {
                            extra[idx as usize][0] += q_left;
                        }
                    }
                }
            }
        }
        assert!(code.is_empty() && cursor == 0);
    }

    /// Scalar propagation for ungrouped blocks with temporary products, using
    /// precomputed `hi_left` / `hi_right` to evaluate `a` and `b` with lower
    /// multiply latency.
    fn layer_propagate_scalar(
        &self,
        work: &mut [F],
        lo: &[F],
        hi_left: &[F],
        hi_right: &[F],
        hidden_base: usize,
    ) {
        let lo_mask = lo.len() - 1;
        let lo_shift = lo.len().trailing_zeros();
        let mut code = &*self.layered;
        let mut cursor = self.hidden_len;
        for j in (1 + self.slots.len()..self.imports_start()).rev() {
            let w = work[j];
            let header = code[0];
            let nonlinear = header & super::PRODUCT != 0;
            let n = (header & !super::PRODUCT) as usize;
            if w != F::ZERO {
                for &idx in &code[1..1 + n] {
                    work[idx as usize] += w;
                }
            }
            code = &code[1 + n..];
            if nonlinear {
                cursor -= 1;
                let pos = hidden_base + cursor;
                let lo_val = lo[pos & lo_mask];
                let hi_idx = pos >> lo_shift;
                let na = (code[0] & !super::PRODUCT) as usize;
                let a_indices = &code[1..1 + na];
                code = &code[1 + na..];
                let nb = (code[0] & !super::PRODUCT) as usize;
                let b_indices = &code[1..1 + nb];
                code = &code[1 + nb..];
                if w != F::ZERO {
                    let [q_left, w_hi_right] = crate::binary_field::independent_products(
                        [lo_val, w],
                        [hi_left[hi_idx], hi_right[hi_idx]],
                    );
                    let b_val = lo_val * w_hi_right;
                    if q_left != F::ZERO {
                        for &idx in a_indices {
                            work[idx as usize] += q_left;
                        }
                    }
                    if b_val != F::ZERO {
                        for &idx in b_indices {
                            work[idx as usize] += b_val;
                        }
                    }
                } else {
                    let q_left = lo_val * hi_left[hi_idx];
                    if q_left != F::ZERO {
                        for &idx in a_indices {
                            work[idx as usize] += q_left;
                        }
                    }
                }
            }
        }
        assert!(code.is_empty() && cursor == 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batched_weights_match_individual_lookups_across_rows() {
        let high = [F::ONE, F::ZERO, F::from_bits(u128::MAX), F::from_bits(7)];
        let low = std::array::from_fn::<_, 8, _>(|i| F::from_bits((i as u128 + 1) << 120));
        for width in [1, 2, 4, 8] {
            let table = Table(&low[..width], &high);
            for i in 0..=width * high.len() - 4 {
                assert_eq!(table.four(i), std::array::from_fn(|k| table.at(i + k)));
            }
        }
    }

    impl Plan {
        /// The sumcheck positions of the gates, of their products and of the
        /// temporary products, in the order the circuit was built.
        pub(crate) fn permutations(&self) -> [Vec<u32>; 3] {
            let mut positions = [(); 3].map(|()| Vec::new());
            for i in 0..self.blocks.len() {
                let p = self.position(i);
                let next = self.blocks.get(i + 1);
                let ends = next.map_or([self.gates, self.products, self.temporaries], |b| {
                    [b.gate, b.product, b.hidden_start]
                });
                let firsts = [p.gate, p.product, p.hidden];
                for ((map, end), first) in positions.iter_mut().zip(ends).zip(firsts) {
                    let count = end - map.len();
                    map.extend((0..count).map(|k| (first + p.lane + k * p.width) as u32));
                }
            }
            positions
        }
    }

    use super::super::PRODUCT;
    use crate::{BinaryCircuit, BinaryCircuitBuilder, BinaryWire};

    // The ripple-carry addition of the BLAKE2 gadget: each carry is
    // x + (x + y)(x + carry), and each sum bit is a derived form.
    fn add(b: &mut BinaryCircuitBuilder, x: &[BinaryWire], y: &[BinaryWire]) -> Vec<BinaryWire> {
        let mut carry = BinaryWire::constant(false);
        (0..x.len())
            .map(|i| {
                let p = x[i].clone().xor(&y[i]).unwrap();
                let sum = p.clone().xor(&carry).unwrap();
                if i + 1 < x.len() {
                    let other = x[i].clone().xor(&carry).unwrap();
                    carry = b.assign(x[i].clone(), Some([p, other])).unwrap();
                }
                b.derive(sum).unwrap()
            })
            .collect()
    }

    fn rotate_xor(x: &[BinaryWire], y: &[BinaryWire], r: usize) -> Vec<BinaryWire> {
        (0..x.len())
            .map(|i| {
                let j = (i + r) % x.len();
                x[j].clone().xor(&y[j]).unwrap()
            })
            .collect()
    }

    // Identical blocks shaped like half a BLAKE2 mixing step over 64-bit
    // words. Each block reads only the committed outputs of the block
    // before it, so all of them qualify for groups. Adding a fresh word
    // to a sum computed in the same block compiles into one merged carry
    // run per addition.
    fn mixing_blocks(blocks: usize) -> BinaryCircuit {
        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut state: Vec<Vec<BinaryWire>> = (0..5)
            .map(|_| (0..64).map(|_| b.input().unwrap()).collect())
            .collect();
        b.projection_boundary();
        for _ in 0..blocks {
            let [x, y, z, w, m] = &state[..] else {
                unreachable!()
            };
            let xy = add(&mut b, x, y);
            let x = add(&mut b, &xy, m);
            let w = rotate_xor(w, &x, 32);
            let z = add(&mut b, z, &w);
            let y = rotate_xor(y, &z, 24);
            let m = rotate_xor(m, &z, 7);
            state = [x, y, z, w, m]
                .iter()
                .map(|word| {
                    word.iter()
                        .map(|bit| b.assign(bit.clone(), None).unwrap())
                        .collect()
                })
                .collect();
            b.projection_boundary();
        }
        b.build().unwrap()
    }

    // Weight every gate, left factor and right factor (product weight times
    // gate weight) straight from the circuit's own forms, then substitute
    // the derived forms in reverse. No compiled instruction is read.
    fn direct_walk(c: &BinaryCircuit, g: &[F], l: &[F]) -> (Vec<F>, F) {
        use super::super::super::{Affine, Wire};
        fn spread(
            c: &BinaryCircuit,
            f: &Affine,
            w: F,
            slots: &mut [F],
            derived: &mut [F],
            constant: &mut F,
        ) {
            if f.constant() {
                *constant += w;
            }
            for wire in c.wires(f) {
                match wire {
                    Wire::Witness(i) => slots[i as usize] += w,
                    Wire::Derived(i) => derived[i as usize] += w,
                }
            }
        }
        let mut slots = vec![F::ZERO; c.bits];
        let mut derived = vec![F::ZERO; c.derived.len()];
        let mut constant = F::ZERO;
        let mut p = 0;
        for (i, (gate, factors)) in c.gates_with_products().enumerate() {
            slots[gate.output as usize] += g[i];
            spread(
                c,
                &gate.linear,
                g[i],
                &mut slots,
                &mut derived,
                &mut constant,
            );
            if let Some([left, right]) = factors {
                spread(c, left, l[p], &mut slots, &mut derived, &mut constant);
                spread(
                    c,
                    right,
                    l[p] * g[i],
                    &mut slots,
                    &mut derived,
                    &mut constant,
                );
                p += 1;
            }
        }
        for (i, f) in c.derived.iter().enumerate().rev() {
            let w = derived[i];
            spread(c, f, w, &mut slots, &mut derived, &mut constant);
        }
        (slots, constant)
    }

    #[test]
    fn grouped_imports_can_return_to_an_earlier_block() {
        use crate::binary_field::equality_table;

        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let x = b.input().unwrap();
        let z = b.input().unwrap();
        b.projection_boundary();
        let y = b.input().unwrap();
        b.projection_boundary();
        for _ in 0..8 {
            for _ in 0..64 {
                b.assign(x.clone(), Some([y.clone(), z.clone()])).unwrap();
            }
            b.projection_boundary();
        }
        let circuit = b.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        assert_eq!(plan.alignment_counts()[1], 8);
        assert_eq!(
            plan.blocks.last().unwrap().imports,
            [(0, 1), (1, 1), (0, 2)]
        );

        let lanes = equality_table(&[F::from_bits(2); 3]);
        let gates = equality_table(&[F::from_bits(3); 6]);
        let products = equality_table(&[F::from_bits(5); 6]);
        let [g, l, _] = plan.permutations();
        let expand = |indices: &[u32], high: &[F]| {
            indices
                .iter()
                .map(|&i| Table(&lanes, high).at(i as usize))
                .collect::<Vec<_>>()
        };
        let (expected, constant) = direct_walk(
            &circuit.expand(),
            &expand(&g, &gates),
            &expand(&l, &products),
        );
        let (actual, value) = plan
            .aligned_project((&lanes, &gates), (&lanes, &products), None)
            .unwrap();
        assert_eq!(value, constant);
        assert!(actual.ordered().flatten().copied().eq(expected));
    }

    // The gate offset within its block and the length of each merged carry run.
    fn carry_runs(block: &super::super::Block) -> Vec<(usize, usize)> {
        let mut runs = Vec::new();
        let mut i = 0;
        for page in block.gates.iter() {
            let mut code = &page[..];
            while !code.is_empty() {
                if code[0] == PRODUCT {
                    runs.push((i, code[1] as usize));
                    i += code[1] as usize;
                    code = &code[6..];
                } else if code[0] & PRODUCT != 0 {
                    i += 1;
                    code = &code[4..];
                } else {
                    code = &code[1..];
                    let mut forms = 1;
                    while forms > 0 {
                        let header = code[0];
                        forms += if header & PRODUCT != 0 { 1 } else { -1 };
                        code = &code[1 + (header & !PRODUCT) as usize..];
                    }
                    i += 1;
                }
            }
        }
        runs
    }

    #[derive(Default)]
    pub(super) struct StoragePaths {
        pub(super) scratch: bool,
        pub(super) in_place: bool,
    }

    #[test]
    fn grouped_carry_runs_match_a_direct_walk_in_both_slot_orders() {
        // The extra block needs more temporary registers than fit in the
        // packed output and sends contributions back into the last group.
        check_carry_runs(mixing_blocks(24));
        let packed = check_carry_runs(mixing_blocks(25));
        assert!(packed.scratch, "packed projection must use scratch space");
        assert!(packed.in_place, "packed projection must reuse output space");
    }

    fn check_carry_runs(circuit: BinaryCircuit) -> StoragePaths {
        let plan = circuit.projection.as_ref().unwrap();
        let layout = plan.alignment.as_ref().unwrap();
        let low = 64;
        let gate_count = circuit.gate_count();
        let product_count = circuit.product_count();
        // The first 24 mixing blocks form groups of 16 and 8. Each grouped block
        // has merged carry runs; some of their groups of four straddle a
        // row of the reduced table and some fit inside one.
        let widths: Vec<_> = layout.positions.iter().map(|p| p.width).collect();
        assert_eq!(widths.iter().filter(|&&w| w == 16).count(), 16);
        assert_eq!(widths.iter().filter(|&&w| w == 8).count(), 8);
        let (mut straddle, mut inside) = (0, 0);
        for (block, p) in plan.blocks.iter().zip(&layout.positions) {
            if p.width == 1 {
                continue;
            }
            let runs = carry_runs(block);
            assert!(runs.iter().any(|&(_, n)| n >= 64 / 2), "{runs:?}");
            let row = low / p.width;
            for (offset, n) in runs {
                for k in (0..n / 4 * 4).step_by(4) {
                    let index = p.gate / p.width + offset + k;
                    if index % row + 4 > row {
                        straddle += 1;
                    } else {
                        inside += 1;
                    }
                }
            }
        }
        assert!(straddle > 0 && inside > 0, "{straddle} {inside}");

        let [g, l, _] = plan.permutations();
        let mut seed = 0x9e37_79b9_7f4a_7c15_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d)
                .wrapping_add(0x6a09_e667);
            F::from_bits(seed ^ (seed << 64))
        };
        // Grouping sums the low half over the lane coordinates, so it must
        // be an equality table. The high half can be any weights.
        let mut table = |n: usize| {
            let point: Vec<F> = (0..low.trailing_zeros()).map(|_| next()).collect();
            let lo: Vec<F> = (0..low)
                .map(|i| {
                    (point.iter().enumerate()).fold(F::ONE, |acc, (bit, &r)| {
                        acc * if i >> bit & 1 == 1 { r } else { F::ONE + r }
                    })
                })
                .collect();
            let hi: Vec<F> = (0..n.div_ceil(low)).map(|_| next()).collect();
            (lo, hi)
        };
        let gates = table(gate_count);
        let products = table(product_count);
        // Packing ordinary blocks must not reserve the extra coefficients
        // used to check temporary products.
        let order = plan.slot_order(low, 0, |_| true).unwrap();
        let (packed, _) = plan
            .aligned_project(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
            )
            .unwrap();
        assert!(matches!(
            packed.shared.unwrap().templates,
            Templates::Ordinary(_)
        ));
        let at = |(lo, hi): &(Vec<F>, Vec<F>), i: usize| Table(lo, hi).at(i);
        let (expected, constant) = plan.project(
            |i| at(&gates, g[i] as usize),
            |i| at(&products, l[i] as usize),
        );
        let (actual, value) = plan
            .aligned_project((&gates.0, &gates.1), (&products.0, &products.1), None)
            .unwrap();
        assert_eq!(value, constant);
        let expected: Vec<F> = expected.ordered().flatten().copied().collect();
        let actual: Vec<F> = actual.ordered().flatten().copied().collect();
        assert_eq!(actual.len(), expected.len());
        if let Some(i) = (0..actual.len()).find(|&i| actual[i] != expected[i]) {
            panic!("slot {i} differs from the block-by-block projection");
        }
        // The block-by-block projection shares the carry loop with the
        // grouped one, so also compare with a walk of the circuit's forms.
        let g: Vec<F> = g.iter().map(|&i| at(&gates, i as usize)).collect();
        let l: Vec<F> = l.iter().map(|&i| at(&products, i as usize)).collect();
        let (walked, walked_constant) = direct_walk(&circuit.expand(), &g, &l);
        assert_eq!(walked_constant, constant);
        assert_eq!(actual.len(), walked.len());
        if let Some(i) = (0..actual.len()).find(|&i| actual[i] != walked[i]) {
            panic!("slot {i} differs from a direct walk");
        }

        // Start partway through a column. Weight the direct walk one slot at
        // a time, independently of how the verifier combines a whole group.
        let base = low / 2;
        let order = plan.slot_order(low, base, |_| true).unwrap();
        let (rows, columns) = table(base + walked.len());
        let (packed, value) = plan
            .aligned_project(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
            )
            .unwrap();
        assert_eq!(value, walked_constant);
        let reordered = order.reorder(&walked);
        let (shared, individual) = reordered.split_at(order.prefix);
        assert!(!shared.is_empty() && !individual.is_empty());
        assert!(packed.ordered().flatten().eq(individual));
        let mut expected = F::ZERO;
        for (i, &weight) in shared.iter().enumerate() {
            let address = base + i;
            expected += weight * rows[address % low] * columns[address / low];
        }
        assert_eq!(
            packed.shared_value(&rows, &columns, |i| base + order.index(i)),
            expected
        );
        packed.shared.unwrap().storage
    }
}
