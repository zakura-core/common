//! Interleave repeated blocks over the low coordinates of both sumchecks.
//! Only the index assignments are part of the key. All weights are proof-local.

#[cfg(feature = "parallel-projection")]
pub(super) mod parallel;
pub(super) mod slots;
use super::{
    Block, COMPACT_FEEDBACK, LEFT_FEEDBACK, LEFT_SUM, PRODUCT, Plan, ProjectedSlots,
    RIGHT_FEEDBACK, RUN,
    execute::{Components, Weights, combine_components},
};
use crate::{
    binary_field::{F128 as F, ProductSum},
    multicore::prelude::*,
    transcript::BufferedHasher,
};
use std::{collections::HashMap, ops::Range, sync::Arc};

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
        let incoming = self.incoming();
        for (i, b) in self.blocks.iter().enumerate() {
            let end = self.blocks.get(i + 1);
            let ng = end.map_or(gates, |b| b.gate) - b.gate;
            let np = end.map_or(products, |b| b.product) - b.product;
            if ng < 64 || np < 64 || !incoming[i].derived.is_empty() {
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
        assert_eq!((gate, product), (gates, products));
        // Aligned execution routes imports directly. The reverse index is
        // needed only to determine eligibility and can be rebuilt on demand.
        self.incoming.take();
        self.alignment = Some(Layout {
            positions,
            groups,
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

    #[inline]
    fn table_parts(&self) -> Option<(&[F], &[F])> {
        Some((self.0, self.1))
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
    // The weight of each temporary product, if they are asked for.
    temporaries: Vec<Components<N>>,
}

impl<const N: usize> Components<N> {
    /// The weight in the lane that has these `scales`.
    #[inline]
    fn scaled(&self, scales: &[F; N]) -> F {
        let mut sum = ProductSum::default();
        for (&term, &scale) in self.0.iter().zip(scales) {
            sum.add(term, scale);
        }
        sum.sum()
    }
}

/// What a pass does at the temporary products.
enum Temporaries<'a> {
    /// Add the weights of their factors, given the factored equality weights
    /// of the products and the scales of the left and right factors.
    Factors((&'a [F], &'a [F], F, F)),
    /// Record the weights of the products themselves, in sumcheck order.
    Record(&'a mut [F]),
}

enum Templates {
    Ordinary(Vec<Template<3>>),
    Layered(Vec<Template<7>>),
}

/// One self-contained rebased sub-block of a large ungrouped tail block,
/// together with its precomputed 1-bit constant parity masks for deferral.
#[derive(Debug)]
pub(super) struct SubBlock {
    slot_range: Range<usize>,
    gate_offset: usize,
    product_offset: usize,
    block: Block,
    const_gates: Vec<u64>,
    const_left: Vec<u64>,
    const_right: Vec<(u32, u32)>,
}

/// Cached lazy decomposition of a self-contained ungrouped tail block.
#[derive(Debug)]
pub(super) struct TailSplit {
    block_idx: usize,
    subs: Vec<SubBlock>,
    /// Indices into `subs` sorted by descending `work_len` for LPT scheduling.
    pub(super) lpt_order: Vec<usize>,
}

/// Captured weights for deferring the self-contained tail block until terminal
/// evaluation against `(rows, columns)`.
pub(super) struct DeferredTail {
    pub(super) block_idx: usize,
    gate_lo: Vec<F>,
    gate_hi: Vec<F>,
    prod_lo: Vec<F>,
    prod_hi: Vec<F>,
}

impl DeferredTail {
    /// Evaluate a single LPT-ordered sub-block `lpt_idx` directly against `(rows, columns)`.
    pub(super) fn evaluate_sub(
        &self,
        plan: &Plan,
        lpt_idx: usize,
        rows: &[F],
        columns: &[F],
        placement: &crate::circuit::relation::SeparatedBinary,
    ) -> F {
        let tail = plan
            .tail_split()
            .expect("deferred tail requires a cached TailSplit");
        debug_assert_eq!(tail.block_idx, self.block_idx);
        let layout = plan.alignment.as_ref().unwrap();
        let p = layout.positions[self.block_idx];
        let total_slots = placement.slot_count();
        let last_slots = plan.blocks[self.block_idx].slots.len();
        let reordered_base = total_slots - last_slots;
        debug_assert!(
            placement
                .order
                .as_ref()
                .is_none_or(|o| o.index(plan.blocks[self.block_idx].slots.start) == reordered_base)
        );
        let gates = Table(&self.gate_lo, &self.gate_hi);
        let products = Table(&self.prod_lo, &self.prod_hi);
        let row_len = rows.len();
        let row_mask = row_len - 1;
        let row_log = row_len.trailing_zeros();

        let sub = &tail.subs[tail.lpt_order[lpt_idx]];
        with_tls_work(sub.block.work_len(), |work| {
            sub.block.evaluate_at_f(
                work,
                &gates,
                &products,
                p.gate + sub.gate_offset,
                p.product + sub.product_offset,
            );
            sub.block.propagate_f(work);
            let coeffs = &work[1..1 + sub.slot_range.len()];
            let mut off = 0usize;
            let mut cur_col = usize::MAX;
            let mut col_sum = ProductSum::default();
            let mut total = ProductSum::default();
            for (mut bit, mut len) in placement.reordered_address_runs(
                reordered_base + sub.slot_range.start..reordered_base + sub.slot_range.end,
            ) {
                while len != 0 {
                    let row = bit & row_mask;
                    let col = bit >> row_log;
                    let take = len.min(row_len - row);
                    if col != cur_col {
                        if cur_col != usize::MAX {
                            total.add(std::mem::take(&mut col_sum).sum(), columns[cur_col]);
                        }
                        cur_col = col;
                    }
                    col_sum.add_pairs(&coeffs[off..off + take], &rows[row..row + take]);
                    off += take;
                    bit += take;
                    len -= take;
                }
            }
            debug_assert_eq!(off, coeffs.len());
            if cur_col != usize::MAX {
                total.add(col_sum.sum(), columns[cur_col]);
            }
            total.sum()
        })
    }

    pub(super) fn evaluate(
        &self,
        plan: &Plan,
        rows: &[F],
        columns: &[F],
        placement: &crate::circuit::relation::SeparatedBinary,
    ) -> F {
        let tail = plan
            .tail_split()
            .expect("deferred tail requires a cached TailSplit");
        let n = tail.lpt_order.len();
        #[cfg(feature = "multicore")]
        if n > 1 && crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            use std::sync::atomic::{AtomicUsize, Ordering};
            let next = AtomicUsize::new(0);
            let workers = crate::multicore::current_num_threads().min(n);
            return (0..workers)
                .into_par_iter()
                .map(|_| {
                    let mut acc = F::ZERO;
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        acc += self.evaluate_sub(plan, idx, rows, columns, placement);
                    }
                    acc
                })
                .reduce(|| F::ZERO, |a, b| a + b);
        }
        (0..n).fold(F::ZERO, |acc, idx| {
            acc + self.evaluate_sub(plan, idx, rows, columns, placement)
        })
    }
}

#[cfg(feature = "experimental-circuit")]
fn split_rows_for_runs<'a>(
    rows_vecs: &'a mut [Vec<F>],
    first_bit: usize,
    row_log: usize,
    task_runs: &[Vec<(usize, usize)>],
) -> Vec<Vec<&'a mut [F]>> {
    let rows = 1usize << row_log;
    let row_mask = rows - 1;
    let mut piece_counts = Vec::with_capacity(task_runs.len());
    let mut pieces: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for (task_id, runs) in task_runs.iter().enumerate() {
        let mut p_idx = 0usize;
        for &(mut bit, mut len) in runs {
            while len != 0 {
                let rel = bit - first_bit;
                let col = rel >> row_log;
                let row = rel & row_mask;
                let take = len.min(rows - row);
                pieces.push((col, row, row + take, task_id, p_idx));
                p_idx += 1;
                bit += take;
                len -= take;
            }
        }
        piece_counts.push(p_idx);
    }
    pieces.sort_unstable_by_key(|&(col, row_start, ..)| (col, row_start));

    let mut out: Vec<Vec<Option<&'a mut [F]>>> = piece_counts
        .iter()
        .map(|&n| {
            let mut v = Vec::with_capacity(n);
            v.resize_with(n, || None);
            v
        })
        .collect();

    let mut p_cursor = 0usize;
    for (col, col_vec) in rows_vecs.iter_mut().enumerate() {
        let mut rem = col_vec.as_mut_slice();
        let mut cur_row = 0usize;
        while p_cursor < pieces.len() && pieces[p_cursor].0 == col {
            let (_, row_start, row_end, task_id, p_idx) = pieces[p_cursor];
            p_cursor += 1;
            assert!(
                row_start >= cur_row,
                "overlapping packed address runs in aligned_project_into_rows"
            );
            let (_, after) = rem.split_at_mut(row_start - cur_row);
            let (slice, rest) = after.split_at_mut(row_end - row_start);
            out[task_id][p_idx] = Some(slice);
            cur_row = row_end;
            rem = rest;
        }
    }
    debug_assert_eq!(p_cursor, pieces.len());
    out.into_iter()
        .map(|v| v.into_iter().map(Option::unwrap).collect())
        .collect()
}

fn with_tls_work<R>(len: usize, f: impl FnOnce(&mut [F]) -> R) -> R {
    thread_local! {
        static TLS_WORK: std::cell::RefCell<Vec<F>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    TLS_WORK.with(|cell| {
        let mut fallback;
        let mut borrowed = cell.try_borrow_mut();
        let work: &mut Vec<F> = match &mut borrowed {
            Ok(guard) => guard,
            Err(_) => {
                fallback = Vec::new();
                &mut fallback
            }
        };
        work.clear();
        work.resize(len, F::ZERO);
        f(work)
    })
}

fn eval_sub_constant(
    sub: &SubBlock,
    gates: &Table<'_>,
    products: &Table<'_>,
    gate_base: usize,
    prod_base: usize,
) -> F {
    let mut total = ProductSum::default();

    let g_width = gates.0.len();
    let g_mask = g_width - 1;
    let g_shift = g_width.trailing_zeros();
    let g_start = gate_base + sub.gate_offset;
    let mut cur_hi = usize::MAX;
    let mut acc = F::ZERO;
    for (word_idx, &bits_word) in sub.const_gates.iter().enumerate() {
        let mut bits = bits_word;
        while bits != 0 {
            let pos = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let idx = g_start + word_idx * 64 + pos;
            let hi = idx >> g_shift;
            if hi != cur_hi {
                if cur_hi != usize::MAX {
                    total.add(acc, gates.1[cur_hi]);
                }
                cur_hi = hi;
                acc = F::ZERO;
            }
            acc += gates.0[idx & g_mask];
        }
    }
    if cur_hi != usize::MAX {
        total.add(acc, gates.1[cur_hi]);
    }

    let l_width = products.0.len();
    let l_mask = l_width - 1;
    let l_shift = l_width.trailing_zeros();
    let p_start = prod_base + sub.product_offset;
    let mut cur_hi = usize::MAX;
    let mut acc = F::ZERO;
    for (word_idx, &bits_word) in sub.const_left.iter().enumerate() {
        let mut bits = bits_word;
        while bits != 0 {
            let pos = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let idx = p_start + word_idx * 64 + pos;
            let hi = idx >> l_shift;
            if hi != cur_hi {
                if cur_hi != usize::MAX {
                    total.add(acc, products.1[cur_hi]);
                }
                cur_hi = hi;
                acc = F::ZERO;
            }
            acc += products.0[idx & l_mask];
        }
    }
    if cur_hi != usize::MAX {
        total.add(acc, products.1[cur_hi]);
    }

    const STRIP: usize = 64;
    let mut p_buf = [F::ZERO; STRIP];
    let mut g_buf = [F::ZERO; STRIP];
    let mut n = 0usize;
    let mut cur_pair = (usize::MAX, usize::MAX);
    let mut strip_sum = ProductSum::default();
    for &(pk, gk) in &sub.const_right {
        let pi = p_start + pk as usize;
        let gi = g_start + gk as usize;
        let pair = (pi >> l_shift, gi >> g_shift);
        if pair != cur_pair {
            if n > 0 {
                strip_sum.add_pairs(&p_buf[..n], &g_buf[..n]);
                n = 0;
            }
            if cur_pair.0 != usize::MAX {
                let coeff = products.1[cur_pair.0] * gates.1[cur_pair.1];
                total.add(std::mem::take(&mut strip_sum).sum(), coeff);
            }
            cur_pair = pair;
        }
        p_buf[n] = products.0[pi & l_mask];
        g_buf[n] = gates.0[gi & g_mask];
        n += 1;
        if n == STRIP {
            strip_sum.add_pairs(&p_buf, &g_buf);
            n = 0;
        }
    }
    if n > 0 {
        strip_sum.add_pairs(&p_buf[..n], &g_buf[..n]);
    }
    if cur_pair.0 != usize::MAX {
        let coeff = products.1[cur_pair.0] * gates.1[cur_pair.1];
        total.add(strip_sum.sum(), coeff);
    }

    total.sum()
}

/// Build 1-bit constant parity masks `(const_gates, const_left, const_right)` directly
/// from a self-contained `Block`'s compiled instruction pages (works on stripped verifier keys).
fn build_const_masks(block: &Block) -> (Vec<u64>, Vec<u64>, Vec<(u32, u32)>) {
    let mut val = vec![false; block.work_len()];
    if !val.is_empty() {
        val[0] = true;
    }
    // Collect definition instructions in forward page order (reverse topological order),
    // then replay them in reverse to evaluate derived constant parities in construction order.
    let mut def_insts: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut j = block.imports_start();
    for (page_idx, page) in block.definitions.iter().enumerate() {
        let mut off = 0usize;
        while off < page.len() {
            let header = page[off];
            if header & RUN != 0 {
                let width = (header & !RUN) as usize;
                let count = page[off + 1] as usize;
                let end_off = off + 2 + width;
                def_insts.push((page_idx, off, end_off, j));
                j -= count;
                off = end_off;
            } else {
                let width = header as usize;
                let end_off = off + 1 + width;
                def_insts.push((page_idx, off, end_off, j));
                j -= 1;
                off = end_off;
            }
        }
    }
    debug_assert_eq!(j, 1 + block.slots.len());
    for &(page_idx, start_off, end_off, top_j) in def_insts.iter().rev() {
        let code = &block.definitions[page_idx][start_off..end_off];
        if code[0] & RUN != 0 {
            let count = code[1] as usize;
            let ends = &code[2..];
            let d_lo = top_j - count;
            for t in 0..count {
                let mut acc = false;
                for &last in ends {
                    acc ^= val[last as usize + 1 - count + t];
                }
                val[d_lo + t] = acc;
            }
        } else {
            let mut acc = false;
            for &r in &code[1..] {
                acc ^= val[r as usize];
            }
            val[top_j - 1] = acc;
        }
    }

    let mut const_gates = Vec::new();
    let mut const_left = Vec::new();
    let mut const_right = Vec::new();
    let set_bit = |words: &mut Vec<u64>, idx: usize| {
        let w = idx / 64;
        if w >= words.len() {
            words.resize(w + 1, 0);
        }
        words[w] |= 1u64 << (idx % 64);
    };

    let mut g_idx = 0usize;
    let mut p_idx = 0usize;
    for page in block.gates.iter() {
        let mut code = &page[..];
        while !code.is_empty() {
            if code[0] == PRODUCT {
                let count = code[1] as usize;
                let kind = code[2];
                let out = code[3] as usize;
                let a = code[4] as usize;
                let sum = code[5] as usize;
                for k in 0..count {
                    let vn = val[out + k];
                    let vo = val[out - 1 + k];
                    let va = val[a + k];
                    let vs = val[sum + k];
                    let (cg, cl, cr) = match kind {
                        LEFT_SUM => (vn ^ va, vo ^ vs, vo ^ va),
                        LEFT_FEEDBACK => (vn ^ vo, va ^ vs, vo ^ va),
                        RIGHT_FEEDBACK => (vn ^ vo, vo ^ va, va ^ vs),
                        COMPACT_FEEDBACK => (vn ^ va, va ^ vs, vo ^ va),
                        _ => unreachable!("only compiler-generated runs are evaluated"),
                    };
                    if cg {
                        set_bit(&mut const_gates, g_idx + k);
                    }
                    if cl {
                        set_bit(&mut const_left, p_idx + k);
                    }
                    if cr {
                        const_right.push(((p_idx + k) as u32, (g_idx + k) as u32));
                    }
                }
                g_idx += count;
                p_idx += count;
                code = &code[6..];
                continue;
            }
            if code[0] & PRODUCT != 0 {
                let short = &code[..4];
                let v0 = val[(short[0] & !PRODUCT) as usize];
                let (cg, cl, cr) = if short[1] & PRODUCT != 0 {
                    let v1 = val[(short[1] & !PRODUCT) as usize];
                    let v2 = val[(short[2] & !PRODUCT) as usize];
                    let v3 = if short[3] != u32::MAX {
                        val[short[3] as usize]
                    } else {
                        false
                    };
                    if short[2] & PRODUCT == 0 {
                        (v0 ^ v1, v2 ^ v3, v1 ^ v3)
                    } else {
                        (v0 ^ v1, v1 ^ v3, v2 ^ v3)
                    }
                } else {
                    let v1 = val[short[1] as usize];
                    let v2 = val[short[2] as usize];
                    let v3 = val[short[3] as usize];
                    (v0 ^ v1, v1 ^ v2, v1 ^ v3)
                };
                if cg {
                    set_bit(&mut const_gates, g_idx);
                }
                if cl {
                    set_bit(&mut const_left, p_idx);
                }
                if cr {
                    const_right.push((p_idx as u32, g_idx as u32));
                }
                g_idx += 1;
                p_idx += 1;
                code = &code[4..];
                continue;
            }
            let out = code[0] as usize;
            code = &code[1..];
            let header = code[0];
            let len = (header & !PRODUCT) as usize;
            let mut cg = val[out];
            for &r in &code[1..1 + len] {
                cg ^= val[r as usize];
            }
            if cg {
                set_bit(&mut const_gates, g_idx);
            }
            code = &code[1 + len..];
            if header & PRODUCT != 0 {
                let l_len = code[0] as usize;
                let mut cl = false;
                for &r in &code[1..1 + l_len] {
                    cl ^= val[r as usize];
                }
                code = &code[1 + l_len..];
                let r_len = code[0] as usize;
                let mut cr = false;
                for &r in &code[1..1 + r_len] {
                    cr ^= val[r as usize];
                }
                code = &code[1 + r_len..];
                if cl {
                    set_bit(&mut const_left, p_idx);
                }
                if cr {
                    const_right.push((p_idx as u32, g_idx as u32));
                }
                p_idx += 1;
            }
            g_idx += 1;
        }
    }
    const_gates.shrink_to_fit();
    const_left.shrink_to_fit();
    const_right.shrink_to_fit();
    (const_gates, const_left, const_right)
}

/// Partition a self-contained `Block` (`imports.is_empty()`, `hidden_len == 0`) into
/// independent contiguous rebased `SubBlock`s with precomputed constant masks.
fn split_self_contained_block(b: &Block, min_sub_work: usize) -> Option<Vec<SubBlock>> {
    if b.hidden_len != 0 || !b.imports.is_empty() {
        return None;
    }
    let slot_count = b.slots.len();
    let der_count = b.derived.len();
    let base = 1 + slot_count;
    let work_len = b.work_len();
    if work_len == 0 {
        return None;
    }

    let range_in_one_region = |start: usize, count: usize| -> bool {
        if count == 0 {
            return true;
        }
        let end = start + count;
        (start >= 1 && end <= base) || (start >= base && end <= work_len)
    };

    struct GateInst {
        page_idx: usize,
        start_off: usize,
        end_off: usize,
        gate_off: usize,
        prod_off: usize,
        min_slot: u32,
        max_slot: u32,
        min_der: u32,
        max_der: u32,
    }
    struct DefInst {
        page_idx: usize,
        start_off: usize,
        end_off: usize,
        der_lo: u32,
        der_hi: u32,
        min_slot: u32,
        max_slot: u32,
        min_der: u32,
        max_der: u32,
    }

    let mut gate_insts = Vec::new();
    let mut g_off = 0usize;
    let mut p_off = 0usize;
    let mut can_split = true;

    let touch = |r: usize, min_s: &mut u32, max_s: &mut u32, min_d: &mut u32, max_d: &mut u32| {
        if r == 0 {
            return;
        }
        if r < base {
            let s = (r - 1) as u32;
            *min_s = (*min_s).min(s);
            *max_s = (*max_s).max(s);
        } else {
            let d = (r - base) as u32;
            *min_d = (*min_d).min(d);
            *max_d = (*max_d).max(d);
        }
    };

    for (page_idx, page) in b.gates.iter().enumerate() {
        let mut off = 0usize;
        while off < page.len() {
            let start_off = off;
            let (mut min_s, mut max_s) = (u32::MAX, 0u32);
            let (mut min_d, mut max_d) = (u32::MAX, 0u32);
            let cur_g = g_off;
            let cur_p = p_off;
            if page[off] == PRODUCT {
                let count = page[off + 1] as usize;
                let out = page[off + 3] as usize;
                let a = page[off + 4] as usize;
                let sum = page[off + 5] as usize;
                if count > 0 {
                    if out < 2
                        || out + count > base
                        || !range_in_one_region(a, count)
                        || !range_in_one_region(sum, count)
                    {
                        can_split = false;
                    }
                    touch(out - 1, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    touch(
                        out + count - 1,
                        &mut min_s,
                        &mut max_s,
                        &mut min_d,
                        &mut max_d,
                    );
                    touch(a, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    touch(
                        a + count - 1,
                        &mut min_s,
                        &mut max_s,
                        &mut min_d,
                        &mut max_d,
                    );
                    touch(sum, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    touch(
                        sum + count - 1,
                        &mut min_s,
                        &mut max_s,
                        &mut min_d,
                        &mut max_d,
                    );
                }
                g_off += count;
                p_off += count;
                off += 6;
            } else if page[off] & PRODUCT != 0 {
                touch(
                    (page[off] & !PRODUCT) as usize,
                    &mut min_s,
                    &mut max_s,
                    &mut min_d,
                    &mut max_d,
                );
                touch(
                    (page[off + 1] & !PRODUCT) as usize,
                    &mut min_s,
                    &mut max_s,
                    &mut min_d,
                    &mut max_d,
                );
                touch(
                    (page[off + 2] & !PRODUCT) as usize,
                    &mut min_s,
                    &mut max_s,
                    &mut min_d,
                    &mut max_d,
                );
                if page[off + 3] != u32::MAX {
                    touch(
                        page[off + 3] as usize,
                        &mut min_s,
                        &mut max_s,
                        &mut min_d,
                        &mut max_d,
                    );
                }
                g_off += 1;
                p_off += 1;
                off += 4;
            } else {
                touch(
                    page[off] as usize,
                    &mut min_s,
                    &mut max_s,
                    &mut min_d,
                    &mut max_d,
                );
                off += 1;
                let h0 = page[off];
                let len0 = (h0 & !PRODUCT) as usize;
                for &r in &page[off + 1..off + 1 + len0] {
                    touch(r as usize, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                }
                off += 1 + len0;
                if h0 & PRODUCT != 0 {
                    let len1 = page[off] as usize;
                    for &r in &page[off + 1..off + 1 + len1] {
                        touch(r as usize, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    }
                    off += 1 + len1;
                    let len2 = page[off] as usize;
                    for &r in &page[off + 1..off + 1 + len2] {
                        touch(r as usize, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    }
                    off += 1 + len2;
                    p_off += 1;
                }
                g_off += 1;
            }
            gate_insts.push(GateInst {
                page_idx,
                start_off,
                end_off: off,
                gate_off: cur_g,
                prod_off: cur_p,
                min_slot: min_s,
                max_slot: max_s,
                min_der: min_d,
                max_der: max_d,
            });
        }
    }

    let mut def_insts = Vec::new();
    let mut j = b.imports_start();
    for (page_idx, page) in b.definitions.iter().enumerate() {
        let mut off = 0usize;
        while off < page.len() {
            let start_off = off;
            let (mut min_s, mut max_s) = (u32::MAX, 0u32);
            let (mut min_d, mut max_d) = (u32::MAX, 0u32);
            let (der_lo, der_hi);
            if page[off] & RUN != 0 {
                let width = (page[off] & !RUN) as usize;
                let count = page[off + 1] as usize;
                let ends = &page[off + 2..off + 2 + width];
                der_lo = (j - count - base) as u32;
                der_hi = (j - 1 - base) as u32;
                min_d = min_d.min(der_lo);
                max_d = max_d.max(der_hi);
                for &last in ends {
                    let hi = last as usize + 1;
                    if hi < count || !range_in_one_region(hi - count, count) {
                        can_split = false;
                    } else if count > 0 {
                        touch(hi - count, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                        touch(hi - 1, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                    }
                }
                j -= count;
                off += 2 + width;
            } else {
                let width = page[off] as usize;
                der_lo = (j - 1 - base) as u32;
                der_hi = der_lo;
                min_d = min_d.min(der_lo);
                max_d = max_d.max(der_hi);
                for &r in &page[off + 1..off + 1 + width] {
                    touch(r as usize, &mut min_s, &mut max_s, &mut min_d, &mut max_d);
                }
                j -= 1;
                off += 1 + width;
            }
            def_insts.push(DefInst {
                page_idx,
                start_off,
                end_off: off,
                der_lo,
                der_hi,
                min_slot: min_s,
                max_slot: max_s,
                min_der: min_d,
                max_der: max_d,
            });
        }
    }
    debug_assert_eq!(j, base);

    // Fallback: single unsplit sub-block (still provides constant masks for deferral).
    let make_single = || {
        let cloned = Block {
            slots: 0..slot_count,
            derived: 0..der_count,
            gate: 0,
            product: 0,
            imports: Vec::new(),
            gates: b.gates.clone(),
            definitions: b.definitions.clone(),
            hidden_start: 0,
            hidden_len: 0,
            layered: Arc::from([]),
            // A copy for projection only: no forward evaluation reads its shape.
            shape: Default::default(),
        };
        let (const_gates, const_left, const_right) = build_const_masks(&cloned);
        vec![SubBlock {
            slot_range: 0..slot_count,
            gate_offset: 0,
            product_offset: 0,
            block: cloned,
            const_gates,
            const_left,
            const_right,
        }]
    };

    if !can_split || gate_insts.is_empty() {
        return Some(make_single());
    }

    // Step 1: Partition derived indices into maximal independent contiguous intervals.
    let mut der_reach: Vec<u32> = (0..der_count as u32).collect();
    for g in &gate_insts {
        if g.min_der <= g.max_der {
            let slot = &mut der_reach[g.min_der as usize];
            *slot = (*slot).max(g.max_der);
        }
    }
    for d in &def_insts {
        if d.min_der <= d.max_der {
            let slot = &mut der_reach[d.min_der as usize];
            *slot = (*slot).max(d.max_der);
        }
    }
    let mut der_ends: Vec<u32> = Vec::new();
    let mut cur_reach = 0u32;
    for (idx, &r) in der_reach.iter().enumerate() {
        cur_reach = cur_reach.max(r);
        if idx as u32 == cur_reach {
            der_ends.push(idx as u32);
        }
    }

    #[derive(Clone, Copy)]
    struct Comp {
        gi_lo: u32,
        gi_hi: u32,
        s_lo: u32,
        s_hi: u32,
        d_lo: u32,
        d_hi: u32,
    }
    impl Comp {
        fn has_gi(&self) -> bool {
            self.gi_lo <= self.gi_hi
        }
        fn has_slot(&self) -> bool {
            self.s_lo <= self.s_hi
        }
        fn has_der(&self) -> bool {
            self.d_lo <= self.d_hi
        }
        fn merge(&mut self, o: Comp) {
            if o.has_gi() {
                self.gi_lo = self.gi_lo.min(o.gi_lo);
                self.gi_hi = self.gi_hi.max(o.gi_hi);
            }
            if o.has_slot() {
                self.s_lo = self.s_lo.min(o.s_lo);
                self.s_hi = self.s_hi.max(o.s_hi);
            }
            if o.has_der() {
                self.d_lo = self.d_lo.min(o.d_lo);
                self.d_hi = self.d_hi.max(o.d_hi);
            }
        }
    }

    let mut comps: Vec<Comp> = Vec::with_capacity(der_ends.len() + 64);
    let mut prev_d = 0u32;
    for &end_d in &der_ends {
        comps.push(Comp {
            gi_lo: u32::MAX,
            gi_hi: 0,
            s_lo: u32::MAX,
            s_hi: 0,
            d_lo: prev_d,
            d_hi: end_d,
        });
        prev_d = end_d + 1;
    }
    for d in &def_insts {
        let c_idx = der_ends.partition_point(|&end| end < d.der_lo);
        if d.min_slot <= d.max_slot {
            comps[c_idx].s_lo = comps[c_idx].s_lo.min(d.min_slot);
            comps[c_idx].s_hi = comps[c_idx].s_hi.max(d.max_slot);
        }
    }
    for (gi, g) in gate_insts.iter().enumerate() {
        let gi = gi as u32;
        if g.min_der <= g.max_der {
            let c_idx = der_ends.partition_point(|&end| end < g.min_der);
            let c = &mut comps[c_idx];
            c.gi_lo = c.gi_lo.min(gi);
            c.gi_hi = c.gi_hi.max(gi);
            if g.min_slot <= g.max_slot {
                c.s_lo = c.s_lo.min(g.min_slot);
                c.s_hi = c.s_hi.max(g.max_slot);
            }
        } else {
            comps.push(Comp {
                gi_lo: gi,
                gi_hi: gi,
                s_lo: g.min_slot,
                s_hi: g.max_slot,
                d_lo: u32::MAX,
                d_hi: 0,
            });
        }
    }

    // Sort by primary construction order and monotonic-stack merge any overlap on gi, slot, or der.
    comps.sort_unstable_by_key(|c| (c.gi_lo, c.s_lo, c.d_lo));
    struct StackItem {
        comp: Comp,
        max_gi: u32,
        max_s: Option<u32>,
        max_d: Option<u32>,
    }
    let mut stack: Vec<StackItem> = Vec::with_capacity(comps.len());
    for mut cur in comps {
        while let Some(top) = stack.last() {
            let gi_overlap = cur.has_gi() && cur.gi_lo <= top.max_gi;
            let s_overlap = cur.has_slot() && top.max_s.is_some_and(|max_s| cur.s_lo <= max_s);
            let d_overlap = cur.has_der() && top.max_d.is_some_and(|max_d| cur.d_lo <= max_d);
            if gi_overlap || s_overlap || d_overlap {
                cur.merge(stack.pop().unwrap().comp);
            } else {
                break;
            }
        }
        let prev_max_gi = stack.last().map_or(0, |t| t.max_gi);
        let prev_max_s = stack.last().and_then(|t| t.max_s);
        let prev_max_d = stack.last().and_then(|t| t.max_d);
        let max_gi = if cur.has_gi() {
            prev_max_gi.max(cur.gi_hi)
        } else {
            prev_max_gi
        };
        let max_s = match (prev_max_s, cur.has_slot()) {
            (Some(p), true) => Some(p.max(cur.s_hi)),
            (None, true) => Some(cur.s_hi),
            (p, false) => p,
        };
        let max_d = match (prev_max_d, cur.has_der()) {
            (Some(p), true) => Some(p.max(cur.d_hi)),
            (None, true) => Some(cur.d_hi),
            (p, false) => p,
        };
        stack.push(StackItem {
            comp: cur,
            max_gi,
            max_s,
            max_d,
        });
    }

    // Coalesce tiny adjacent components (e.g. 32-gate zero-padding head) into their neighbor.
    let mut merged: Vec<Comp> = Vec::new();
    for item in stack {
        let c = item.comp;
        if let Some(last) = merged.last_mut() {
            let last_work = (if last.has_slot() {
                (last.s_hi - last.s_lo + 1) as usize
            } else {
                0
            }) + (if last.has_der() {
                (last.d_hi - last.d_lo + 1) as usize
            } else {
                0
            });
            let cur_work = (if c.has_slot() {
                (c.s_hi - c.s_lo + 1) as usize
            } else {
                0
            }) + (if c.has_der() {
                (c.d_hi - c.d_lo + 1) as usize
            } else {
                0
            });
            if last_work < min_sub_work || cur_work < min_sub_work || !last.has_gi() || !c.has_gi()
            {
                last.merge(c);
                continue;
            }
        }
        merged.push(c);
    }
    if merged.len() < 2 {
        return Some(make_single());
    }

    // Verify all gate instructions are covered contiguously with zero gaps/overlaps.
    let mut prev_gi_end = 0usize;
    for c in &merged {
        if !c.has_gi() || c.gi_lo as usize != prev_gi_end {
            return Some(make_single());
        }
        prev_gi_end = c.gi_hi as usize + 1;
    }
    if prev_gi_end != gate_insts.len() {
        return Some(make_single());
    }

    // Assign exact contiguous slot_range and der_range covering 0..slot_count and 0..der_count.
    let mut slot_ranges: Vec<Range<usize>> = Vec::with_capacity(merged.len());
    let mut der_ranges: Vec<Range<usize>> = Vec::with_capacity(merged.len());
    let mut s_cursor = 0usize;
    let mut d_cursor = 0usize;
    for (idx, c) in merged.iter().enumerate() {
        let s_end = if idx + 1 == merged.len() {
            slot_count
        } else if c.has_slot() {
            (c.s_hi as usize + 1).max(s_cursor)
        } else {
            s_cursor
        };
        let d_end = if idx + 1 == merged.len() {
            der_count
        } else if c.has_der() {
            (c.d_hi as usize + 1).max(d_cursor)
        } else {
            d_cursor
        };
        slot_ranges.push(s_cursor..s_end);
        der_ranges.push(d_cursor..d_end);
        s_cursor = s_end;
        d_cursor = d_end;
    }

    // Partition definition instructions by sub-block (preserving reverse topological order!).
    let mut sub_defs_words: Vec<Vec<u32>> = vec![Vec::new(); merged.len()];
    let mut sub_def_counts: Vec<usize> = vec![0; merged.len()];
    for d in &def_insts {
        let sub_idx = der_ranges.partition_point(|r| r.end <= d.der_lo as usize);
        let sr = &slot_ranges[sub_idx];
        let dr = &der_ranges[sub_idx];
        assert!((d.der_hi as usize) < dr.end);
        let sub_base = 1 + sr.len();
        let rebase = |reg: u32| -> u32 {
            if reg == 0 {
                0
            } else if (reg as usize) < base {
                let s = reg as usize - 1;
                debug_assert!(sr.contains(&s));
                (1 + (s - sr.start)) as u32
            } else {
                let idx = reg as usize - base;
                debug_assert!(dr.contains(&idx));
                (sub_base + (idx - dr.start)) as u32
            }
        };
        let src = &b.definitions[d.page_idx][d.start_off..d.end_off];
        let dst = &mut sub_defs_words[sub_idx];
        if src[0] & RUN != 0 {
            let count = src[1] as usize;
            dst.push(src[0]);
            dst.push(src[1]);
            for &last in &src[2..] {
                dst.push(rebase(last));
            }
            sub_def_counts[sub_idx] += count;
        } else {
            dst.push(src[0]);
            for &r in &src[1..] {
                dst.push(rebase(r));
            }
            sub_def_counts[sub_idx] += 1;
        }
    }

    // Rebase gate instructions and build each self-contained SubBlock + constant masks.
    let mut subs = Vec::with_capacity(merged.len());
    for (sub_idx, c) in merged.iter().enumerate() {
        let sr = slot_ranges[sub_idx].clone();
        let dr = der_ranges[sub_idx].clone();
        assert_eq!(sub_def_counts[sub_idx], dr.len());
        let sub_base = 1 + sr.len();
        let rebase = |reg: u32| -> u32 {
            if reg == 0 {
                0
            } else if (reg as usize) < base {
                let s = reg as usize - 1;
                debug_assert!(sr.contains(&s));
                (1 + (s - sr.start)) as u32
            } else {
                let idx = reg as usize - base;
                debug_assert!(dr.contains(&idx));
                (sub_base + (idx - dr.start)) as u32
            }
        };
        let first_inst = &gate_insts[c.gi_lo as usize];
        let gate_offset = first_inst.gate_off;
        let product_offset = first_inst.prod_off;
        let mut sub_gates = Vec::new();
        for g in &gate_insts[c.gi_lo as usize..=c.gi_hi as usize] {
            let src = &b.gates[g.page_idx][g.start_off..g.end_off];
            if src[0] == PRODUCT {
                sub_gates.extend_from_slice(&[
                    PRODUCT,
                    src[1],
                    src[2],
                    rebase(src[3]),
                    rebase(src[4]),
                    rebase(src[5]),
                ]);
            } else if src[0] & PRODUCT != 0 {
                sub_gates.extend_from_slice(&[
                    rebase(src[0] & !PRODUCT) | PRODUCT,
                    rebase(src[1] & !PRODUCT) | (src[1] & PRODUCT),
                    rebase(src[2] & !PRODUCT) | (src[2] & PRODUCT),
                    if src[3] == u32::MAX {
                        u32::MAX
                    } else {
                        rebase(src[3])
                    },
                ]);
            } else {
                sub_gates.push(rebase(src[0]));
                let mut pos = 1usize;
                let h0 = src[pos];
                let len0 = (h0 & !PRODUCT) as usize;
                sub_gates.push(h0);
                for &r in &src[pos + 1..pos + 1 + len0] {
                    sub_gates.push(rebase(r));
                }
                pos += 1 + len0;
                if h0 & PRODUCT != 0 {
                    let len1 = src[pos] as usize;
                    sub_gates.push(src[pos]);
                    for &r in &src[pos + 1..pos + 1 + len1] {
                        sub_gates.push(rebase(r));
                    }
                    pos += 1 + len1;
                    let len2 = src[pos] as usize;
                    sub_gates.push(src[pos]);
                    for &r in &src[pos + 1..pos + 1 + len2] {
                        sub_gates.push(rebase(r));
                    }
                }
            }
        }
        let gates_prog: super::Program = if sub_gates.is_empty() {
            Arc::from([])
        } else {
            Arc::from([Arc::from(sub_gates)])
        };
        let defs_words = std::mem::take(&mut sub_defs_words[sub_idx]);
        let defs_prog: super::Program = if defs_words.is_empty() {
            Arc::from([])
        } else {
            Arc::from([Arc::from(defs_words)])
        };
        let sub_block = Block {
            slots: 0..sr.len(),
            derived: 0..dr.len(),
            gate: 0,
            product: 0,
            imports: Vec::new(),
            gates: gates_prog,
            definitions: defs_prog,
            hidden_start: 0,
            hidden_len: 0,
            layered: Arc::from([]),
            // A copy for projection only: no forward evaluation reads its shape.
            shape: Default::default(),
        };
        let (const_gates, const_left, const_right) = build_const_masks(&sub_block);
        subs.push(SubBlock {
            slot_range: sr,
            gate_offset,
            product_offset,
            block: sub_block,
            const_gates,
            const_left,
            const_right,
        });
    }
    Some(subs)
}

impl Plan {
    pub(super) fn tail_split(&self) -> Option<&TailSplit> {
        self.tail_split
            .get_or_init(|| {
                let layout = self.alignment.as_ref()?;
                let last_idx = self.blocks.len().checked_sub(1)?;
                if layout.positions[last_idx].width != 1 {
                    return None;
                }
                let b = &self.blocks[last_idx];
                if b.hidden_len != 0 || !b.imports.is_empty() || b.work_len() < 4096 {
                    return None;
                }
                let inc = &self.incoming()[last_idx];
                if !inc.slots.is_empty() || !inc.derived.is_empty() {
                    return None;
                }
                let subs = split_self_contained_block(b, 4096)?;
                let mut lpt_order: Vec<usize> = (0..subs.len()).collect();
                lpt_order.sort_unstable_by_key(|&i| std::cmp::Reverse(subs[i].block.work_len()));
                Some(TailSplit {
                    block_idx: last_idx,
                    subs,
                    lpt_order,
                })
            })
            .as_ref()
    }

    pub(crate) fn aligned_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        self.layer_project(g, l, order, None)
    }

    /// Parallel & SIMD-accelerated aligned projection for ordinary circuits (`hidden == None`).
    /// When `defer_tail` is true and `order` is `Some`, defers evaluation of a self-contained
    /// large tail block (`blocks.last()`) to `ProjectedSlots::deferred_value`, computing only
    /// its constant contribution now so the 18+ MiB output slice is never allocated.
    pub(crate) fn aligned_project_fast(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
        defer_tail: bool,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let layout = self.alignment.as_ref()?;
        if !self.is_independent() || self.blocks.iter().any(|b| b.hidden_len != 0) {
            return self.aligned_project(g, l, order);
        }
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);

        // 1. Plan output buffer layout (ascending slot order) and optional deferred tail.
        let tail_split = self.tail_split();
        let split_block_idx = tail_split.map(|t| t.block_idx);
        let defer_tail_active = defer_tail && order.is_some() && tail_split.is_some();

        let mut offsets = vec![0usize; self.blocks.len()];
        let total_buf_len = if order.is_some() {
            let mut off = 0usize;
            for (i, b) in self.blocks.iter().enumerate() {
                if layout.positions[i].width == 1
                    && !(defer_tail_active && split_block_idx == Some(i))
                {
                    offsets[i] = off;
                    off += b.slots.len();
                }
            }
            off
        } else {
            for (i, b) in self.blocks.iter().enumerate() {
                offsets[i] = b.slots.start;
            }
            self.blocks.last().map_or(0, |b| b.slots.end)
        };

        let mut buffer = vec![F::ZERO; total_buf_len];
        // Split `buffer` into disjoint per-block (or per-subblock) mutable slices.
        // Ungrouped blocks & sub-blocks do NOT depend on `templates`, so they overlap with
        // template construction in Wave 1; grouped blocks run in Wave 2 right after.
        enum IndepTask<'b> {
            Block {
                block_idx: usize,
                out: &'b mut [F],
                work_len: usize,
            },
            Sub {
                block_idx: usize,
                sub_idx: usize,
                out: &'b mut [F],
                work_len: usize,
            },
        }
        impl IndepTask<'_> {
            fn work_len(&self) -> usize {
                match self {
                    Self::Block { work_len, .. } | Self::Sub { work_len, .. } => *work_len,
                }
            }
        }
        struct GroupedTask<'b> {
            block_idx: usize,
            out: Option<&'b mut [F]>,
            work_len: usize,
        }

        let mut indep_tasks: Vec<IndepTask<'_>> = Vec::with_capacity(self.blocks.len() + 32);
        let mut grouped_tasks: Vec<GroupedTask<'_>> = Vec::with_capacity(self.blocks.len());
        let mut remaining = buffer.as_mut_slice();
        for (i, b) in self.blocks.iter().enumerate() {
            let p = layout.positions[i];
            if p.width > 1 {
                let out = if order.is_none() {
                    let (slice, rest) = remaining.split_at_mut(b.slots.len());
                    remaining = rest;
                    Some(slice)
                } else {
                    None
                };
                let work_len = b.imports.len() + if order.is_none() { b.slots.len() } else { 0 };
                grouped_tasks.push(GroupedTask {
                    block_idx: i,
                    out,
                    work_len,
                });
                continue;
            }
            if defer_tail_active && split_block_idx == Some(i) {
                continue;
            }
            let (mut block_slice, rest) = remaining.split_at_mut(b.slots.len());
            remaining = rest;
            if split_block_idx == Some(i)
                && let Some(ts) = tail_split
                && ts.subs.len() > 1
            {
                for (sub_idx, sub) in ts.subs.iter().enumerate() {
                    let (sub_out, tail_slice) = block_slice.split_at_mut(sub.slot_range.len());
                    block_slice = tail_slice;
                    indep_tasks.push(IndepTask::Sub {
                        block_idx: i,
                        sub_idx,
                        out: sub_out,
                        work_len: sub.block.work_len(),
                    });
                }
                debug_assert!(block_slice.is_empty());
            } else {
                indep_tasks.push(IndepTask::Block {
                    block_idx: i,
                    out: block_slice,
                    work_len: b.work_len(),
                });
            }
        }
        debug_assert!(remaining.is_empty());
        // Longest Processing Time first for heterogeneous core load balance.
        indep_tasks.sort_unstable_by_key(|t| std::cmp::Reverse(t.work_len()));
        grouped_tasks.sort_unstable_by_key(|t| std::cmp::Reverse(t.work_len));

        // 2. Wave 1: Build shared group templates concurrently with independent blocks & deferred constants.
        let build_template = |&i: &usize| -> Template<3> {
            let b = &self.blocks[i];
            let p = layout.positions[i];
            let (gs, gl) = gates.split(p.width);
            let (ls, ll) = products.split(p.width);
            let scales = gs.into_iter().zip(ls).map(|(x, y)| [x, y, x * y]).collect();
            let mut work = vec![Components([F::ZERO; 3]); b.work_len()];
            b.evaluate_at(
                &mut work,
                &Table(&gl, g.1),
                &Table(&ll, l.1),
                p.gate / p.width,
                p.product / p.width,
            );
            b.propagate_components(&mut work);
            work.copy_within(b.imports_start().., 1 + b.slots.len());
            work.truncate(1 + b.slots.len() + b.imports.len());
            Template {
                components: work,
                scales,
                temporaries: Vec::new(),
            }
        };

        type TaskExport = Option<(usize, Box<[F]>)>;
        let run_indep = |task: IndepTask<'_>| -> (F, TaskExport) {
            match task {
                IndepTask::Block { block_idx, out, .. } => {
                    let b = &self.blocks[block_idx];
                    let p = layout.positions[block_idx];
                    with_tls_work(b.work_len(), |work| {
                        b.evaluate_at_f(work, &gates, &products, p.gate, p.product);
                        b.propagate_f(work);
                        out.copy_from_slice(&work[1..1 + b.slots.len()]);
                        let export = if b.imports.is_empty() {
                            None
                        } else {
                            Some((
                                block_idx,
                                Box::<[F]>::from(&work[b.imports_start()..b.work_len()]),
                            ))
                        };
                        (work[0], export)
                    })
                }
                IndepTask::Sub {
                    block_idx,
                    sub_idx,
                    out,
                    ..
                } => {
                    let p = layout.positions[block_idx];
                    let sub = &tail_split.unwrap().subs[sub_idx];
                    with_tls_work(sub.block.work_len(), |work| {
                        sub.block.evaluate_at_f(
                            work,
                            &gates,
                            &products,
                            p.gate + sub.gate_offset,
                            p.product + sub.product_offset,
                        );
                        sub.block.propagate_f(work);
                        out.copy_from_slice(&work[1..1 + sub.slot_range.len()]);
                        (work[0], None)
                    })
                }
            }
        };

        let eval_deferred_const = || -> F {
            if !defer_tail_active {
                return F::ZERO;
            }
            let ts = tail_split.unwrap();
            let p = layout.positions[ts.block_idx];
            #[cfg(feature = "multicore")]
            if ts.subs.len() > 1 && crate::multicore::current_num_threads() > 1 {
                use crate::multicore::prelude::*;
                return ts
                    .subs
                    .par_iter()
                    .map(|sub| eval_sub_constant(sub, &gates, &products, p.gate, p.product))
                    .reduce(|| F::ZERO, |a, b| a + b);
            }
            ts.subs.iter().fold(F::ZERO, |acc, sub| {
                acc + eval_sub_constant(sub, &gates, &products, p.gate, p.product)
            })
        };

        #[cfg(feature = "multicore")]
        let (templates, (indep_results, deferred_const)) =
            if crate::multicore::current_num_threads() > 1 {
                use crate::multicore::prelude::*;
                crate::multicore::join(
                    || {
                        if layout.groups.len() > 1 {
                            layout
                                .groups
                                .par_iter()
                                .map(build_template)
                                .collect::<Vec<_>>()
                        } else {
                            layout.groups.iter().map(build_template).collect::<Vec<_>>()
                        }
                    },
                    || {
                        crate::multicore::join(
                            || {
                                indep_tasks
                                    .into_par_iter()
                                    .with_min_len(1)
                                    .map(run_indep)
                                    .collect::<Vec<_>>()
                            },
                            eval_deferred_const,
                        )
                    },
                )
            } else {
                (
                    layout.groups.iter().map(build_template).collect::<Vec<_>>(),
                    (
                        indep_tasks.into_iter().map(run_indep).collect::<Vec<_>>(),
                        eval_deferred_const(),
                    ),
                )
            };
        #[cfg(not(feature = "multicore"))]
        let (templates, (indep_results, deferred_const)) = (
            layout.groups.iter().map(build_template).collect::<Vec<_>>(),
            (
                indep_tasks.into_iter().map(run_indep).collect::<Vec<_>>(),
                eval_deferred_const(),
            ),
        );

        // 3. Wave 2: Combine grouped blocks from finished templates.
        let run_grouped = |task: GroupedTask<'_>| -> (F, TaskExport) {
            let block_idx = task.block_idx;
            let b = &self.blocks[block_idx];
            let p = layout.positions[block_idx];
            let t = &templates[p.group];
            let factors = t.scales[p.lane];
            let mut c0 = [F::ZERO; 1];
            combine_components(&t.components[0..1], factors, &mut c0);
            let n = b.slots.len();
            if let Some(slot_out) = task.out {
                combine_components(&t.components[1..1 + n], factors, slot_out);
            }
            let export = if b.imports.is_empty() {
                None
            } else {
                let imp_len = b.imports.len();
                let mut imp_out = vec![F::ZERO; imp_len];
                combine_components(&t.components[1 + n..1 + n + imp_len], factors, &mut imp_out);
                Some((block_idx, imp_out.into_boxed_slice()))
            };
            (c0[0], export)
        };
        #[cfg(feature = "multicore")]
        let grouped_results: Vec<(F, TaskExport)> =
            if !grouped_tasks.is_empty() && crate::multicore::current_num_threads() > 1 {
                use crate::multicore::prelude::*;
                grouped_tasks
                    .into_par_iter()
                    .with_min_len(1)
                    .map(run_grouped)
                    .collect()
            } else {
                grouped_tasks.into_iter().map(run_grouped).collect()
            };
        #[cfg(not(feature = "multicore"))]
        let grouped_results: Vec<(F, TaskExport)> =
            grouped_tasks.into_iter().map(run_grouped).collect();

        let mut constant = deferred_const;
        let mut exports: Vec<Box<[F]>> = vec![Box::default(); self.blocks.len()];
        for (c, exp) in indep_results.into_iter().chain(grouped_results) {
            constant += c;
            if let Some((idx, slice)) = exp {
                exports[idx] = slice;
            }
        }

        // 4. Gather incoming slot updates into `buffer` (for ungrouped/dense) and `updates` (for grouped).
        let incoming = self.incoming();
        #[cfg(feature = "multicore")]
        let updates: Vec<(usize, Vec<(usize, F)>)> = if order.is_some() {
            if crate::multicore::current_num_threads() > 1 && incoming.len() >= 16 {
                use crate::multicore::prelude::*;
                incoming
                    .par_iter()
                    .enumerate()
                    .filter_map(|(owner, inc)| {
                        if inc.slots.is_empty() || layout.positions[owner].width <= 1 {
                            return None;
                        }
                        let block_updates: Vec<(usize, F)> = inc
                            .slots
                            .iter()
                            .map(|u| (u.register, exports[u.source][u.index]))
                            .collect();
                        Some((owner, block_updates))
                    })
                    .collect()
            } else {
                incoming
                    .iter()
                    .enumerate()
                    .filter_map(|(owner, inc)| {
                        if inc.slots.is_empty() || layout.positions[owner].width <= 1 {
                            return None;
                        }
                        let block_updates: Vec<(usize, F)> = inc
                            .slots
                            .iter()
                            .map(|u| (u.register, exports[u.source][u.index]))
                            .collect();
                        Some((owner, block_updates))
                    })
                    .collect()
            }
        } else {
            Vec::new()
        };
        #[cfg(not(feature = "multicore"))]
        let updates: Vec<(usize, Vec<(usize, F)>)> = if order.is_some() {
            incoming
                .iter()
                .enumerate()
                .filter_map(|(owner, inc)| {
                    if inc.slots.is_empty() || layout.positions[owner].width <= 1 {
                        return None;
                    }
                    let block_updates: Vec<(usize, F)> = inc
                        .slots
                        .iter()
                        .map(|u| (u.register, exports[u.source][u.index]))
                        .collect();
                    Some((owner, block_updates))
                })
                .collect()
        } else {
            Vec::new()
        };
        for (owner, inc) in incoming.iter().enumerate() {
            if inc.slots.is_empty() || (order.is_some() && layout.positions[owner].width > 1) {
                continue;
            }
            let start = offsets[owner];
            let out = &mut buffer[start..start + self.blocks[owner].slots.len()];
            for u in &inc.slots {
                out[u.register - 1] += exports[u.source][u.index];
            }
        }

        let deferred = defer_tail_active.then(|| DeferredTail {
            block_idx: split_block_idx.unwrap(),
            gate_lo: g.0.to_vec(),
            gate_hi: g.1.to_vec(),
            prod_lo: l.0.to_vec(),
            prod_hi: l.1.to_vec(),
        });

        Some((
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared: order.map(|_| slots::Shared {
                    templates: Templates::Ordinary(templates),
                    updates,
                    #[cfg(test)]
                    storage: tests::StoragePaths::default(),
                }),
                deferred,
            },
            constant,
        ))
    }

    /// Zero-copy fused prover projection: evaluates aligned templates, ungrouped blocks,
    /// tail sub-blocks, and incoming updates directly into column-major `rows_vecs` scaled
    /// by `inverse`, eliminating intermediate `buffer`, `into_dense_scaled`, `SlotOrder::reorder`,
    /// and `copy_run` allocations and passes.
    #[cfg(feature = "experimental-circuit")]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn aligned_project_into_rows(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        inverse: F,
        placement: &crate::circuit::relation::SeparatedBinary,
        columns: Range<usize>,
        row_log: usize,
    ) -> Option<(Vec<Vec<F>>, F)> {
        let layout = self.alignment.as_ref()?;
        let order = placement.order.as_ref()?;
        if !self.is_independent() || self.blocks.iter().any(|b| b.hidden_len != 0) {
            return None;
        }
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);
        let rows = 1usize << row_log;
        let row_mask = rows - 1;
        let first_bit = columns.start * rows;
        let num_cols = columns.len();

        // 1. Allocate output column buffers in parallel so page faults scale across cores.
        #[cfg(feature = "multicore")]
        let mut rows_vecs: Vec<Vec<F>> = if crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            (0..num_cols)
                .into_par_iter()
                .map(|_| vec![F::ZERO; rows])
                .collect()
        } else {
            (0..num_cols).map(|_| vec![F::ZERO; rows]).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let mut rows_vecs: Vec<Vec<F>> = (0..num_cols).map(|_| vec![F::ZERO; rows]).collect();

        // 2. Plan disjoint packed-address runs for every independent task and grouped chunk.
        let tail_split = self.tail_split();
        let split_block_idx = tail_split.map(|t| t.block_idx);

        enum RowTaskMeta {
            Block {
                block_idx: usize,
                work_len: usize,
            },
            Sub {
                block_idx: usize,
                sub_idx: usize,
                work_len: usize,
            },
            GroupChunk {
                group_idx: usize,
                slot_range: Range<usize>,
                width: usize,
            },
        }

        let mut task_metas: Vec<RowTaskMeta> = Vec::with_capacity(self.blocks.len() + 128);
        let mut task_runs: Vec<Vec<(usize, usize)>> = Vec::with_capacity(self.blocks.len() + 128);

        // Grouped chunks (all grouped slots occupy contiguous reordered prefixes per group).
        for (group_idx, &rep_id) in layout.groups.iter().enumerate() {
            let b = &self.blocks[rep_id];
            let p = layout.positions[rep_id];
            let width = p.width;
            let n = b.slots.len();
            if n == 0 {
                continue;
            }
            let first_reordered = order.index(b.slots.start) - p.lane;
            let chunk_slots = (16_384 / width).max(64);
            let mut s_lo = 0usize;
            while s_lo < n {
                let s_hi = (s_lo + chunk_slots).min(n);
                let runs: Vec<(usize, usize)> = placement
                    .reordered_address_runs(
                        first_reordered + s_lo * width..first_reordered + s_hi * width,
                    )
                    .collect();
                task_metas.push(RowTaskMeta::GroupChunk {
                    group_idx,
                    slot_range: s_lo..s_hi,
                    width,
                });
                task_runs.push(runs);
                s_lo = s_hi;
            }
        }

        // Ungrouped blocks and split tail sub-blocks.
        for (i, b) in self.blocks.iter().enumerate() {
            if layout.positions[i].width > 1 {
                continue;
            }
            if b.slots.is_empty() {
                task_metas.push(RowTaskMeta::Block {
                    block_idx: i,
                    work_len: b.work_len(),
                });
                task_runs.push(Vec::new());
                continue;
            }
            let r_base = order.index(b.slots.start);
            if split_block_idx == Some(i)
                && let Some(ts) = tail_split
                && ts.subs.len() > 1
            {
                for (sub_idx, sub) in ts.subs.iter().enumerate() {
                    let runs: Vec<(usize, usize)> = placement
                        .reordered_address_runs(
                            r_base + sub.slot_range.start..r_base + sub.slot_range.end,
                        )
                        .collect();
                    task_metas.push(RowTaskMeta::Sub {
                        block_idx: i,
                        sub_idx,
                        work_len: sub.block.work_len(),
                    });
                    task_runs.push(runs);
                }
            } else {
                let runs: Vec<(usize, usize)> = placement
                    .reordered_address_runs(r_base..r_base + b.slots.len())
                    .collect();
                task_metas.push(RowTaskMeta::Block {
                    block_idx: i,
                    work_len: b.work_len(),
                });
                task_runs.push(runs);
            }
        }

        // Safely split `rows_vecs` into disjoint per-task `&mut [F]` slices.
        let task_slices = split_rows_for_runs(&mut rows_vecs, first_bit, row_log, &task_runs);

        enum IndepRowTask<'b> {
            Block {
                block_idx: usize,
                dst: Vec<&'b mut [F]>,
                work_len: usize,
            },
            Sub {
                block_idx: usize,
                sub_idx: usize,
                dst: Vec<&'b mut [F]>,
                work_len: usize,
            },
        }
        impl IndepRowTask<'_> {
            fn work_len(&self) -> usize {
                match self {
                    Self::Block { work_len, .. } | Self::Sub { work_len, .. } => *work_len,
                }
            }
        }
        struct GroupChunkTask<'b> {
            group_idx: usize,
            slot_range: Range<usize>,
            width: usize,
            dst: Vec<&'b mut [F]>,
        }

        let mut indep_tasks = Vec::new();
        let mut group_chunks = Vec::new();
        for (meta, dst) in task_metas.into_iter().zip(task_slices) {
            match meta {
                RowTaskMeta::Block {
                    block_idx,
                    work_len,
                } => indep_tasks.push(IndepRowTask::Block {
                    block_idx,
                    dst,
                    work_len,
                }),
                RowTaskMeta::Sub {
                    block_idx,
                    sub_idx,
                    work_len,
                } => indep_tasks.push(IndepRowTask::Sub {
                    block_idx,
                    sub_idx,
                    dst,
                    work_len,
                }),
                RowTaskMeta::GroupChunk {
                    group_idx,
                    slot_range,
                    width,
                } => group_chunks.push(GroupChunkTask {
                    group_idx,
                    slot_range,
                    width,
                    dst,
                }),
            }
        }
        indep_tasks.sort_unstable_by_key(|t| std::cmp::Reverse(t.work_len()));

        // 3. Wave 1: Build templates (with scales pre-multiplied by `inverse`) concurrently
        //    with all ungrouped blocks & tail sub-blocks writing directly into `rows_vecs`.
        struct ScaledTemplate {
            components: Vec<Components<3>>,
            scales: Vec<[F; 3]>,
            // Transposed lane scales for contiguous SIMD writes across all `width` lanes.
            s0: Vec<F>,
            s1: Vec<F>,
            s2: Vec<F>,
        }

        let build_template = |&i: &usize| -> ScaledTemplate {
            let b = &self.blocks[i];
            let p = layout.positions[i];
            let (gs, gl) = gates.split(p.width);
            let (ls, ll) = products.split(p.width);
            let mut scales = Vec::with_capacity(p.width);
            let mut s0 = Vec::with_capacity(p.width);
            let mut s1 = Vec::with_capacity(p.width);
            let mut s2 = Vec::with_capacity(p.width);
            for (x, y) in gs.into_iter().zip(ls) {
                let a = x * inverse;
                let b_s = y * inverse;
                let c = (x * y) * inverse;
                scales.push([a, b_s, c]);
                s0.push(a);
                s1.push(b_s);
                s2.push(c);
            }
            let mut work = vec![Components([F::ZERO; 3]); b.work_len()];
            b.evaluate_at(
                &mut work,
                &Table(&gl, g.1),
                &Table(&ll, l.1),
                p.gate / p.width,
                p.product / p.width,
            );
            b.propagate_components(&mut work);
            work.copy_within(b.imports_start().., 1 + b.slots.len());
            work.truncate(1 + b.slots.len() + b.imports.len());
            ScaledTemplate {
                components: work,
                scales,
                s0,
                s1,
                s2,
            }
        };

        let scale_slice = |slice: &mut [F]| {
            if inverse == F::ONE || slice.is_empty() {
                return;
            }
            if crate::binary_field::opt_f_enabled() {
                crate::binary_field::mul_scalar_in_place(slice, inverse);
            } else {
                for v in slice {
                    *v *= inverse;
                }
            }
        };
        let copy_to_slices = |src: &[F], dst: &mut [&mut [F]]| {
            let mut off = 0usize;
            for slice in dst.iter_mut() {
                let n = slice.len();
                slice.copy_from_slice(&src[off..off + n]);
                off += n;
            }
            debug_assert_eq!(off, src.len());
        };

        type RowExport = Option<(usize, Box<[F]>)>;
        let run_indep = |task: IndepRowTask<'_>| -> (F, RowExport) {
            match task {
                IndepRowTask::Block {
                    block_idx, mut dst, ..
                } => {
                    let b = &self.blocks[block_idx];
                    let p = layout.positions[block_idx];
                    with_tls_work(b.work_len(), |work| {
                        b.evaluate_at_f(work, &gates, &products, p.gate, p.product);
                        b.propagate_f(work);
                        let n = b.slots.len();
                        scale_slice(&mut work[1..1 + n]);
                        copy_to_slices(&work[1..1 + n], &mut dst);
                        let export = if b.imports.is_empty() {
                            None
                        } else {
                            let imp_start = b.imports_start();
                            let imp_end = b.work_len();
                            scale_slice(&mut work[imp_start..imp_end]);
                            Some((block_idx, Box::<[F]>::from(&work[imp_start..imp_end])))
                        };
                        (work[0] * inverse, export)
                    })
                }
                IndepRowTask::Sub {
                    block_idx,
                    sub_idx,
                    mut dst,
                    ..
                } => {
                    let p = layout.positions[block_idx];
                    let sub = &tail_split.unwrap().subs[sub_idx];
                    with_tls_work(sub.block.work_len(), |work| {
                        sub.block.evaluate_at_f(
                            work,
                            &gates,
                            &products,
                            p.gate + sub.gate_offset,
                            p.product + sub.product_offset,
                        );
                        sub.block.propagate_f(work);
                        let n = sub.slot_range.len();
                        scale_slice(&mut work[1..1 + n]);
                        copy_to_slices(&work[1..1 + n], &mut dst);
                        (work[0] * inverse, None)
                    })
                }
            }
        };

        #[cfg(feature = "multicore")]
        let (templates, indep_results) = if crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            use std::sync::atomic::{AtomicUsize, Ordering};
            crate::multicore::join(
                || {
                    if layout.groups.len() > 1 {
                        layout
                            .groups
                            .par_iter()
                            .map(build_template)
                            .collect::<Vec<_>>()
                    } else {
                        layout.groups.iter().map(build_template).collect::<Vec<_>>()
                    }
                },
                || {
                    let n = indep_tasks.len();
                    if n == 0 {
                        return Vec::new();
                    }
                    let next = AtomicUsize::new(0);
                    let slots: Vec<std::sync::Mutex<Option<IndepRowTask<'_>>>> = indep_tasks
                        .into_iter()
                        .map(|t| std::sync::Mutex::new(Some(t)))
                        .collect();
                    let workers = crate::multicore::current_num_threads().min(n);
                    (0..workers)
                        .into_par_iter()
                        .map(|_| {
                            let mut local = Vec::new();
                            loop {
                                let k = next.fetch_add(1, Ordering::Relaxed);
                                if k >= n {
                                    break;
                                }
                                let task = slots[k].lock().unwrap().take().unwrap();
                                local.push(run_indep(task));
                            }
                            local
                        })
                        .flatten()
                        .collect::<Vec<_>>()
                },
            )
        } else {
            (
                layout.groups.iter().map(build_template).collect::<Vec<_>>(),
                indep_tasks.into_iter().map(run_indep).collect::<Vec<_>>(),
            )
        };
        #[cfg(not(feature = "multicore"))]
        let (templates, indep_results) = (
            layout.groups.iter().map(build_template).collect::<Vec<_>>(),
            indep_tasks.into_iter().map(run_indep).collect::<Vec<_>>(),
        );

        // 4. Wave 2: Materialize grouped slots directly into `rows_vecs` + grouped exports.
        let run_group_chunk = |mut chunk: GroupChunkTask<'_>| {
            let t = &templates[chunk.group_idx];
            let width = chunk.width;
            let s0 = &t.s0;
            let s1 = &t.s1;
            let s2 = &t.s2;
            let use_simd = crate::binary_field::opt_f_enabled();
            let mut cur_s = 0usize;
            let mut cur_off = 0usize;
            let mut scratch = Vec::new();
            let fill_row = |dst: &mut [F], [c0, c1, c2]: [F; 3]| {
                if use_simd {
                    crate::binary_field::mul_scalar_into(s0, dst, c0);
                    crate::binary_field::mul_add_scalar_in_place(dst, s1, c1);
                    crate::binary_field::mul_add_scalar_in_place(dst, s2, c2);
                } else {
                    for l in 0..width {
                        dst[l] = s0[l] * c0 + s1[l] * c1 + s2[l] * c2;
                    }
                }
            };
            for j in chunk.slot_range {
                let comp = t.components[1 + j].0;
                while cur_s < chunk.dst.len() && cur_off == chunk.dst[cur_s].len() {
                    cur_s += 1;
                    cur_off = 0;
                }
                if cur_s < chunk.dst.len() && chunk.dst[cur_s].len() - cur_off >= width {
                    fill_row(&mut chunk.dst[cur_s][cur_off..cur_off + width], comp);
                    cur_off += width;
                } else {
                    if scratch.len() < width {
                        scratch.resize(width, F::ZERO);
                    }
                    fill_row(&mut scratch[..width], comp);
                    let mut rem = &scratch[..width];
                    while !rem.is_empty() {
                        let avail = chunk.dst[cur_s].len() - cur_off;
                        let take = rem.len().min(avail);
                        chunk.dst[cur_s][cur_off..cur_off + take].copy_from_slice(&rem[..take]);
                        rem = &rem[take..];
                        cur_off += take;
                        if cur_off == chunk.dst[cur_s].len() {
                            cur_s += 1;
                            cur_off = 0;
                        }
                    }
                }
            }
        };

        let grouped_block_ids: Vec<usize> = (0..self.blocks.len())
            .filter(|&i| layout.positions[i].width > 1)
            .collect();
        let run_grouped_meta = |&block_idx: &usize| -> (F, RowExport) {
            let b = &self.blocks[block_idx];
            let p = layout.positions[block_idx];
            let t = &templates[p.group];
            let factors = t.scales[p.lane];
            let mut c0 = [F::ZERO; 1];
            combine_components(&t.components[0..1], factors, &mut c0);
            let n = b.slots.len();
            let export = if b.imports.is_empty() {
                None
            } else {
                let imp_len = b.imports.len();
                let mut imp_out = vec![F::ZERO; imp_len];
                combine_components(&t.components[1 + n..1 + n + imp_len], factors, &mut imp_out);
                Some((block_idx, imp_out.into_boxed_slice()))
            };
            (c0[0], export)
        };

        #[cfg(feature = "multicore")]
        let grouped_results: Vec<(F, RowExport)> = if crate::multicore::current_num_threads() > 1 {
            use crate::multicore::prelude::*;
            let (_, g_res) = crate::multicore::join(
                || group_chunks.into_par_iter().for_each(run_group_chunk),
                || {
                    grouped_block_ids
                        .par_iter()
                        .map(run_grouped_meta)
                        .collect::<Vec<_>>()
                },
            );
            g_res
        } else {
            for chunk in group_chunks {
                run_group_chunk(chunk);
            }
            grouped_block_ids.iter().map(run_grouped_meta).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let grouped_results: Vec<(F, RowExport)> = {
            for chunk in group_chunks {
                run_group_chunk(chunk);
            }
            grouped_block_ids.iter().map(run_grouped_meta).collect()
        };

        let mut constant = F::ZERO;
        let mut exports: Vec<Box<[F]>> = vec![Box::default(); self.blocks.len()];
        for (c, exp) in indep_results.into_iter().chain(grouped_results) {
            constant += c;
            if let Some((idx, slice)) = exp {
                exports[idx] = slice;
            }
        }

        // 5. Wave 3: Add incoming slot updates into `rows_vecs` in parallel per column.
        let incoming = self.incoming();
        let owner_updates = |(owner, inc): (usize, &super::Incoming)| -> Vec<(usize, F)> {
            if inc.slots.is_empty() {
                return Vec::new();
            }
            let width = layout.positions[owner].width;
            let mut out = Vec::with_capacity(inc.slots.len());
            if width > 1 {
                let first = placement.address(self.blocks[owner].slots.start);
                for u in &inc.slots {
                    out.push((first + (u.register - 1) * width, exports[u.source][u.index]));
                }
            } else {
                let r_base = order.index(self.blocks[owner].slots.start);
                for u in &inc.slots {
                    let bit = placement.address_of_reordered(r_base + u.register - 1);
                    out.push((bit, exports[u.source][u.index]));
                }
            }
            out
        };

        #[cfg(feature = "multicore")]
        let per_owner: Vec<Vec<(usize, F)>> =
            if crate::multicore::current_num_threads() > 1 && incoming.len() >= 16 {
                use crate::multicore::prelude::*;
                incoming
                    .par_iter()
                    .enumerate()
                    .map(owner_updates)
                    .filter(|v| !v.is_empty())
                    .collect()
            } else {
                incoming
                    .iter()
                    .enumerate()
                    .map(owner_updates)
                    .filter(|v| !v.is_empty())
                    .collect()
            };
        #[cfg(not(feature = "multicore"))]
        let per_owner: Vec<Vec<(usize, F)>> = incoming
            .iter()
            .enumerate()
            .map(owner_updates)
            .filter(|v| !v.is_empty())
            .collect();

        if !per_owner.is_empty() {
            let mut by_col: Vec<Vec<(usize, F)>> = vec![Vec::new(); num_cols];
            for batch in per_owner {
                for (bit, w) in batch {
                    let rel = bit - first_bit;
                    by_col[rel >> row_log].push((rel & row_mask, w));
                }
            }
            #[cfg(feature = "multicore")]
            if crate::multicore::current_num_threads() > 1 {
                use crate::multicore::prelude::*;
                rows_vecs
                    .par_iter_mut()
                    .zip(&by_col)
                    .for_each(|(col_rows, updates)| {
                        for &(row, w) in updates {
                            col_rows[row] += w;
                        }
                    });
            } else {
                for (col_rows, updates) in rows_vecs.iter_mut().zip(&by_col) {
                    for &(row, w) in updates {
                        col_rows[row] += w;
                    }
                }
            }
            #[cfg(not(feature = "multicore"))]
            for (col_rows, updates) in rows_vecs.iter_mut().zip(&by_col) {
                for &(row, w) in updates {
                    col_rows[row] += w;
                }
            }
        }

        Some((rows_vecs, constant))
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
            Some(hidden) => self.project_with(
                g,
                l,
                order.is_some(),
                Some(Temporaries::Factors(hidden)),
                Templates::Layered,
            ),
        }
    }

    /// The weight that the gates give each temporary product, in the order of
    /// their sumcheck.
    pub(crate) fn temporary_weights(&self, g: (&[F], &[F]), l: (&[F], &[F])) -> Option<Vec<F>> {
        let mut weights = vec![F::ZERO; self.temporaries];
        let record = Some(Temporaries::Record(&mut weights));
        self.project_with(g, l, true, record, Templates::Ordinary)?;
        Some(weights)
    }

    fn project_with<const N: usize>(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        shared: bool,
        temporaries: Option<Temporaries<'_>>,
        store: fn(Vec<Template<N>>) -> Templates,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);
        let (hidden, mut record) = match temporaries {
            Some(Temporaries::Factors(hidden)) => (Some(hidden), None),
            Some(Temporaries::Record(weights)) => (None, Some(weights)),
            None => (None, None),
        };
        let recording = record.is_some();
        let templates: Vec<_> = layout
            .groups
            .clone()
            .into_par_iter()
            .map(|i| {
                let b = &self.blocks[i];
                let p = layout.positions[i];
                let (gs, gl) = gates.split(p.width);
                let (ls, ll) = products.split(p.width);
                let (hs, hl) = if b.hidden_len > 0 && !recording {
                    let (lo, hi, _, _) = hidden?;
                    Table(lo, hi).split(p.width)
                } else {
                    (vec![], vec![])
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
                // Gates seed x, y and x*y. A single layer of products adds
                // z and its products with each of those three scales.
                let mut work = vec![Components([F::ZERO; N]); b.work_len()];
                b.evaluate_at(
                    &mut work,
                    &Table(&gl, g.1),
                    &Table(&ll, l.1),
                    p.gate / p.width,
                    p.product / p.width,
                );
                let mut temporaries = Vec::new();
                if b.hidden_len == 0 {
                    b.propagate(&mut work);
                } else if recording {
                    // From the last product to the first.
                    b.layer_propagate(&mut work, |_, w| {
                        temporaries.push(w);
                        [Components([F::ZERO; N]); 2]
                    });
                    temporaries.reverse();
                } else {
                    let (_, hi, left, right) = hidden?;
                    b.layer_propagate(&mut work, |k, w| {
                        let q = Table(&hl, hi).at(p.hidden / p.width + k);
                        let mut a = [F::ZERO; N];
                        let mut b = [F::ZERO; N];
                        a[3] = q * left;
                        let scale = q * right;
                        for (out, &term) in b[4..].iter_mut().zip(&w.0[..3]) {
                            *out = term * scale;
                        }
                        [Components(a), Components(b)]
                    });
                }
                work.copy_within(b.imports_start().., 1 + b.slots.len());
                work.truncate(1 + b.slots.len() + b.imports.len());
                Some(Template {
                    components: work,
                    scales,
                    temporaries,
                })
            })
            .collect::<Option<_>>()?;
        if let Some(weights) = &mut record {
            for (&i, t) in layout.groups.iter().zip(&templates) {
                let lanes = weights[layout.positions[i].hidden..].chunks_mut(t.scales.len());
                let lanes: Vec<_> = lanes.zip(&t.temporaries).collect();
                lanes.into_par_iter().for_each(|(lanes, terms)| {
                    for (weight, scales) in lanes.iter_mut().zip(&t.scales) {
                        *weight = terms.scaled(scales);
                    }
                });
            }
        }

        // The schedule covers circuits without temporary products only.
        #[cfg(feature = "parallel-projection")]
        if let Some(schedule) = &layout.parallel
            && hidden.is_none()
            && !recording
            && crate::multicore::current_num_threads() > 1
        {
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
                        if let Some(weights) = &mut record {
                            b.layer_propagate(work, |k, w| {
                                weights[p.hidden + k] = w;
                                [F::ZERO; 2]
                            });
                        } else {
                            let (lo, hi, left, right) = hidden?;
                            b.layer_propagate(work, |k, w| {
                                let q = Table(lo, hi).at(p.hidden + k);
                                [q * left, q * right * w]
                            });
                        }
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
            let combine = |j: usize| t.components[j].scaled(&t.scales[p.lane]);
            constant += combine(0);
            if shared {
                if !pending[i].is_empty() && !recording {
                    updates.push((i, std::mem::take(&mut pending[i])));
                }
            } else {
                buffer.resize(start + n, F::ZERO);
                let output = &mut buffer[start..];
                for (j, w) in output.iter_mut().enumerate() {
                    *w = combine(j + 1)
                }
                for (register, weight) in std::mem::take(&mut pending[i]) {
                    output[register - 1] += weight;
                }
            }
            // Consecutive imports often all come from the preceding block.
            // Extend by the whole run so its buffer can grow in one allocation.
            let mut first = 1 + n;
            for run in b.imports.chunk_by(|a, b| a.0 == b.0) {
                pending[run[0].0].extend(
                    run.iter()
                        .enumerate()
                        .map(|(j, &(_, r))| (r, combine(first + j))),
                );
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
                deferred: None,
            },
            constant,
        ))
    }
}

impl super::Block {
    fn layer_propagate<C: super::execute::Coefficient>(
        &self,
        work: &mut [C],
        mut weights: impl FnMut(usize, C) -> [C; 2],
    ) {
        let mut code = &*self.layered;
        let mut cursor = self.hidden_len;
        for j in (1 + self.slots.len()..self.imports_start()).rev() {
            let w = work[j];
            let nonlinear = code[0] & super::PRODUCT != 0;
            let mut send = |v: C| {
                let n = (code[0] & !super::PRODUCT) as usize;
                for &idx in &code[1..1 + n] {
                    work[idx as usize] += v;
                }
                code = &code[1 + n..];
            };
            send(w);
            if nonlinear {
                cursor -= 1;
                for v in weights(cursor, w) {
                    send(v);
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
        let low: usize = 64;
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

    #[test]
    fn tail_split_and_aligned_fast_match_serial_and_direct_walk() {
        // Grouped mixing blocks followed by a large self-contained tail block
        // containing 4 disjoint mixing components + a small constant-padding head.
        let mut b = BinaryCircuitBuilder::new().require_aligned_projection();
        let mut state: Vec<Vec<BinaryWire>> = (0..5)
            .map(|_| (0..64).map(|_| b.input().unwrap()).collect())
            .collect();
        b.projection_boundary();
        for _ in 0..8 {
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
        // Small zero-padding head + 4 completely independent mixing chains in blocks.last().
        for i in 0..8 {
            b.assign(BinaryWire::constant(i % 2 == 1), None).unwrap();
        }
        for chain in 0..4 {
            let mut local: Vec<Vec<BinaryWire>> = (0..5)
                .map(|_| (0..64).map(|_| b.input().unwrap()).collect())
                .collect();
            for step in 0..2 {
                let [x, y, z, w, m] = &local[..] else {
                    unreachable!()
                };
                let c_const = BinaryWire::constant((chain + step) % 2 == 0);
                let x_c: Vec<_> = x
                    .iter()
                    .map(|bit| bit.clone().xor(&c_const).unwrap())
                    .collect();
                let xy = add(&mut b, &x_c, y);
                let x = add(&mut b, &xy, m);
                let w = rotate_xor(w, &x, 32);
                let z = add(&mut b, z, &w);
                let y = rotate_xor(y, &z, 24);
                let m = rotate_xor(m, &z, 7);
                local = [x, y, z, w, m]
                    .iter()
                    .map(|word| {
                        word.iter()
                            .map(|bit| b.assign(bit.clone(), None).unwrap())
                            .collect()
                    })
                    .collect();
            }
        }
        let circuit = b.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let layout = plan.alignment.as_ref().unwrap();
        let last = plan.blocks.last().unwrap();
        assert!(last.imports.is_empty());
        let subs = split_self_contained_block(last, 128).unwrap();
        assert!(
            subs.len() >= 4,
            "expected >=4 independent sub-blocks, got {}",
            subs.len()
        );

        let [g, l, _] = plan.permutations();
        let mut seed = 0x1234_5678_9abc_def0_u128;
        let mut next = || {
            seed = seed
                .wrapping_mul(0x2545_f491_4f6c_dd1d)
                .wrapping_add(0x6a09_e667);
            F::from_bits(seed ^ (seed << 64))
        };
        let low: usize = 64;
        let mut make_table = |n: usize| {
            let point: Vec<F> = (0..low.trailing_zeros()).map(|_| next()).collect();
            let lo: Vec<F> = (0..low)
                .map(|i| {
                    point.iter().enumerate().fold(F::ONE, |acc, (bit, &r)| {
                        acc * if i >> bit & 1 == 1 { r } else { F::ONE + r }
                    })
                })
                .collect();
            let hi: Vec<F> = (0..n.div_ceil(low)).map(|_| next()).collect();
            (lo, hi)
        };
        let gates = make_table(circuit.gate_count());
        let products = make_table(circuit.product_count());
        let gt = Table(&gates.0, &gates.1);
        let lt = Table(&products.0, &products.1);

        // 1. Verify each sub-block's constant parity mask matches full evaluation `work[0]`.
        let p_last = *layout.positions.last().unwrap();
        let mut full_last_work = vec![F::ZERO; last.work_len()];
        last.evaluate_at(&mut full_last_work, &gt, &lt, p_last.gate, p_last.product);
        last.propagate(&mut full_last_work);
        let mut combined_slots = vec![F::ZERO; last.slots.len()];
        let mut combined_const = F::ZERO;
        for sub in &subs {
            let mut sub_work = vec![F::ZERO; sub.block.work_len()];
            sub.block.evaluate_at_f(
                &mut sub_work,
                &gt,
                &lt,
                p_last.gate + sub.gate_offset,
                p_last.product + sub.product_offset,
            );
            sub.block.propagate_f(&mut sub_work);
            let mask_const = eval_sub_constant(sub, &gt, &lt, p_last.gate, p_last.product);
            assert_eq!(mask_const, sub_work[0], "sub-block constant mask mismatch");
            combined_slots[sub.slot_range.clone()]
                .copy_from_slice(&sub_work[1..1 + sub.slot_range.len()]);
            combined_const += sub_work[0];
        }
        assert_eq!(combined_const, full_last_work[0]);
        assert_eq!(combined_slots, full_last_work[1..1 + last.slots.len()]);

        // 2. Verify aligned_project_fast (order=None and order=Some with defer_tail) matches
        // serial aligned_project & direct_walk across both zero and nonzero product weights.
        let at = |(lo, hi): &(Vec<F>, Vec<F>), i: usize| Table(lo, hi).at(i);
        let g_exp: Vec<F> = g.iter().map(|&i| at(&gates, i as usize)).collect();
        let l_exp: Vec<F> = l.iter().map(|&i| at(&products, i as usize)).collect();
        let (walked, walked_const) = direct_walk(&circuit.expand(), &g_exp, &l_exp);
        let order = plan.slot_order(low, 0, |_| true).unwrap();
        let (rows, cols) = make_table(walked.len());

        let (fast_dense, fast_const) = plan
            .aligned_project_fast(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                None,
                false,
            )
            .unwrap();
        assert_eq!(fast_const, walked_const);
        assert_eq!(fast_dense.into_dense_scaled(F::ONE), walked);

        // Compile separated binary placement to exercise DeferredTail::evaluate end-to-end.
        let (fast_packed, fast_packed_const) = plan
            .aligned_project_fast(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
                true,
            )
            .unwrap();
        assert_eq!(fast_packed_const, walked_const);
        assert!(fast_packed.deferred.is_some());
        let (serial_packed, serial_const) = plan
            .aligned_project(
                (&gates.0, &gates.1),
                (&products.0, &products.1),
                Some(&order),
            )
            .unwrap();
        assert_eq!(serial_const, walked_const);
        assert_eq!(
            fast_packed.shared_value(&rows, &cols, |i| order.index(i)),
            serial_packed.shared_value(&rows, &cols, |i| order.index(i))
        );
    }
}
