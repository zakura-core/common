//! Fast parallel evaluation of a [`BinaryCircuit`] by partitioning it into
//! dependency-free contiguous slices with L2-hot local derived buffers.

use std::ops::Range;
#[cfg(feature = "multicore")]
use std::sync::atomic::{AtomicUsize, Ordering};

use super::{Affine, BinaryCircuit, PackedWireOffset};

const DERIVED_TAG: u32 = PackedWireOffset::DERIVED;
const OFFSET_MASK: u32 = !DERIVED_TAG;
const MIN_SLICE_GATES: usize = 4096;

/// One self-contained contiguous evaluation slice of a [`BinaryCircuit`].
#[derive(Debug)]
struct EvalSlice {
    gate_range: Range<usize>,
    prod_range: Range<usize>,
    der_range: Range<usize>,
    der_step_range: Range<usize>,
    add_range: Range<usize>,
    /// Disjoint witness slot range owned (read/written) by this slice.
    /// Every slot index `< input_prefix` is read-only and shared across slices.
    slot_range: Range<usize>,
    /// True only if this slice actually reads a shared slot `< input_prefix`.
    reads_prefix: bool,
}

/// Cached parallel evaluation plan for a [`BinaryCircuit`] (never hashed into key digest).
#[derive(Debug)]
pub(super) struct EvalPlan {
    /// Immutable prefix of input slots `< input_prefix` never written by any gate/addition.
    input_prefix: usize,
    slices: Vec<EvalSlice>,
    /// Slice indices ordered by descending work (gates + derived) for LPT scheduling.
    lpt_order: Vec<usize>,
    /// Additions with `before_gate == gates.len()` that execute after all gates.
    trailing_additions: Range<usize>,
}

impl EvalPlan {
    pub(super) fn build(circuit: &BinaryCircuit) -> Option<Self> {
        if !circuit.hidden.is_empty()
            || !circuit.wide_wire_offsets.is_empty()
            || !circuit.wide_spans.is_empty()
            || circuit.gates.len() < 1024
            || circuit.bits > (u32::MAX as usize / 2)
        {
            return None;
        }
        let g_count = circuit.gates.len();
        let d_count = circuit.derived.len();
        let b_count = circuit.bits;

        // Map each witness slot to the gate index that writes it (u32::MAX = read-only input).
        let mut s_gate = vec![u32::MAX; b_count];
        let mut min_written_slot = b_count;
        for (g, gate) in circuit.gates.iter().enumerate() {
            let s = gate.output as usize;
            s_gate[s] = g as u32;
            min_written_slot = min_written_slot.min(s);
        }
        let trailing_add_start = circuit
            .additions
            .partition_point(|add| add.before_gate < g_count);
        for add in &circuit.additions[..trailing_add_start] {
            let g = add.before_gate as u32;
            let start = add.output as usize;
            let end = start + add.width + add.carry_width;
            min_written_slot = min_written_slot.min(start);
            for slot in &mut s_gate[start..end] {
                *slot = g;
            }
        }
        for add in &circuit.additions[trailing_add_start..] {
            let start = add.output as usize;
            let end = start + add.width + add.carry_width;
            min_written_slot = min_written_slot.min(start);
            for slot in &mut s_gate[start..end] {
                *slot = g_count as u32;
            }
        }
        let input_prefix = min_written_slot;

        // Map each derived wire to the gate index before which it is evaluated.
        let mut d_gate = vec![0u32; d_count];
        let mut prev_d = 0usize;
        for &(g, last_d) in &circuit.derivation_steps {
            let end = last_d as usize + 1;
            d_gate[prev_d..end].fill(g);
            prev_d = end;
        }
        if prev_d < d_count {
            d_gate[prev_d..].fill(g_count as u32);
        }

        // Compute `min_dep[g]` = minimum writer gate index read by gate `g` (and its derived
        // wires, product factors, and pre-gate additions).
        let wire_offsets = &circuit.wire_offsets;
        let affine_min_dep = |affine: &Affine| -> u32 {
            let raw_span = affine.span.raw();
            let inline = (raw_span & 0x7fff_ffff) - 1;
            let start = (inline >> 5) as usize;
            let len = (inline & 31) as usize;
            let bw = affine.bases[0];
            let bd = affine.bases[1];
            let mut m = u32::MAX;
            for &off in &wire_offsets[start..start + len] {
                let raw = off.raw();
                let dep = if raw & DERIVED_TAG != 0 {
                    d_gate[(bd + (raw & OFFSET_MASK)) as usize]
                } else {
                    s_gate[(bw + raw) as usize]
                };
                m = m.min(dep);
            }
            m
        };

        let compute_chunk = |g_lo: usize, g_hi: usize, out: &mut [u32]| {
            let mut p_idx = circuit.products.partition_point(|&pg| (pg as usize) < g_lo);
            let mut ds_idx = circuit
                .derivation_steps
                .partition_point(|&(dg, _)| (dg as usize) < g_lo);
            let mut d_cur = if ds_idx == 0 {
                0
            } else {
                circuit.derivation_steps[ds_idx - 1].1 as usize + 1
            };
            let mut a_idx = circuit.additions[..trailing_add_start]
                .partition_point(|add| add.before_gate < g_lo);

            for g in g_lo..g_hi {
                let mut m = g as u32;
                while a_idx < trailing_add_start && circuit.additions[a_idx].before_gate == g {
                    for input in circuit.additions[a_idx].inputs() {
                        for &bit in input {
                            if let super::word_additions::Bit::Witness { slot, .. } = bit {
                                m = m.min(s_gate[slot as usize]);
                            }
                        }
                    }
                    a_idx += 1;
                }
                if ds_idx < circuit.derivation_steps.len()
                    && circuit.derivation_steps[ds_idx].0 as usize == g
                {
                    let d_end = circuit.derivation_steps[ds_idx].1 as usize + 1;
                    for aff in &circuit.derived[d_cur..d_end] {
                        m = m.min(affine_min_dep(aff));
                    }
                    d_cur = d_end;
                    ds_idx += 1;
                }
                if p_idx < circuit.products.len() && circuit.products[p_idx] as usize == g {
                    let [a, b] = &circuit.product_factors[p_idx];
                    m = m.min(affine_min_dep(a));
                    m = m.min(affine_min_dep(b));
                    p_idx += 1;
                }
                m = m.min(affine_min_dep(&circuit.gates[g].linear));
                out[g - g_lo] = m;
            }
        };

        let mut min_dep = vec![0u32; g_count];
        #[cfg(feature = "multicore")]
        if crate::multicore::current_num_threads() > 1 && g_count >= 16_384 {
            use crate::multicore::prelude::*;
            let chunk = g_count.div_ceil(48).max(4096);
            min_dep
                .par_chunks_mut(chunk)
                .enumerate()
                .for_each(|(idx, dst)| {
                    let g_lo = idx * chunk;
                    compute_chunk(g_lo, g_lo + dst.len(), dst);
                });
        } else {
            compute_chunk(0, g_count, &mut min_dep);
        }
        #[cfg(not(feature = "multicore"))]
        compute_chunk(0, g_count, &mut min_dep);

        // Suffix-minimum sweep: any cut `g` with `suffix_min >= g` has ZERO dependencies
        // from `g..g_count` back into `0..g`.
        let mut cuts = Vec::new();
        let mut suf = g_count as u32;
        for g in (0..g_count).rev() {
            suf = suf.min(min_dep[g]);
            if g > 0 && suf >= g as u32 {
                cuts.push(g);
            }
        }
        cuts.reverse();

        // Coalesce tiny adjacent gate intervals before slot-range verification.
        let mut gate_ranges: Vec<Range<usize>> = Vec::with_capacity(cuts.len() + 1);
        let mut start = 0usize;
        for cut in cuts {
            if cut - start >= MIN_SLICE_GATES {
                gate_ranges.push(start..cut);
                start = cut;
            }
        }
        if let Some(last) = gate_ranges.last_mut()
            && g_count - start < MIN_SLICE_GATES
        {
            last.end = g_count;
        } else {
            gate_ranges.push(start..g_count);
        }

        // Compute exact touched slot intervals (>= input_prefix) for every candidate slice
        // and merge any adjacent slices whose slot ranges overlap so Rust's `split_at_mut`
        // gives 100% disjoint, zero-unsafe mutable buffers.
        struct RawSlice {
            gate_range: Range<usize>,
            prod_range: Range<usize>,
            der_range: Range<usize>,
            der_step_range: Range<usize>,
            add_range: Range<usize>,
            min_slot: usize,
            max_slot: usize,
            reads_prefix: bool,
        }

        let scan_slice = |gr: Range<usize>| -> RawSlice {
            let p_lo = circuit
                .products
                .partition_point(|&pg| (pg as usize) < gr.start);
            let p_hi = circuit
                .products
                .partition_point(|&pg| (pg as usize) < gr.end);
            let ds_lo = circuit
                .derivation_steps
                .partition_point(|&(dg, _)| (dg as usize) < gr.start);
            let ds_hi = circuit
                .derivation_steps
                .partition_point(|&(dg, _)| (dg as usize) < gr.end);
            let d_lo = if ds_lo == 0 {
                0
            } else {
                circuit.derivation_steps[ds_lo - 1].1 as usize + 1
            };
            let d_hi = if ds_hi == 0 {
                0
            } else {
                circuit.derivation_steps[ds_hi - 1].1 as usize + 1
            };
            let a_lo = circuit.additions[..trailing_add_start]
                .partition_point(|add| add.before_gate < gr.start);
            let a_hi = circuit.additions[..trailing_add_start]
                .partition_point(|add| add.before_gate < gr.end);

            let mut min_s = usize::MAX;
            let mut max_s = 0usize;
            let mut reads_prefix = false;
            let touch_slot = |s: usize, min_s: &mut usize, max_s: &mut usize, rp: &mut bool| {
                if s >= input_prefix {
                    *min_s = (*min_s).min(s);
                    *max_s = (*max_s).max(s);
                } else {
                    *rp = true;
                }
            };
            let touch_affine =
                |affine: &Affine, min_s: &mut usize, max_s: &mut usize, rp: &mut bool| {
                    let raw_span = affine.span.raw();
                    let inline = (raw_span & 0x7fff_ffff) - 1;
                    let start = (inline >> 5) as usize;
                    let len = (inline & 31) as usize;
                    let bw = affine.bases[0];
                    for &off in &wire_offsets[start..start + len] {
                        let raw = off.raw();
                        if raw & DERIVED_TAG == 0 {
                            touch_slot((bw + raw) as usize, min_s, max_s, rp);
                        }
                    }
                };
            for gate in &circuit.gates[gr.clone()] {
                touch_slot(
                    gate.output as usize,
                    &mut min_s,
                    &mut max_s,
                    &mut reads_prefix,
                );
                touch_affine(&gate.linear, &mut min_s, &mut max_s, &mut reads_prefix);
            }
            for [a, b] in &circuit.product_factors[p_lo..p_hi] {
                touch_affine(a, &mut min_s, &mut max_s, &mut reads_prefix);
                touch_affine(b, &mut min_s, &mut max_s, &mut reads_prefix);
            }
            for aff in &circuit.derived[d_lo..d_hi] {
                touch_affine(aff, &mut min_s, &mut max_s, &mut reads_prefix);
            }
            for add in &circuit.additions[a_lo..a_hi] {
                let out_s = add.output as usize;
                let out_e = out_s + add.width + add.carry_width;
                touch_slot(out_s, &mut min_s, &mut max_s, &mut reads_prefix);
                if out_e > out_s {
                    touch_slot(out_e - 1, &mut min_s, &mut max_s, &mut reads_prefix);
                }
                for input in add.inputs() {
                    for &bit in input {
                        if let super::word_additions::Bit::Witness { slot, .. } = bit {
                            touch_slot(slot as usize, &mut min_s, &mut max_s, &mut reads_prefix);
                        }
                    }
                }
            }
            RawSlice {
                gate_range: gr,
                prod_range: p_lo..p_hi,
                der_range: d_lo..d_hi,
                der_step_range: ds_lo..ds_hi,
                add_range: a_lo..a_hi,
                min_slot: min_s,
                max_slot: max_s,
                reads_prefix,
            }
        };

        #[cfg(feature = "multicore")]
        let raw_slices: Vec<RawSlice> =
            if gate_ranges.len() > 1 && crate::multicore::current_num_threads() > 1 {
                use crate::multicore::prelude::*;
                gate_ranges.into_par_iter().map(scan_slice).collect()
            } else {
                gate_ranges.into_iter().map(scan_slice).collect()
            };
        #[cfg(not(feature = "multicore"))]
        let raw_slices: Vec<RawSlice> = gate_ranges.into_iter().map(scan_slice).collect();

        // Monotonic-stack merge of any adjacent slices with overlapping slot ranges.
        let mut merged: Vec<(RawSlice, Option<usize>)> = Vec::with_capacity(raw_slices.len());
        for mut cur in raw_slices {
            while let Some(&(_, top_max)) = merged.last() {
                let overlap = cur.min_slot <= cur.max_slot
                    && top_max.is_some_and(|max_s| cur.min_slot <= max_s);
                if overlap {
                    let (prev, _) = merged.pop().unwrap();
                    cur = RawSlice {
                        gate_range: prev.gate_range.start..cur.gate_range.end,
                        prod_range: prev.prod_range.start..cur.prod_range.end,
                        der_range: prev.der_range.start..cur.der_range.end,
                        der_step_range: prev.der_step_range.start..cur.der_step_range.end,
                        add_range: prev.add_range.start..cur.add_range.end,
                        min_slot: prev.min_slot.min(cur.min_slot),
                        max_slot: prev.max_slot.max(cur.max_slot),
                        reads_prefix: prev.reads_prefix || cur.reads_prefix,
                    };
                } else {
                    break;
                }
            }
            let prev_max = merged.last().and_then(|&(_, m)| m);
            let cur_max = match (prev_max, cur.min_slot <= cur.max_slot) {
                (Some(p), true) => Some(p.max(cur.max_slot)),
                (None, true) => Some(cur.max_slot),
                (p, false) => p,
            };
            merged.push((cur, cur_max));
        }

        // If no later slice reads from `0..input_prefix`, fold that leading input range
        // directly into slice 0 so every slice uses the branchless flat evaluation fast path.
        let shared_prefix_needed = merged.iter().skip(1).any(|(r, _)| r.reads_prefix);
        let final_input_prefix = if shared_prefix_needed {
            input_prefix
        } else {
            0
        };

        // Convert merged slices into exact contiguous, non-overlapping `slot_range`s
        // partitioning `final_input_prefix..b_count`.
        let mut slices = Vec::with_capacity(merged.len());
        let mut s_cursor = final_input_prefix;
        for (idx, (r, _)) in merged.iter().enumerate() {
            let s_end = if idx + 1 == merged.len() {
                b_count
            } else if r.min_slot <= r.max_slot {
                (r.max_slot + 1).max(s_cursor)
            } else {
                s_cursor
            };
            debug_assert!(
                r.min_slot > r.max_slot || (r.min_slot >= s_cursor && r.max_slot < s_end)
            );
            slices.push(EvalSlice {
                gate_range: r.gate_range.clone(),
                prod_range: r.prod_range.clone(),
                der_range: r.der_range.clone(),
                der_step_range: r.der_step_range.clone(),
                add_range: r.add_range.clone(),
                slot_range: s_cursor..s_end,
                reads_prefix: shared_prefix_needed && r.reads_prefix,
            });
            s_cursor = s_end;
        }

        let mut lpt_order: Vec<usize> = (0..slices.len()).collect();
        lpt_order.sort_unstable_by_key(|&i| {
            std::cmp::Reverse(slices[i].gate_range.len() + slices[i].der_range.len())
        });

        Some(Self {
            input_prefix: final_input_prefix,
            slices,
            lpt_order,
            trailing_additions: trailing_add_start..circuit.additions.len(),
        })
    }

    /// Evaluate `circuit` into `u8` witness bits (`0`/`1`) and populate `operands` in gate order.
    pub(super) fn evaluate_u8(
        &self,
        circuit: &BinaryCircuit,
        values: &[bool],
        operands: &mut Vec<[bool; 2]>,
    ) -> Result<Vec<u8>, &'static str> {
        if values.len() != circuit.inputs.len() {
            return Err("binary input length mismatch");
        }
        let mut bits = vec![0u8; circuit.bits];
        for (&slot, &val) in circuit.inputs.iter().zip(values) {
            bits[slot as usize] = u8::from(val);
        }
        let op_base = operands.len();
        operands.resize(op_base + circuit.products.len(), [false; 2]);
        let op_out = &mut operands[op_base..];

        let (prefix_bits, body_bits) = bits.split_at_mut(self.input_prefix);
        let prefix_ro: &[u8] = prefix_bits;

        // Split `body_bits` and `op_out` into disjoint mutable per-slice chunks.
        let mut slice_bits: Vec<&mut [u8]> = Vec::with_capacity(self.slices.len());
        let mut slice_ops: Vec<&mut [[bool; 2]]> = Vec::with_capacity(self.slices.len());
        let mut rem_bits = body_bits;
        let mut rem_ops = op_out;
        for slice in &self.slices {
            let (b_head, b_tail) = rem_bits.split_at_mut(slice.slot_range.len());
            rem_bits = b_tail;
            slice_bits.push(b_head);
            let (o_head, o_tail) = rem_ops.split_at_mut(slice.prod_range.len());
            rem_ops = o_tail;
            slice_ops.push(o_head);
        }
        debug_assert!(rem_bits.is_empty() && rem_ops.is_empty());

        type SliceTask<'a> = (&'a EvalSlice, &'a mut [u8], &'a mut [[bool; 2]]);
        let mut tasks: Vec<SliceTask<'_>> = self
            .slices
            .iter()
            .zip(slice_bits)
            .zip(slice_ops)
            .map(|((s, b), o)| (s, b, o))
            .collect();

        // Reorder into LPT order by sorting indices (keep references via swap-less vec).
        // For dynamic AtomicUsize scheduling on heterogeneous cores (Zen 5 + Zen 5c),
        // pack tasks in descending work order and pull one at a time.
        let mut ordered_tasks: Vec<Option<SliceTask<'_>>> = tasks.drain(..).map(Some).collect();
        let mut lpt_tasks: Vec<SliceTask<'_>> = Vec::with_capacity(ordered_tasks.len());
        for &idx in &self.lpt_order {
            lpt_tasks.push(ordered_tasks[idx].take().unwrap());
        }

        #[cfg(feature = "multicore")]
        let use_par = lpt_tasks.len() > 1 && crate::multicore::current_num_threads() > 1;
        #[cfg(not(feature = "multicore"))]
        let use_par = false;

        if use_par {
            #[cfg(feature = "multicore")]
            {
                use crate::multicore::prelude::*;
                let n = lpt_tasks.len();
                let next = AtomicUsize::new(0);
                // Safe parallel dispatch: wrap each task in an `Option` behind a `Mutex`
                // (never contended: each index is claimed by exactly one thread via `fetch_add(1)`).
                let slots: Vec<std::sync::Mutex<Option<SliceTask<'_>>>> = lpt_tasks
                    .into_iter()
                    .map(|t| std::sync::Mutex::new(Some(t)))
                    .collect();
                let workers = crate::multicore::current_num_threads().min(n);
                (0..workers).into_par_iter().for_each(|_| {
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= n {
                            break;
                        }
                        let (slice, w_bits, ops) = slots[k].lock().unwrap().take().unwrap();
                        eval_slice(circuit, slice, prefix_ro, w_bits, ops);
                    }
                });
            }
        } else {
            for (slice, w_bits, ops) in lpt_tasks {
                eval_slice(circuit, slice, prefix_ro, w_bits, ops);
            }
        }

        // Trailing additions (if any exist with `before_gate == gates.len()`).
        for add in &circuit.additions[self.trailing_additions.clone()] {
            eval_addition_u8(add, &[], &mut bits, 0);
        }

        Ok(bits)
    }
}

#[inline(always)]
fn eval_affine_flat(
    wire_offsets: &[PackedWireOffset],
    affine: &Affine,
    buf: &[u8],
    slot_base: u32,
    der_buf_base: u32,
) -> u8 {
    let raw_span = affine.span.raw();
    let sum = (raw_span >> 31) as u8;
    let inline = (raw_span & 0x7fff_ffff) - 1;
    let start = (inline >> 5) as usize;
    let len = (inline & 31) as usize;
    let bases = [
        affine.bases[0].wrapping_sub(slot_base),
        der_buf_base.wrapping_add(affine.bases[1]),
    ];
    let offs = &wire_offsets[start..start + len];
    match offs {
        [] => sum,
        [o0] => {
            let r0 = o0.raw();
            sum ^ buf[bases[(r0 >> 31) as usize].wrapping_add(r0 & OFFSET_MASK) as usize]
        }
        [o0, o1] => {
            let r0 = o0.raw();
            let r1 = o1.raw();
            sum ^ buf[bases[(r0 >> 31) as usize].wrapping_add(r0 & OFFSET_MASK) as usize]
                ^ buf[bases[(r1 >> 31) as usize].wrapping_add(r1 & OFFSET_MASK) as usize]
        }
        [o0, o1, o2] => {
            let r0 = o0.raw();
            let r1 = o1.raw();
            let r2 = o2.raw();
            sum ^ buf[bases[(r0 >> 31) as usize].wrapping_add(r0 & OFFSET_MASK) as usize]
                ^ buf[bases[(r1 >> 31) as usize].wrapping_add(r1 & OFFSET_MASK) as usize]
                ^ buf[bases[(r2 >> 31) as usize].wrapping_add(r2 & OFFSET_MASK) as usize]
        }
        [o0, o1, o2, o3] => {
            let r0 = o0.raw();
            let r1 = o1.raw();
            let r2 = o2.raw();
            let r3 = o3.raw();
            sum ^ buf[bases[(r0 >> 31) as usize].wrapping_add(r0 & OFFSET_MASK) as usize]
                ^ buf[bases[(r1 >> 31) as usize].wrapping_add(r1 & OFFSET_MASK) as usize]
                ^ buf[bases[(r2 >> 31) as usize].wrapping_add(r2 & OFFSET_MASK) as usize]
                ^ buf[bases[(r3 >> 31) as usize].wrapping_add(r3 & OFFSET_MASK) as usize]
        }
        _ => {
            let mut acc = sum;
            for &o in offs {
                let r = o.raw();
                acc ^= buf[bases[(r >> 31) as usize].wrapping_add(r & OFFSET_MASK) as usize];
            }
            acc
        }
    }
}

#[inline(always)]
fn eval_affine_with_prefix(
    wire_offsets: &[PackedWireOffset],
    affine: &Affine,
    prefix: &[u8],
    buf: &[u8],
    slot_base: u32,
    der_buf_base: u32,
) -> u8 {
    let raw_span = affine.span.raw();
    let mut sum = (raw_span >> 31) as u8;
    let inline = (raw_span & 0x7fff_ffff) - 1;
    let start = (inline >> 5) as usize;
    let len = (inline & 31) as usize;
    let bw = affine.bases[0];
    let bd = der_buf_base.wrapping_add(affine.bases[1]);
    let prefix_len = prefix.len() as u32;
    for &o in &wire_offsets[start..start + len] {
        let r = o.raw();
        if r & DERIVED_TAG != 0 {
            sum ^= buf[bd.wrapping_add(r & OFFSET_MASK) as usize];
        } else {
            let s = bw + r;
            if s < prefix_len {
                sum ^= prefix[s as usize];
            } else {
                sum ^= buf[(s - slot_base) as usize];
            }
        }
    }
    sum
}

fn eval_addition_u8(
    add: &super::word_additions::Addition,
    prefix: &[u8],
    buf: &mut [u8],
    slot_base: usize,
) {
    use super::word_additions::Bit;
    let prefix_len = prefix.len();
    let mut total = 0u128;
    for input in add.inputs() {
        let mut word = 0u64;
        for (i, &bit) in input.iter().enumerate() {
            let b = match bit {
                Bit::Constant(v) => u8::from(v),
                Bit::Witness { slot, inverted } => {
                    let s = slot as usize;
                    let v = if s < prefix_len {
                        prefix[s]
                    } else {
                        buf[s - slot_base]
                    };
                    v ^ u8::from(inverted)
                }
            };
            word |= u64::from(b) << i;
        }
        total += u128::from(word);
    }
    let at = add.output as usize - slot_base;
    let out_len = add.width + add.carry_width;
    for (i, dst) in buf[at..at + out_len].iter_mut().enumerate() {
        *dst = ((total >> i) & 1) as u8;
    }
}

fn eval_slice(
    circuit: &BinaryCircuit,
    slice: &EvalSlice,
    prefix: &[u8],
    w_bits: &mut [u8],
    ops: &mut [[bool; 2]],
) {
    thread_local! {
        static TLS_BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let slots_len = slice.slot_range.len();
    let der_len = slice.der_range.len();
    let total_len = slots_len + der_len;

    TLS_BUF.with(|cell| {
        let mut fallback;
        let mut borrowed = cell.try_borrow_mut();
        let buf: &mut Vec<u8> = match &mut borrowed {
            Ok(guard) => guard,
            Err(_) => {
                fallback = Vec::new();
                &mut fallback
            }
        };
        if buf.len() < total_len {
            buf.resize(total_len, 0);
        }
        let buf = &mut buf[..total_len];
        // Copy initial input bits for this slice into unified L2-hot `buf[0..slots_len]`.
        buf[..slots_len].copy_from_slice(w_bits);

        let wire_offsets = &circuit.wire_offsets;
        let slot_base = slice.slot_range.start as u32;
        let der_start = slice.der_range.start;
        // `buf[slots_len + (d - der_start)]` => `der_buf_base = slots_len - der_start`.
        let der_buf_base = (slots_len as u32).wrapping_sub(der_start as u32);

        let g_start = slice.gate_range.start;
        let g_end = slice.gate_range.end;
        let p_start = slice.prod_range.start;
        let p_end = slice.prod_range.end;
        let ds_slice = &circuit.derivation_steps[slice.der_step_range.clone()];
        let adds = &circuit.additions[slice.add_range.clone()];

        let mut p_idx = p_start;
        let mut next_prod_gate = if p_idx < p_end {
            circuit.products[p_idx] as usize
        } else {
            usize::MAX
        };
        let mut ds_pos = 0usize;
        let mut next_ds_gate = ds_slice.first().map_or(usize::MAX, |&(dg, _)| dg as usize);
        let mut d_cur = der_start;
        let mut a_pos = 0usize;
        let mut next_add_gate = adds.first().map_or(usize::MAX, |a| a.before_gate);

        if !slice.reads_prefix || prefix.is_empty() {
            for g in g_start..g_end {
                while next_add_gate == g {
                    eval_addition_u8(&adds[a_pos], &[], buf, slice.slot_range.start);
                    a_pos += 1;
                    next_add_gate = adds.get(a_pos).map_or(usize::MAX, |a| a.before_gate);
                }
                if next_ds_gate == g {
                    let d_end = ds_slice[ds_pos].1 as usize + 1;
                    for d in d_cur..d_end {
                        let v = eval_affine_flat(
                            wire_offsets,
                            &circuit.derived[d],
                            buf,
                            slot_base,
                            der_buf_base,
                        );
                        buf[slots_len + (d - der_start)] = v;
                    }
                    d_cur = d_end;
                    ds_pos += 1;
                    next_ds_gate = ds_slice
                        .get(ds_pos)
                        .map_or(usize::MAX, |&(dg, _)| dg as usize);
                }
                let prod_bit = if next_prod_gate == g {
                    let [fa, fb] = &circuit.product_factors[p_idx];
                    let a = eval_affine_flat(wire_offsets, fa, buf, slot_base, der_buf_base);
                    let b = eval_affine_flat(wire_offsets, fb, buf, slot_base, der_buf_base);
                    ops[p_idx - p_start] = [a != 0, b != 0];
                    p_idx += 1;
                    next_prod_gate = if p_idx < p_end {
                        circuit.products[p_idx] as usize
                    } else {
                        usize::MAX
                    };
                    a & b
                } else {
                    0
                };
                let gate = &circuit.gates[g];
                let lin =
                    eval_affine_flat(wire_offsets, &gate.linear, buf, slot_base, der_buf_base);
                buf[gate.output as usize - slice.slot_range.start] = lin ^ prod_bit;
            }
        } else {
            for g in g_start..g_end {
                while next_add_gate == g {
                    eval_addition_u8(&adds[a_pos], prefix, buf, slice.slot_range.start);
                    a_pos += 1;
                    next_add_gate = adds.get(a_pos).map_or(usize::MAX, |a| a.before_gate);
                }
                if next_ds_gate == g {
                    let d_end = ds_slice[ds_pos].1 as usize + 1;
                    for d in d_cur..d_end {
                        let v = eval_affine_with_prefix(
                            wire_offsets,
                            &circuit.derived[d],
                            prefix,
                            buf,
                            slot_base,
                            der_buf_base,
                        );
                        buf[slots_len + (d - der_start)] = v;
                    }
                    d_cur = d_end;
                    ds_pos += 1;
                    next_ds_gate = ds_slice
                        .get(ds_pos)
                        .map_or(usize::MAX, |&(dg, _)| dg as usize);
                }
                let prod_bit = if next_prod_gate == g {
                    let [fa, fb] = &circuit.product_factors[p_idx];
                    let a = eval_affine_with_prefix(
                        wire_offsets,
                        fa,
                        prefix,
                        buf,
                        slot_base,
                        der_buf_base,
                    );
                    let b = eval_affine_with_prefix(
                        wire_offsets,
                        fb,
                        prefix,
                        buf,
                        slot_base,
                        der_buf_base,
                    );
                    ops[p_idx - p_start] = [a != 0, b != 0];
                    p_idx += 1;
                    next_prod_gate = if p_idx < p_end {
                        circuit.products[p_idx] as usize
                    } else {
                        usize::MAX
                    };
                    a & b
                } else {
                    0
                };
                let gate = &circuit.gates[g];
                let lin = eval_affine_with_prefix(
                    wire_offsets,
                    &gate.linear,
                    prefix,
                    buf,
                    slot_base,
                    der_buf_base,
                );
                buf[gate.output as usize - slice.slot_range.start] = lin ^ prod_bit;
            }
        }

        w_bits.copy_from_slice(&buf[..slots_len]);
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BinaryCircuitBuilder, BinaryWire};

    #[test]
    fn parallel_eval_plan_matches_serial_reference_with_additions_and_prefix_inputs() {
        for shared_prefix in [false, true] {
            let mut b = BinaryCircuitBuilder::new()
                .with_constant_folding()
                .with_word_additions(4, 4);
            let mut prefix_wires = Vec::new();
            if shared_prefix {
                for _ in 0..32 {
                    prefix_wires.push(b.input().unwrap());
                }
            }
            // Build 4 independent components of >4500 gates each so EvalPlan splits into >=4 slices.
            for comp in 0..4usize {
                let mut local: Vec<BinaryWire> = (0..64).map(|_| b.input().unwrap()).collect();
                for round in 0..160usize {
                    let mut next_word = Vec::with_capacity(32);
                    for bit in 0..32 {
                        let a = &local[bit];
                        let c = &local[32 + ((bit + round) % 32)];
                        let p = a.clone().xor(c).unwrap();
                        let d = b.derive(p.clone()).unwrap();
                        let rhs = if shared_prefix && bit == 0 {
                            prefix_wires[(comp * 7 + round) % prefix_wires.len()].clone()
                        } else {
                            local[(bit + 13) % 64]
                                .clone()
                                .xor(&BinaryWire::constant((comp + round + bit) % 3 == 0))
                                .unwrap()
                        };
                        let out = b.assign(a.clone(), Some([d, rhs])).unwrap();
                        next_word.push(out);
                    }
                    // Exercise mid-circuit word additions on component 0 & 2.
                    if round == 80 && (comp == 0 || comp == 2) {
                        let w0: [BinaryWire; 32] = next_word.clone().try_into().unwrap();
                        let w1: [BinaryWire; 32] = local[32..64].to_vec().try_into().unwrap();
                        let sum = b.add_words(&[&w0, &w1]).unwrap();
                        local[0..32].clone_from_slice(&sum);
                    } else {
                        local[0..32].clone_from_slice(&next_word);
                    }
                }
                // Trailing word addition on the last component (`before_gate == gates.len()`).
                if comp == 3 {
                    let w0: [BinaryWire; 32] = local[0..32].to_vec().try_into().unwrap();
                    let w1: [BinaryWire; 32] = local[32..64].to_vec().try_into().unwrap();
                    let _ = b.add_words(&[&w0, &w1]).unwrap();
                }
            }

            let circuit = b.build().unwrap();
            let plan = EvalPlan::build(&circuit).expect("circuit should build EvalPlan");
            assert!(
                plan.slices.len() >= 4,
                "shared_prefix={shared_prefix}: expected >=4 independent slices, got {}",
                plan.slices.len()
            );
            if shared_prefix {
                assert!(plan.input_prefix >= 32);
            } else {
                assert_eq!(plan.input_prefix, 0);
            }

            let inputs: Vec<bool> = (0..circuit.input_count())
                .map(|i| (i.wrapping_mul(37) ^ (i >> 3)) & 1 != 0)
                .collect();
            let mut ref_ops = Vec::new();
            let ref_bits = circuit
                .evaluate_recording_products_serial(&inputs, |pair| ref_ops.push(pair))
                .unwrap();

            let mut fast_ops = Vec::new();
            let fast_bits_u8 = plan.evaluate_u8(&circuit, &inputs, &mut fast_ops).unwrap();
            let fast_bits: Vec<bool> = fast_bits_u8.into_iter().map(|v| v != 0).collect();

            assert_eq!(fast_bits, ref_bits, "shared_prefix={shared_prefix}");
            assert_eq!(fast_ops, ref_ops, "shared_prefix={shared_prefix}");
        }
    }
}
