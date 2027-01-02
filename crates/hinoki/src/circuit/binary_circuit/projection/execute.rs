//! Evaluate gate weights independently, then substitute derived forms in dependency order.

use super::{
    Block, COMPACT_FEEDBACK, LEFT_FEEDBACK, LEFT_SUM, MAX_BATCH, PRODUCT, Plan, RIGHT_FEEDBACK, RUN,
};
use crate::binary_field::{F128 as F, independent_products};

/// The serial path stores blocks in reverse order. Parallel batches use
/// disjoint regions and record each block's first coefficient.
pub(crate) struct ProjectedSlots<'a> {
    pub(super) plan: &'a Plan,
    pub(super) buffer: Vec<F>,
    pub(super) offsets: Option<std::borrow::Cow<'a, [usize]>>,
    pub(super) shared: Option<super::aligned::slots::Shared>,
}

impl ProjectedSlots<'_> {
    pub(crate) fn shared_value(
        &self,
        rows: &[F],
        columns: &[F],
        address: impl Fn(usize) -> usize,
    ) -> F {
        self.shared
            .as_ref()
            .map_or(F::ZERO, |s| s.evaluate(self.plan, rows, columns, address))
    }

    /// Visit prepared shared-slot corrections by packed address.
    pub(crate) fn for_each_shared_update(
        &self,
        address: &impl Fn(usize) -> usize,
        visit: impl FnMut(usize, F),
    ) {
        if let Some(shared) = &self.shared {
            shared.for_each_update(self.plan, address, visit);
        }
    }

    /// Supply shared weights a column at a time, optionally folded.
    pub(crate) fn with_shared_column_writer<T>(
        &self,
        low: &[F],
        address: &impl Fn(usize) -> usize,
        use_writer: impl FnOnce(&(dyn Fn(usize, &mut [F]) + Sync)) -> T,
    ) -> T {
        if let Some(shared) = &self.shared {
            shared.with_column_writer(self.plan, low, address, use_writer)
        } else {
            use_writer(&|_, _| {})
        }
    }

    /// Sum the components of the shared slots by the witness byte that
    /// their weights multiply.
    pub(crate) fn byte_patterns(
        &self,
        address: &impl Fn(usize) -> usize,
        witness: &(impl Fn(usize) -> u8 + Sync),
    ) -> Option<super::BytePatterns<'_>> {
        Some(
            self.shared
                .as_ref()?
                .byte_patterns(self.plan, address, witness),
        )
    }

    pub(crate) fn len(&self) -> usize {
        if self.shared.is_some() {
            return self.buffer.len();
        }
        self.plan.blocks.last().map_or(0, |block| block.slots.end)
    }

    pub(crate) fn ordered(&self) -> impl Iterator<Item = &[F]> {
        self.plan
            .blocks
            .iter()
            .enumerate()
            .filter(|(i, block)| {
                !block.slots.is_empty() && (self.shared.is_none() || !self.plan.grouped(*i))
            })
            .map(|(i, block)| {
                let start = match &self.offsets {
                    Some(offsets) => offsets[i],
                    None => self.buffer.len() - block.slots.end,
                };
                &self.buffer[start..start + block.slots.len()]
            })
    }
}

impl Plan {
    pub(crate) fn project_factored(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
    ) -> (ProjectedSlots<'_>, F) {
        let gates = super::aligned::Table(g.0, g.1);
        let products = super::aligned::Table(l.0, l.1);
        self.project_weights(&gates, &products)
    }

    pub(crate) fn project(
        &self,
        gate: impl Fn(usize) -> F + Sync,
        product: impl Fn(usize) -> F + Sync,
    ) -> (ProjectedSlots<'_>, F) {
        self.project_weights(&gate, &product)
    }

    fn project_weights(
        &self,
        gate: &(impl Weights + Sync),
        product: &(impl Weights + Sync),
    ) -> (ProjectedSlots<'_>, F) {
        let workers = crate::multicore::current_num_threads();
        if workers > 1 && self.blocks.len() > 1 {
            return self.parallel_weights(gate, product, workers);
        }
        let bits = self.blocks.last().map_or(0, |b| b.slots.end);
        // Keep finished slots in the prefix and reuse the tail for temporary
        // registers. The local constant overlaps the last completed slot.
        let capacity = self
            .blocks
            .iter()
            .map(|block| bits - block.slots.end + block.work_len())
            .max()
            .unwrap_or(1);
        let mut buffer = Vec::with_capacity(capacity);
        buffer.push(F::ZERO);
        let mut pending = vec![Vec::new(); self.blocks.len()];
        let mut constant = F::ZERO;
        for (i, block) in self.blocks.iter().enumerate().rev() {
            let start = bits - block.slots.end;
            buffer.truncate(start + 1);
            buffer.resize(start + block.work_len(), F::ZERO);
            let work = &mut buffer[start..];
            let previous = std::mem::replace(&mut work[0], F::ZERO);
            block.evaluate(work, gate, product);
            let incoming = std::mem::take(&mut pending[i]);
            constant += block.finish(work, incoming, |owner, register, weight| {
                pending[owner].push((register, weight));
            });
            work[0] = previous;
        }
        buffer.truncate(bits + 1);
        (
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: None,
                shared: None,
            },
            constant,
        )
    }

    // Each gate depends only on public weights. Only the reverse substitution
    // has to wait for contributions from later blocks.
    #[cfg(test)]
    fn parallel(
        &self,
        gate: &(impl Fn(usize) -> F + Sync),
        product: &(impl Fn(usize) -> F + Sync),
        workers: usize,
    ) -> (ProjectedSlots<'_>, F) {
        self.parallel_weights(gate, product, workers)
    }

    fn parallel_weights(
        &self,
        gate: &(impl Weights + Sync),
        product: &(impl Weights + Sync),
        workers: usize,
    ) -> (ProjectedSlots<'_>, F) {
        use crate::multicore::prelude::*;
        // Bound scratch space for the two overlapping batches.
        let width = workers.min(MAX_BATCH).min(self.blocks.len());
        let schedule = self.schedule(width);
        let batches = &schedule.batches;
        let incoming = self.incoming();
        let mut buffer = vec![F::ZERO; schedule.capacities.iter().sum()];
        let mut remaining = buffer.as_mut_slice();
        let mut lanes = Vec::with_capacity(schedule.capacities.len());
        for &capacity in &schedule.capacities {
            let (region, tail) = remaining.split_at_mut(capacity);
            lanes.push(region);
            remaining = tail;
        }
        let (mut ready, mut next) = lanes.split_at_mut(width);
        // Derived inputs read only earlier batches. Publish this batch's
        // exports after its workers join, before reusing their scratch space.
        let mut exports = vec![Box::<[F]>::default(); self.blocks.len()];
        let mut finished = Vec::with_capacity(self.blocks.len());
        let mut constant = F::ZERO;
        let evaluate = |batch: &[usize], lanes: &mut [&mut [F]]| {
            batch.into_par_iter().zip(lanes).for_each(|(&i, tail)| {
                let block = &self.blocks[i];
                let work = &mut tail[..block.work_len()];
                work.fill(F::ZERO);
                block.evaluate(work, gate, product);
            });
        };
        let finish = |exports: &[Box<[F]>], batch: &[usize], lanes: &mut [&mut [F]]| {
            batch.into_par_iter().zip(lanes).for_each(|(&i, tail)| {
                let block = &self.blocks[i];
                let work = &mut tail[..block.work_len()];
                for update in &incoming[i].derived {
                    work[update.register] += exports[update.source][update.index];
                }
                block.propagate(work);
            });
        };
        evaluate(&batches[0], ready);
        for (round, batch) in batches.iter().enumerate() {
            if let Some(following) = batches.get(round + 1) {
                crate::multicore::join(
                    || finish(&exports, batch, ready),
                    || evaluate(following, next),
                );
            } else {
                finish(&exports, batch, ready);
            }
            for (&i, tail) in batch.iter().zip(ready.iter_mut()) {
                let block = &self.blocks[i];
                exports[i] = tail[block.imports_start()..block.work_len()].into();
                constant += tail[0];
                let keep = 1 + block.slots.len();
                let (output, rest) = std::mem::take(tail).split_at_mut(keep);
                *tail = rest;
                finished.push((i, output));
            }
            std::mem::swap(&mut ready, &mut next);
        }

        // Final slots feed no substitutions. Gather even same-batch updates
        // here, once every source is available.
        finished.into_par_iter().for_each(|(i, output)| {
            for update in &incoming[i].slots {
                output[update.register] += exports[update.source][update.index];
            }
        });
        (
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Borrowed(&schedule.offsets)),
                shared: None,
            },
            constant,
        )
    }
}

// Every update is a sum of gate, left and right weights. A shared
// block keeps their coefficients independent until its lane is known.
pub(super) trait Coefficient:
    Copy + std::ops::Add<Output = Self> + std::ops::AddAssign
{
    fn gate(x: F) -> Self;
    fn left(x: F) -> Self;
    fn right(x: F) -> Self;

    fn apply_carry_run(
        _destinations: [&mut [Self]; 3],
        _kind: u32,
        _gate: &impl Weights,
        _product: &impl Weights,
        _gate_start: usize,
        _product_start: usize,
    ) -> Option<Self> {
        None
    }
}

impl Coefficient for F {
    fn gate(x: F) -> Self {
        x
    }
    fn left(x: F) -> Self {
        x
    }
    fn right(x: F) -> Self {
        x
    }

    #[cfg(all(
        target_arch = "x86_64",
        feature = "experimental-field",
        target_feature = "pclmulqdq",
        target_feature = "avx2",
        target_feature = "vpclmulqdq"
    ))]
    #[allow(unsafe_code)]
    fn apply_carry_run(
        [carry, x, sum]: [&mut [Self]; 3],
        kind: u32,
        gate: &impl Weights,
        product: &impl Weights,
        gate_start: usize,
        product_start: usize,
    ) -> Option<Self> {
        use crate::binary_field_x86::accumulate_carry_row;

        // Only factored tables can handle the run as rows. Check both before
        // making any updates.
        let gate = gate.factored()?;
        let product = product.factored()?;

        let mut previous = F::ZERO;
        let mut start = 0;
        while start < carry.len() {
            let (g, gh) = factored_row(gate, gate_start + start);
            let (l, lh) = factored_row(product, product_start + start);
            let count = g.len().min(l.len()).min(carry.len() - start);
            let even = count & !1;
            let range = start..start + even;
            macro_rules! accumulate {
                ($carry:expr, $x:expr, $sum:expr) => {
                    // SAFETY: this method requires all three instruction-set
                    // features. Every slice has exactly `even` elements.
                    unsafe {
                        accumulate_carry_row::<$carry, $x, $sum>(
                            (&g[..even], gh),
                            (&l[..even], lh),
                            &mut carry[range.clone()],
                            &mut x[range.clone()],
                            &mut sum[range.clone()],
                            previous,
                        )
                    }
                };
            }
            if even != 0 {
                const G: u8 = 1;
                const L: u8 = 2;
                const R: u8 = 4;
                previous = match kind {
                    LEFT_SUM => accumulate!({ L | R }, { G | R }, L),
                    LEFT_FEEDBACK => accumulate!({ G | R }, { L | R }, L),
                    RIGHT_FEEDBACK => accumulate!({ G | L }, { L | R }, R),
                    COMPACT_FEEDBACK => accumulate!(R, { G | L | R }, L),
                    _ => unreachable!("only compiler-generated runs are evaluated"),
                };
            }
            if count != even {
                let g = g[even] * gh;
                let l = l[even] * lh;
                let [c, a, b] = run_weights::<F>(kind, g, l, g * l);
                let last = start + even;
                carry[last] += previous + c;
                x[last] += a;
                sum[last] += b;
                previous = g;
            }
            start += count;
        }
        Some(previous)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Components<const N: usize>(pub(super) [F; N]);

impl<const N: usize> Coefficient for Components<N> {
    fn gate(x: F) -> Self {
        let mut terms = [F::ZERO; N];
        terms[0] = x;
        Self(terms)
    }
    fn left(x: F) -> Self {
        let mut terms = [F::ZERO; N];
        terms[1] = x;
        Self(terms)
    }
    fn right(x: F) -> Self {
        let mut terms = [F::ZERO; N];
        terms[2] = x;
        Self(terms)
    }
}

impl<const N: usize> std::ops::Add for Components<N> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] + other.0[i]))
    }
}
impl<const N: usize> std::ops::AddAssign for Components<N> {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}

// A form is its length followed by that many destinations. Only a gate's
// linear form can have the product flag and two additional forms.
#[inline]
fn scatter<C: Coefficient>(code: &mut &[u32], work: &mut [C], weight: C) -> bool {
    let header = code[0];
    let (indices, rest) = code[1..].split_at((header & !PRODUCT) as usize);
    *code = rest;
    for &i in indices {
        work[i as usize] += weight;
    }
    header & PRODUCT != 0
}

// Keep the updates in gate order. The two products are independent even
// when their inputs or outputs contribute to the same register.
#[inline(always)]
fn add_compact<C: Coefficient>(work: &mut [C], short: &[u32], g: F, l: F, r: F) {
    let (g, l, r) = (C::gate(g), C::left(l), C::right(r));
    work[(short[0] & !PRODUCT) as usize] += g;
    if short[1] & PRODUCT != 0 {
        let (sum, other) = if short[2] & PRODUCT == 0 {
            (l, r)
        } else {
            (r, l)
        };
        work[(short[1] & !PRODUCT) as usize] += g + other;
        work[(short[2] & !PRODUCT) as usize] += sum;
        if short[3] != u32::MAX {
            work[short[3] as usize] += l + r;
        }
        return;
    }
    work[short[1] as usize] += g + l + r;
    work[short[2] as usize] += l;
    work[short[3] as usize] += r;
}

// Coefficients of the previous output and the two advancing registers.
// l names the left factor, r the right. The new output always receives g.
#[inline(always)]
fn run_weights<C: Coefficient>(kind: u32, g: F, l: F, r: F) -> [C; 3] {
    let (g, l, r) = (C::gate(g), C::left(l), C::right(r));
    match kind {
        LEFT_SUM => [l + r, g + r, l],
        LEFT_FEEDBACK => [g + r, l + r, l],
        RIGHT_FEEDBACK => [g + l, l + r, r],
        COMPACT_FEEDBACK => [r, g + l + r, l],
        _ => unreachable!("only compiler-generated runs are evaluated"),
    }
}

// Read the current weight only after later definitions have contributed
// to it, including when the dependency is inside a group of four.
#[inline(always)]
fn propagate_fixed<const N: usize, C: Coefficient>(
    code: &mut &[u32],
    j: &mut usize,
    work: &mut [C],
) {
    let stride = N + 1;
    let grouped = code.len() >= 4 * stride && (1..4).all(|k| code[k * stride] == N as u32);
    let count = if grouped { 4 } else { 1 };
    let (run, rest) = code.split_at(count * stride);
    for k in 0..count {
        *j -= 1;
        let weight = work[*j];
        for s in 0..N {
            work[run[k * stride + 1 + s] as usize] += weight;
        }
    }
    *code = rest;
}

// A batch always starts at the same table index as a scalar lookup.
pub(super) trait Weights {
    fn at(&self, i: usize) -> F;

    fn four(&self, i: usize) -> [F; 4] {
        std::array::from_fn(|k| self.at(i + k))
    }

    /// The low and high tables, when the weights are factored.
    fn factored(&self) -> Option<(&[F], &[F])> {
        None
    }

    #[inline]
    fn four_factored(&self, i: usize) -> Option<([F; 4], F)> {
        let (row, high) = factored_row(self.factored()?, i);
        Some((*row.first_chunk()?, high))
    }
}

/// The low weights left in this row and their common high weight.
#[inline]
fn factored_row<'a>((low, high): (&'a [F], &[F]), i: usize) -> (&'a [F], F) {
    let width = low.len();
    (&low[i & (width - 1)..], high[i >> width.trailing_zeros()])
}

impl<T: Fn(usize) -> F> Weights for T {
    fn at(&self, i: usize) -> F {
        self(i)
    }
}

impl Block {
    pub(super) fn imports_start(&self) -> usize {
        1 + self.slots.len() + self.derived.len()
    }

    pub(super) fn work_len(&self) -> usize {
        self.imports_start() + self.imports.len()
    }

    // Gate evaluation only adds public weights, so it can run before the
    // later blocks finish. Substitution must see all their contributions.
    pub(super) fn finish(
        &self,
        work: &mut [F],
        incoming: Vec<(usize, F)>,
        mut route: impl FnMut(usize, usize, F),
    ) -> F {
        for (register, weight) in incoming {
            work[register] += weight;
        }
        self.propagate(work);
        let imports = &work[self.imports_start()..];
        for (&(owner, register), &weight) in self.imports.iter().zip(imports) {
            route(owner as usize, register as usize, weight);
        }
        work[0]
    }

    pub(super) fn evaluate<C: Coefficient>(
        &self,
        work: &mut [C],
        gate: &impl Weights,
        product: &impl Weights,
    ) {
        self.evaluate_at(work, gate, product, self.gate, self.product);
    }

    // A block reads consecutive weights even when its first gate and
    // product have moved in the aligned tables.
    pub(super) fn evaluate_at<C: Coefficient>(
        &self,
        work: &mut [C],
        gate: &impl Weights,
        product: &impl Weights,
        mut i: usize,
        mut p: usize,
    ) {
        for page in self.gates.iter() {
            let mut code = &page[..];
            while !code.is_empty() {
                if code[0] == PRODUCT {
                    let count = code[1] as usize;
                    let kind = code[2];
                    let out = code[3] as usize;
                    let a = code[4] as usize;
                    let sum = code[5] as usize;
                    assert!(
                        work.len() >= out + count
                            && work.len() >= a + count
                            && work.len() >= sum + count
                    );
                    if count >= 8
                        && let Ok(destinations) = work.get_disjoint_mut([
                            out - 1..out - 1 + count,
                            a..a + count,
                            sum..sum + count,
                        ])
                        && let Some(previous) =
                            C::apply_carry_run(destinations, kind, gate, product, i, p)
                    {
                        work[out + count - 1] += previous;
                        i += count;
                        p += count;
                        code = &code[6..];
                        continue;
                    }
                    // Merge each output weight into the next carry update.
                    // The first carry and the final output occur just once.
                    let mut previous = C::gate(F::ZERO);
                    let paired = count / 4 * 4;
                    for base in (0..paired).step_by(4) {
                        let (gs, ls, rs) = if crate::binary_field::opt_f_enabled()
                            && let (Some((glo, ghi)), Some((llo, lhi))) = (
                                gate.four_factored(i + base),
                                product.four_factored(p + base),
                            ) {
                            crate::binary_field::triple_products_4(glo, ghi, llo, lhi)
                        } else {
                            let gs = gate.four(i + base);
                            let ls = product.four(p + base);
                            let rs = independent_products(gs, ls);
                            (gs, ls, rs)
                        };
                        for n in 0..4 {
                            let k = base + n;
                            let [carry, x, s] = run_weights::<C>(kind, gs[n], ls[n], rs[n]);
                            work[out - 1 + k] += previous + carry;
                            previous = C::gate(gs[n]);
                            work[a + k] += x;
                            work[sum + k] += s;
                        }
                    }
                    for k in paired..count {
                        let g = gate.at(i + k);
                        let l = product.at(p + k);
                        let r = g * l;
                        let [carry, x, s] = run_weights::<C>(kind, g, l, r);
                        work[out - 1 + k] += previous + carry;
                        previous = C::gate(g);
                        work[a + k] += x;
                        work[sum + k] += s;
                    }
                    work[out + count - 1] += previous;
                    i += count;
                    p += count;
                    code = &code[6..];
                    continue;
                }
                // Only pair single compact instructions. A run or a
                // generic instruction can also start at the next word.
                if code.len() >= 8 && code[0] > PRODUCT && code[4] > PRODUCT {
                    let g = [gate.at(i), gate.at(i + 1)];
                    let l = [product.at(p), product.at(p + 1)];
                    let r = independent_products(g, l);
                    add_compact(work, &code[..4], g[0], l[0], r[0]);
                    add_compact(work, &code[4..8], g[1], l[1], r[1]);
                    i += 2;
                    p += 2;
                    code = &code[8..];
                    continue;
                }
                let g = gate.at(i);
                i += 1;
                if code[0] & PRODUCT != 0 {
                    let l = product.at(p);
                    p += 1;
                    let (short, rest) = code.split_at(4);
                    add_compact(work, short, g, l, l * g);
                    code = rest;
                    continue;
                }
                work[code[0] as usize] += C::gate(g);
                code = &code[1..];
                if scatter(&mut code, work, C::gate(g)) {
                    let l = product.at(p);
                    p += 1;
                    scatter(&mut code, work, C::left(l));
                    scatter(&mut code, work, C::right(l * g));
                }
            }
        }
    }

    pub(super) fn propagate<C: Coefficient>(&self, work: &mut [C]) {
        let mut j = self.imports_start();
        for page in self.definitions.iter() {
            let mut code = &page[..];
            while !code.is_empty() {
                match code[0] {
                    header if header & RUN != 0 => {
                        let count = code[1] as usize;
                        let (ends, rest) = code[2..].split_at((header & !RUN) as usize);
                        let (below, tail) = work.split_at_mut(j - count);
                        let (source, above) = tail.split_at_mut(count);
                        for &last in ends {
                            let end = last as usize + 1;
                            let dest = if end <= j {
                                &mut below[end - count..end]
                            } else {
                                &mut above[end - j - count..end - j]
                            };
                            for (dst, src) in dest.iter_mut().zip(source.iter()) {
                                *dst += *src;
                            }
                        }
                        j -= count;
                        code = rest;
                    }
                    2 => propagate_fixed::<2, _>(&mut code, &mut j, work),
                    3 => propagate_fixed::<3, _>(&mut code, &mut j, work),
                    4 => propagate_fixed::<4, _>(&mut code, &mut j, work),
                    6 => propagate_fixed::<6, _>(&mut code, &mut j, work),
                    _ => {
                        j -= 1;
                        scatter(&mut code, work, work[j]);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::BinaryCircuit;
    #[test]
    fn repeated_blocks_share_code_but_route_to_distinct_inputs() {
        let mut builder = BinaryCircuit::builder().with_aligned_projection();
        let xs: Vec<_> = (0..10).map(|_| builder.input().unwrap()).collect();
        let y = builder.input().unwrap();
        for x in xs {
            builder.projection_boundary();
            let mut state = x;
            for _ in 0..65 {
                let pair = builder.xor(&state, &y).unwrap();
                let bit = builder.derive(pair).unwrap();
                state = builder.and(&bit, &y).unwrap();
            }
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        assert!(plan.is_aligned());
        let first = &plan.blocks[1];
        assert!(!first.definitions.is_empty());
        for b in &plan.blocks[2..] {
            assert!(std::sync::Arc::ptr_eq(&first.gates, &b.gates));
            assert!(std::sync::Arc::ptr_eq(&first.definitions, &b.definitions));
            assert_ne!(first.imports, b.imports);
        }
        // Only the first gate reads the imported x. A contribution to
        // its left factor must reach exactly that input.
        let (slots, _) = plan.project(|_| F::ZERO, |p| F::from_bits(p as u128 + 1));
        let inputs: Vec<_> = slots.ordered().flatten().take(10).copied().collect();
        assert_eq!(
            inputs,
            (0..10)
                .map(|i| F::from_bits(65 * i + 1))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn parallel_projection_reads_uneven_blocks_in_slot_order() {
        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        builder.projection_boundary();
        builder.assign(x.clone(), None).unwrap();
        builder.assign(x.clone(), None).unwrap();
        builder.projection_boundary();
        builder.assign(x, None).unwrap();
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();

        // Force a short final batch even in a build with only one worker.
        let (slots, constant) = plan.parallel(&|i| F::from_bits(1 << i), &|_| unreachable!(), 2);
        assert_eq!(constant, F::ZERO);
        assert_eq!(slots.len(), circuit.bits);
        let weights: Vec<_> = slots.ordered().flatten().map(|w| w.bits()).collect();
        // Each output contributes its gate weight back to x.
        assert_eq!(weights, [7, 1, 2, 4]);
    }

    #[test]
    fn finished_slots_receive_same_batch_and_later_contributions() {
        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let y = builder.input().unwrap();
        let z = builder.input().unwrap();
        builder.projection_boundary();

        // This block has no output slots. It must see all contributions to
        // both definitions before sending their weights back to x, y and z.
        let xy = builder.derive(x.clone().xor(&y).unwrap()).unwrap();
        let yz = builder.derive(y.xor(&z).unwrap()).unwrap();
        builder.projection_boundary();
        builder.assign(xy.clone(), None).unwrap();
        builder.assign(yz, None).unwrap();
        builder.assign(x, None).unwrap();
        builder.projection_boundary();
        builder.assign(xy, None).unwrap();

        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        // The input and both gate blocks can finish together. The derived
        // block must follow them, even when there is room in the first batch.
        let batches = &plan.schedule(4).batches;
        assert_eq!(batches[0].len(), 3);
        assert_eq!(batches[1], [1]);
        for width in [2, 4, 8] {
            let (slots, constant) =
                plan.parallel(&|i| F::from_bits(1 << i), &|_| unreachable!(), width);
            assert_eq!(constant, F::ZERO);
            let weights: Vec<_> = slots.ordered().flatten().map(|w| w.bits()).collect();
            assert_eq!(weights, [1 ^ 8 ^ 4, 1 ^ 8 ^ 2, 2, 1, 2, 4, 8]);
        }
    }

    #[test]
    #[cfg(feature = "multicore")]
    fn concurrent_projections_share_schedules_and_use_separate_weights() {
        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let mut previous = x.clone();
        for _ in 0..64 {
            builder.projection_boundary();
            let sum = builder.derive(previous.xor(&x).unwrap()).unwrap();
            builder.assign(sum.clone(), None).unwrap();
            previous = sum;
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let run = |width, seed: u128| {
            let gate = |i: usize| F::from_bits(seed + i as u128);
            let (slots, constant) = plan.parallel(&gate, &|_| unreachable!(), width);
            (
                slots.ordered().flatten().copied().collect::<Vec<_>>(),
                constant,
            )
        };
        let (first, second) = crate::multicore::join(|| run(4, 1), || run(4, 123));
        assert_ne!(first, second);
        assert_eq!(first, run(2, 1));
        assert_eq!(second, run(16, 123));
        assert!(std::ptr::eq(plan.schedule(4), plan.schedule(4)));
    }

    #[test]
    fn reused_lanes_keep_earlier_outputs_across_empty_slot_ranges() {
        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let y = builder.input().unwrap();
        let mut expected = vec![0_u128; 2];
        builder.projection_boundary();
        for i in 0..19 {
            let sum = builder.derive(x.clone().xor(&y).unwrap()).unwrap();
            if i % 3 != 1 {
                builder.projection_boundary();
            }
            for _ in 0..1 + i % 3 {
                let weight = 1_u128 << (expected.len() - 2);
                builder.assign(sum.clone(), None).unwrap();
                expected[0] ^= weight;
                expected[1] ^= weight;
                expected.push(weight);
            }
            builder.projection_boundary();
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        for width in [2, 3, 4, 8] {
            let (slots, constant) =
                plan.parallel(&|i| F::from_bits(1 << i), &|_| unreachable!(), width);
            assert_eq!(constant, F::ZERO);
            assert_eq!(slots.len(), expected.len());
            let weights: Vec<_> = slots.ordered().flatten().map(|w| w.bits()).collect();
            assert_eq!(weights, expected);
        }
    }

    #[test]
    fn shared_sum_and_shortened_definition_preserve_every_coefficient() {
        use crate::BinaryWire;
        let mut builder = BinaryCircuit::builder();
        let xs: Vec<_> = (0..12).map(|_| builder.input().unwrap()).collect();
        let shared = xs[1..8]
            .iter()
            .fold(BinaryWire::constant(false), |a, b| a.xor(b).unwrap());
        let old = BinaryWire::constant(true)
            .xor(&xs[0])
            .unwrap()
            .xor(&shared)
            .unwrap()
            .xor(&xs[8])
            .unwrap();
        builder.derive(old).unwrap();
        let left = xs[9].clone().xor(&shared).unwrap().xor(&xs[10]).unwrap();
        let right = xs[9].clone().xor(&xs[11]).unwrap();
        builder
            .assign(xs[9].clone(), Some([left.clone(), right]))
            .unwrap();
        let sum = builder.derive(left.xor(&xs[11]).unwrap()).unwrap();
        builder.assign(sum, None).unwrap();
        builder.projection_boundary();
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let b = &plan.blocks[0];
        assert_ne!(b.gates[0][1] & PRODUCT, 0);
        assert!(b.definitions[0][0] < 10);
        let (slots, constant) = plan.project(|i| F::from_bits([2, 8][i]), |_| F::from_bits(4));
        assert_eq!(constant, F::ZERO);
        let actual: Vec<_> = slots.ordered().flatten().map(|x| x.bits()).collect();
        // The right weight is 2 * 4. Its contribution to the carry
        // cancels the second gate's weight.
        assert_eq!(actual, [0, 12, 12, 12, 12, 12, 12, 12, 0, 6, 12, 0, 2, 8]);
    }

    #[test]
    fn consecutive_carries_match_single_gates_across_pages() {
        let mut builder = BinaryCircuit::builder();
        let inputs: Vec<_> = (0..136).map(|_| builder.input().unwrap()).collect();
        let mut carry = inputs[135].clone();
        for i in 0..67 {
            let a = inputs[i].clone();
            let left = a
                .clone()
                .xor(&inputs[i + 67])
                .unwrap()
                .xor(&inputs[134])
                .unwrap();
            let right = a.clone().xor(&carry).unwrap();
            builder.derive(left.clone().xor(&carry).unwrap()).unwrap();
            carry = builder.assign(a, Some([left, right])).unwrap();
        }
        builder.assign(carry, None).unwrap();
        builder.projection_boundary();
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let b = &plan.blocks[0];
        assert_eq!(&b.gates[0][..2], &[PRODUCT, 64]);
        assert_eq!(&b.gates[1][..2], &[PRODUCT, 3]);

        // Recover each lane from one traversal, including the constant
        // and the derived registers after reverse substitution.
        let g = |i: usize| F::from_bits((i + 19) as u128);
        let l = |i: usize| F::from_bits((i * 7 + 11) as u128);
        let mut together = vec![Components([F::ZERO; 3]); b.work_len()];
        b.evaluate(&mut together, &g, &l);
        b.propagate(&mut together);
        for (x, y) in [
            (F::ZERO, F::ONE),
            (F::ONE, F::ZERO),
            (F::from_bits(13), F::from_bits(37)),
        ] {
            let mut scalar = vec![F::ZERO; b.work_len()];
            b.evaluate(&mut scalar, &|i| x * g(i), &|i| y * l(i));
            b.propagate(&mut scalar);
            for (Components([a, d, c]), expected) in together.iter().copied().zip(scalar) {
                assert_eq!(a * x + d * y + c * x * y, expected);
            }
        }
        let mut actual = vec![F::ONE; b.work_len()];
        let mut expected = actual.clone();
        let g = |i: usize| F::from_bits((i + 17) as u128);
        let l = |i: usize| F::from_bits((i * 3 + 7) as u128);
        b.evaluate(&mut actual, &g, &l);
        for i in 0..67 {
            let k = i as u32;
            let single = [PRODUCT | (137 + k), PRODUCT | (1 + k), 205 + k, 136 + k];
            add_compact(&mut expected, &single, g(i), l(i), g(i) * l(i));
        }
        expected[204] += g(67);
        expected[203] += g(67);
        assert_eq!(actual, expected);
    }

    #[test]
    fn carry_at_end_of_sum_keeps_the_constant_in_the_left_factor() {
        use crate::BinaryWire;
        let mut builder = BinaryCircuit::builder();
        let a = builder.input().unwrap();
        let b = builder.input().unwrap();
        let c = builder.input().unwrap();
        let rest = BinaryWire::constant(true).xor(&b).unwrap();
        let lhs = a.clone().xor(&rest).unwrap();
        let rhs = a.clone().xor(&c).unwrap();
        builder
            .derive(rest.xor(&c).unwrap().xor(&a).unwrap())
            .unwrap();
        builder.assign(a, Some([lhs, rhs])).unwrap();
        builder.projection_boundary();
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        assert_eq!(plan.blocks[0].gates[0].len(), 4);
        let (slots, constant) = plan.project(|_| F::from_bits(2), |_| F::from_bits(4));
        assert_eq!(constant.bits(), 4);
        let actual: Vec<_> = slots.ordered().flatten().map(|x| x.bits()).collect();
        assert_eq!(actual, [2 ^ 4 ^ 8, 4, 8, 2]);
    }

    #[test]
    fn swapped_sum_and_first_bit_preserve_both_factor_weights() {
        use crate::BinaryWire;
        let mut builder = BinaryCircuit::builder();
        let a = builder.input().unwrap();
        let b = builder.input().unwrap();
        let c = builder.input().unwrap();
        let rest = BinaryWire::constant(true).xor(&b).unwrap();
        let rhs = a.clone().xor(&rest).unwrap();
        builder
            .derive(c.clone().xor(&rest).unwrap().xor(&a).unwrap())
            .unwrap();
        builder.derive(rhs.clone()).unwrap();
        builder
            .assign(a.clone(), Some([a.clone().xor(&c).unwrap(), rhs.clone()]))
            .unwrap();
        builder.assign(a.clone(), Some([rhs, a])).unwrap();
        builder.projection_boundary();
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let code = &plan.blocks[0].gates[0];
        assert_eq!(code.len(), 8);
        assert_ne!(code[2] & PRODUCT, 0);
        assert_eq!(code[7], u32::MAX);
        let (slots, constant) =
            plan.project(|i| F::from_bits([2, 16][i]), |i| F::from_bits([4, 32][i]));
        // The first gate adds 4 to c and 8 to b. Only the second
        // gate's left factor contributes to b, with weight 32.
        assert_eq!(constant.bits(), 8 ^ 32);
        let actual: Vec<_> = slots.ordered().flatten().map(|x| x.bits()).collect();
        assert_eq!(actual, [2 ^ 4 ^ 8 ^ 16 ^ 32 ^ 512, 8 ^ 32, 4, 2, 16]);
    }

    #[test]
    fn carry_runs_match_scalar_updates_across_rows_and_tails() {
        use super::super::aligned::Table;

        let entries = |seed| {
            (0..16)
                .map(|i| F::from_bits((seed as u128 * (i + 1)).rotate_left(17 * i as u32)))
                .collect::<Vec<_>>()
        };
        let (glo, ghi, llo, lhi) = (entries(3), entries(5), entries(7), entries(11));
        let gate = Table(&glo[..8], &ghi);
        let product = Table(&llo, &lhi);
        for kind in [LEFT_SUM, LEFT_FEEDBACK, RIGHT_FEEDBACK, COMPACT_FEEDBACK] {
            for count in [8, 9, 18, 33] {
                for (i, p) in [(0, 0), (3, 5), (7, 15)] {
                    for a in [40, 4] {
                        let block = Block {
                            slots: 0..110,
                            derived: 0..0,
                            gate: 0,
                            product: 0,
                            imports: vec![],
                            shape: Default::default(),
                            gates: [vec![PRODUCT, count, kind, 2, a, 76].into()].into(),
                            definitions: [].into(),
                            hidden_start: 0,
                            hidden_len: 0,
                            layered: [].into(),
                        };
                        let mut expected: Vec<_> = (0..block.work_len())
                            .map(|j| F::from_bits(j as u128))
                            .collect();
                        let mut actual = expected.clone();
                        for k in 0..count as usize {
                            let g = gate.at(i + k);
                            let l = product.at(p + k);
                            let [carry, x, sum] = run_weights::<F>(kind, g, l, g * l);
                            expected[1 + k] += carry;
                            expected[2 + k] += g;
                            expected[a as usize + k] += x;
                            expected[76 + k] += sum;
                        }
                        block.evaluate_at(&mut actual, &gate, &product, i, p);
                        assert_eq!(
                            actual, expected,
                            "kind={kind} count={count} i={i} p={p} a={a}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn shifted_definitions_preserve_imports_overlaps_and_dependencies() {
        // Four sources can be read together. A longer run would
        // overwrite a source that still needs to be read.
        for count in 1..=12 {
            let mut raw = Vec::new();
            let end = 18 + count;
            for i in (18..end).rev() {
                raw.extend([3, i - 4, i - 5, i + count]);
            }
            let mut code = Vec::new();
            super::super::compile::encode_runs(&raw, end as usize, &mut code);
            if count >= 4 {
                assert_eq!(&code[..2], &[RUN | 3, 4]);
            }
            let block = Block {
                hidden_start: 0,
                hidden_len: 0,
                layered: Vec::new().into(),
                slots: 0..17,
                gate: 0,
                product: 0,
                derived: 0..count as usize,
                imports: vec![(0, 1); count as usize],
                gates: [].into(),
                definitions: [code.into()].into(),
                shape: Default::default(),
            };
            let mut expected: Vec<_> = (0..end + count).map(|i| F::from_bits(1 << i)).collect();
            let mut actual = expected.clone();
            for (k, row) in raw.as_chunks::<4>().0.iter().enumerate() {
                let weight = expected[end as usize - k - 1];
                for &dst in &row[1..] {
                    expected[dst as usize] += weight;
                }
            }
            block.propagate(&mut actual);
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn grouped_xors_read_updated_weights_across_runs_and_tails() {
        for arity in [2, 3, 4, 6] {
            for count in 1..=9 {
                let mut forms = Vec::new();
                // Each definition contributes to the very next weight read.
                for k in (0..count).rev() {
                    forms.push(arity);
                    forms.push(8 + k);
                    forms.extend(0..arity - 1);
                }
                let block = Block {
                    hidden_start: 0,
                    hidden_len: 0,
                    layered: Vec::new().into(),
                    slots: 0..5,
                    gate: 0,
                    product: 0,
                    derived: 0..count as usize + 3,
                    imports: vec![],
                    gates: [].into(),
                    definitions: [forms.into(), vec![5, 0, 1, 2, 3, 4, 1, 2, 0].into()].into(),
                    shape: Default::default(),
                };
                let mut reference: Vec<_> =
                    (0..9 + count).map(|i| F::from_bits(1_u128 << i)).collect();
                let mut grouped = reference.clone();
                let mut j = reference.len();
                for page in block.definitions.iter() {
                    let mut code = &page[..];
                    while !code.is_empty() {
                        j -= 1;
                        let w = reference[j];
                        scatter(&mut code, &mut reference, w);
                    }
                }
                block.propagate(&mut grouped);
                assert_eq!(grouped, reference);
            }
        }
    }

    #[test]
    fn paired_gates_match_scalar_updates_across_pages_and_tails() {
        use crate::BinaryWire;

        let gate = |i: usize| F::from_bits((1 << (i % 128)) ^ (17 * i as u128 + 3));
        let product = |i: usize| F::from_bits(u128::MAX - 37 * i as u128);
        for count in [1, 2, 3, 63, 64, 65, 127, 128, 129] {
            for mixed in [false, true] {
                let mut builder = BinaryCircuit::builder();
                let a = builder.input().unwrap();
                let mut tail = builder.input().unwrap();
                let c = builder.input().unwrap();
                // Register zero is the constant, then a, tail, c and the outputs.
                let mut expected = vec![F::ZERO; count + 4];
                let mut previous = 2;
                let mut p = 0;
                for i in 0..count {
                    let g = gate(i);
                    expected[i + 4] += g;
                    if mixed && i % 11 == 3 {
                        // A linear gate advances only the gate index.
                        expected[0] += g;
                        tail = builder.assign(BinaryWire::constant(true), None).unwrap();
                    } else {
                        let l = product(p);
                        let r = l * g;
                        p += 1;
                        expected[previous] += l;
                        expected[3] += r;
                        if mixed && i % 11 == 5 {
                            tail = builder.and(&tail, &c).unwrap();
                        } else {
                            // a + (a + tail)(a + c), sharing a and c across pairs.
                            expected[1] += g + l + r;
                            let left = a.clone().xor(&tail).unwrap();
                            let right = a.clone().xor(&c).unwrap();
                            tail = builder.assign(a.clone(), Some([left, right])).unwrap();
                        }
                    }
                    previous = i + 4;
                }
                builder.projection_boundary();
                let circuit = builder.build().unwrap();
                let block = &circuit.projection.as_ref().unwrap().blocks[0];
                assert_ne!(block.gates[0][0] & PRODUCT, 0);
                let mut actual = vec![F::ZERO; block.work_len()];
                block.evaluate(&mut actual, &gate, &product);
                assert_eq!(actual, expected, "gates {count}, mixed {mixed}");
            }
        }
    }

    #[test]
    fn in_place_projection_matches_separate_scratch_and_output() {
        use crate::BinaryWire;

        let mut builder = BinaryCircuit::builder();
        let x = builder.input().unwrap();
        let mut tail = builder.input().unwrap();
        builder.projection_boundary();
        // Alternate long and short blocks. Each derived-only block sends
        // weights across the boundary without consuming any output slots.
        for width in [1, 65, 2, 127, 3, 64, 1] {
            let mixed = builder.derive(x.clone().xor(&tail).unwrap()).unwrap();
            builder.projection_boundary();
            builder.projection_boundary();
            for _ in 0..width {
                let linear = mixed.clone().xor(&BinaryWire::constant(true)).unwrap();
                tail = builder.assign(linear, Some([tail, x.clone()])).unwrap();
            }
            builder.projection_boundary();
        }
        let circuit = builder.build().unwrap();
        let plan = circuit.projection.as_ref().unwrap();
        let gate = |i: usize| F::from_bits(19 * i as u128 + 1);
        let product = |i: usize| F::from_bits(u128::MAX - i as u128);

        // Use the old layout. Every block gets fresh scratch registers and
        // copies just its committed slots to their natural circuit positions.
        let mut expected = vec![F::ZERO; circuit.bits];
        let mut pending = vec![Vec::new(); plan.blocks.len()];
        let mut constant = F::ZERO;
        for (i, block) in plan.blocks.iter().enumerate().rev() {
            let mut work = vec![F::ZERO; block.work_len()];
            block.evaluate(&mut work, &gate, &product);
            let incoming = std::mem::take(&mut pending[i]);
            constant += block.finish(&mut work, incoming, |owner, register, weight| {
                pending[owner].push((register, weight));
            });
            expected[block.slots.clone()].copy_from_slice(&work[1..1 + block.slots.len()]);
        }

        let check = || {
            assert_eq!(crate::multicore::current_num_threads(), 1);
            let (slots, actual) = plan.project(gate, product);
            assert_eq!(actual, constant);
            assert_eq!(slots.len(), expected.len());
            assert_eq!(
                slots.ordered().flatten().copied().collect::<Vec<_>>(),
                expected
            );
        };
        #[cfg(feature = "multicore")]
        maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap()
            .install(check);
        #[cfg(not(feature = "multicore"))]
        check();
    }
}
