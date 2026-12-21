//! Interleave repeated blocks over the low coordinates of both sumchecks.
//! Only the index assignments are part of the key. All weights are proof-local.

pub(super) mod slots;
use super::{Plan, ProjectedSlots};
use crate::plonk::hinoki::{
    binary_field::{F128 as F, ProductSum},
    transcript::BufferedHasher,
};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, Default)]
struct Position {
    gate: usize,
    product: usize,
    width: usize,
    lane: usize,
    group: usize,
}

#[derive(Debug)]
pub(super) struct Layout {
    positions: Vec<Position>,
    groups: Vec<usize>,
    gates: usize,
    products: usize,
}

impl Plan {
    pub(super) fn grouped(&self, i: usize) -> bool {
        self.alignment
            .as_ref()
            .is_some_and(|a| a.positions[i].width > 1)
    }

    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn aligned_counts(
        &self,
    ) -> Option<(usize, usize)> {
        self.alignment
            .as_ref()
            .map(|layout| (layout.gates, layout.products))
    }

    pub(in crate::plonk::hinoki) fn is_aligned(&self) -> bool {
        self.alignment.is_some()
    }

    /// Groups formed, blocks in them, and the witness slots of those blocks.
    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn alignment_counts(&self) -> [usize; 3] {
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

    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn align(
        &mut self,
        gates: usize,
        products: usize,
    ) {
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
                b.gates.as_ptr(),
                b.definitions.as_ptr(),
            );
            candidates.entry(key).or_default().push(i);
        }
        let mut runs = vec![];
        for members in candidates.values() {
            let mut rest = &members[..];
            while rest.len() >= 8 {
                let width = 1 << rest.len().min(64).ilog2();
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
                };
            }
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
            gates,
            products,
        });
    }

    pub(in crate::plonk::hinoki::circuit::binary_circuit) fn absorb_alignment(
        &self,
        hash: &mut BufferedHasher<'_>,
    ) {
        if let Some(layout) = &self.alignment {
            hash.update(b"hinoki-interleaved-projections-v1");
            hash.update(&(self.blocks.len() as u64).to_le_bytes());
            for (b, p) in self.blocks.iter().zip(&layout.positions) {
                for value in [b.gate, b.product, p.gate, p.product, p.width, p.lane] {
                    hash.update(&(value as u64).to_le_bytes());
                }
            }
        }
    }

    // Only the prover needs dense maps, from construction order to
    // sumcheck order. The verifier uses the compact positions directly.
    pub(in crate::plonk::hinoki) fn permutations(&self) -> Option<[Vec<u32>; 2]> {
        let layout = self.alignment.as_ref()?;
        let mut g = Vec::with_capacity(layout.gates);
        let mut l = Vec::with_capacity(layout.products);
        for (i, (b, p)) in self.blocks.iter().zip(&layout.positions).enumerate() {
            let next = self.blocks.get(i + 1);
            let indices = |start: usize, len: usize| {
                (0..len).map(move |j| (start + p.lane + j * p.width) as u32)
            };
            g.extend(indices(
                p.gate,
                next.map_or(layout.gates, |b| b.gate) - b.gate,
            ));
            l.extend(indices(
                p.product,
                next.map_or(layout.products, |b| b.product) - b.product,
            ));
        }
        Some([g, l])
    }
}

// Factored equality weights with an optional common scale on the high side.
#[derive(Clone, Copy)]
struct Table<'a>(&'a [F], &'a [F]);
impl Table<'_> {
    #[inline]
    fn at(self, i: usize) -> F {
        let width = self.0.len();
        debug_assert!(width.is_power_of_two());
        self.0[i & (width - 1)] * self.1[i >> width.trailing_zeros()]
    }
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

struct Template {
    components: [Vec<F>; 3],
    scales: Vec<[F; 3]>,
}

impl Plan {
    pub(in crate::plonk::hinoki) fn aligned_project(
        &self,
        g: (&[F], &[F]),
        l: (&[F], &[F]),
        order: Option<&slots::SlotOrder>,
    ) -> Option<(ProjectedSlots<'_>, F)> {
        let layout = self.alignment.as_ref()?;
        let gates = Table(g.0, g.1);
        let products = Table(l.0, l.1);
        let templates: Vec<_> = layout
            .groups
            .iter()
            .map(|&i| {
                let b = &self.blocks[i];
                let p = layout.positions[i];
                let (gs, gl) = gates.split(p.width);
                let (ls, ll) = products.split(p.width);
                let scales = gs.into_iter().zip(ls).map(|(x, y)| [x, y, x * y]).collect();
                let gate = |j| Table(&gl, g.1).at(p.gate / p.width + (j - b.gate));
                let product = |j| Table(&ll, l.1).at(p.product / p.width + (j - b.product));
                // Use separate instantiations so each linear evaluation
                // eliminates the other leg and all bilinear products.
                let mut components: [Vec<F>; 3] =
                    std::array::from_fn(|_| vec![F::ZERO; b.work_len()]);
                b.evaluate(&mut components[0], &gate, &|_| F::ZERO);
                b.evaluate(&mut components[1], &|_| F::ZERO, &product);
                b.evaluate(&mut components[2], &gate, &product);
                for work in &mut components {
                    b.propagate(work);
                    work.copy_within(b.imports_start().., 1 + b.slots.len());
                    work.truncate(1 + b.slots.len() + b.imports.len());
                }
                // Subtracting both linear terms from the joint evaluation
                // leaves the bilinear part. Subtraction is XOR in this field.
                let [a, b, c] = &mut components;
                for ((z, &x), &y) in c.iter_mut().zip(a.iter()).zip(b.iter()) {
                    *z += x + y
                }
                Template { components, scales }
            })
            .collect();

        let prefix = order.map_or(0, |o| o.prefix);
        let mut buffer = vec![F::ZERO; self.blocks.last()?.slots.end - prefix];
        let mut end = buffer.len();
        let mut offsets = vec![0; self.blocks.len()];
        let mut updates = Vec::new();
        let mut pending = vec![vec![]; self.blocks.len()];
        let mut constant = F::ZERO;
        let mut scratch = vec![];
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let p = layout.positions[i];
            let n = b.slots.len();
            if p.width == 1 || order.is_none() {
                end -= n;
            }
            offsets[i] = end;
            if p.width == 1 {
                scratch.clear();
                scratch.resize(b.work_len(), F::ZERO);
                b.evaluate(&mut scratch, &|j| gates.at(p.gate + (j - b.gate)), &|j| {
                    products.at(p.product + (j - b.product))
                });
                constant += b.finish(i, &mut scratch, &mut pending);
                buffer[end..end + n].copy_from_slice(&scratch[1..1 + n]);
                continue;
            }
            let t = &templates[p.group];
            let [x, y, z] = t.scales[p.lane];
            let [a, d, c] = &t.components;
            let combine = |j: usize| {
                let mut sum = ProductSum::default();
                sum.add(a[j], x);
                sum.add(d[j], y);
                sum.add(c[j], z);
                sum.sum()
            };
            constant += combine(0);
            if order.is_some() {
                if !pending[i].is_empty() {
                    updates.push((i, std::mem::take(&mut pending[i])));
                }
            } else {
                let output = &mut buffer[end..end + n];
                for (j, w) in output.iter_mut().enumerate() {
                    *w = combine(j + 1)
                }
                for (register, weight) in std::mem::take(&mut pending[i]) {
                    output[register - 1] += weight;
                }
            }
            for (j, &(owner, r)) in b.imports.iter().enumerate() {
                pending[owner].push((r, combine(1 + n + j)));
            }
        }
        assert_eq!(end, 0);
        Some((
            ProjectedSlots {
                plan: self,
                buffer,
                offsets: Some(std::borrow::Cow::Owned(offsets)),
                shared: order.map(|_| slots::Shared { templates, updates }),
            },
            constant,
        ))
    }
}
