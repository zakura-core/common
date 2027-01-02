//! Experimental contiguous copies at fixed offsets in dyadic slabs.

use super::{
    CoalescedImports, F, Layout, Position, RegionWeights, Table, Template, TemporaryWeights,
    Weights,
};
use crate::circuit::binary_circuit::projection::{Block, Plan, execute::Components};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

type Axis = [usize; 3];

#[derive(Debug)]
pub(super) struct Slabs {
    pub(super) positions: Vec<Position>,
    pub(super) owners: Vec<Option<(usize, usize)>>,
    families: Vec<Vec<usize>>,
    strides: Vec<Axis>,
    /// Import routes in family order, using each family's copy order.
    pub(super) coalesced_imports: Vec<Option<CoalescedImports>>,
}

impl Slabs {
    pub(super) fn new(plan: &Plan, mut families: Vec<Vec<usize>>) -> (Self, Axis) {
        families.sort_unstable_by_key(|members| members[0]);
        let original = [plan.gates, plan.products, plan.temporaries];
        let count = plan.blocks.len();
        let starts = |b: &Block| [b.gate, b.product, b.hidden_start];
        let lens: Vec<Axis> = (0..count)
            .map(|i| {
                let first = starts(&plan.blocks[i]);
                let end = plan.blocks.get(i + 1).map_or(original, starts);
                std::array::from_fn(|axis| end[axis] - first[axis])
            })
            .collect();
        let mut owners = vec![None; count];
        for (family, members) in families.iter().enumerate() {
            for (lane, &i) in members.iter().enumerate() {
                assert!(owners[i].replace((family, lane)).is_none());
                assert_eq!(lens[i], lens[members[0]]);
            }
        }
        let mut positions = vec![
            Position {
                width: 1,
                ..Position::default()
            };
            count
        ];
        let mut strides = vec![[1; 3]; families.len()];
        let sizes = std::array::from_fn(|axis| {
            let ls: Vec<_> = lens.iter().map(|l| l[axis]).collect();
            let packed = (0..=original[axis].next_power_of_two().ilog2())
                .flat_map(|shift| (0..3).map(move |order| (1 << shift, order)))
                .map(|(minimum_stride, order)| pack(&ls, &families, &owners, minimum_stride, order))
                .min_by_key(|(_, _, end)| *end)
                .unwrap();
            let (starts, packed_strides, end) = packed;
            for (p, start) in positions.iter_mut().zip(starts) {
                match axis {
                    0 => p.gate = start,
                    1 => p.product = start,
                    2 => p.hidden = start,
                    _ => unreachable!(),
                }
            }
            for (s, stride) in strides.iter_mut().zip(packed_strides) {
                s[axis] = stride;
            }
            end
        });
        let coalesced_imports = families
            .iter()
            .map(|members| CoalescedImports::new(&plan.blocks, members))
            .collect();
        (
            Self {
                positions,
                owners,
                families,
                strides,
                coalesced_imports,
            },
            sizes,
        )
    }

    pub(super) fn templates(
        &self,
        plan: &Plan,
        [g, l]: [Table<'_>; 2],
        (hidden, left, right): (Table<'_>, F, F),
        kept: Option<&[Option<Vec<Components<3>>>]>,
    ) -> Vec<Template<7>> {
        let mut work = Vec::new();
        let mut others = Vec::new();
        let [mut gate_factors, mut product_factors, mut hidden_factors] =
            [BTreeMap::new(), BTreeMap::new(), BTreeMap::new()];
        self.families
            .iter()
            .zip(&self.strides)
            .enumerate()
            .map(|(family, (members, stride))| {
                let b = &plan.blocks[members[0]];
                let p = self.positions[members[0]];
                let g = gate_factors
                    .entry(stride[0])
                    .or_insert_with(|| Factors::new(g, stride[0]));
                let l = product_factors
                    .entry(stride[1])
                    .or_insert_with(|| Factors::new(l, stride[1]));
                let h = (b.hidden_len > 0).then(|| {
                    hidden_factors
                        .entry(stride[2])
                        .or_insert_with(|| Factors::new(hidden, stride[2]))
                });
                let scales = members
                    .iter()
                    .map(|&i| {
                        let p = self.positions[i];
                        Block::scales_of_lane(
                            g.scale(p.gate),
                            l.scale(p.product),
                            h.as_ref().map(|h| [h.scale(p.hidden); 2]),
                        )
                    })
                    .collect();
                let registers = || (0..1 + b.slots.len()).chain(b.imports_start()..b.work_len());
                let terms = if b.hidden_len == 0 { 3 } else { 7 };
                if let Some(first) = kept.and_then(|kept| kept[family].as_ref()) {
                    others.clear();
                    if let Some(h) = h {
                        others.resize(b.work_len(), Components([F::ZERO; 4]));
                        let table = h.local();
                        let start = p.hidden % stride[2];
                        b.layer_propagate_at(&mut others, |k, j, _| {
                            let q = table.at(start + k);
                            let scale = q * right;
                            let [x, y, z] = first[j].0.map(|term| term * scale);
                            [
                                Components([q * left, F::ZERO, F::ZERO, F::ZERO]),
                                Components([F::ZERO, x, y, z]),
                            ]
                        });
                    }
                    let components = registers()
                        .map(|j| {
                            let mut terms = [F::ZERO; 7];
                            terms[..3].copy_from_slice(&first[j].0);
                            if let Some(others) = others.get(j) {
                                terms[3..].copy_from_slice(&others.0);
                            }
                            Components(terms)
                        })
                        .collect();
                    return Template {
                        components,
                        scales,
                        terms,
                    };
                }
                work.clear();
                work.resize(b.work_len(), Components([F::ZERO; 7]));
                b.evaluate_at(
                    &mut work,
                    &g.local(),
                    &l.local(),
                    p.gate % stride[0],
                    p.product % stride[1],
                );
                if let Some(h) = h {
                    b.layer_propagate(&mut work, |k, w| {
                        let q = h.local().at(p.hidden % stride[2] + k);
                        let mut a = [F::ZERO; 7];
                        let mut b = [F::ZERO; 7];
                        a[3] = q * left;
                        let scale = q * right;
                        for (out, &term) in b[4..].iter_mut().zip(&w.0[..3]) {
                            *out = term * scale;
                        }
                        [Components(a), Components(b)]
                    });
                } else {
                    b.propagate(&mut work);
                }
                Template {
                    components: registers().map(|j| work[j]).collect(),
                    scales,
                    terms,
                }
            })
            .collect()
    }
    pub(super) fn ordinary_templates(
        &self,
        plan: &Plan,
        gates: Table<'_>,
        products: Table<'_>,
    ) -> Vec<Template<3>> {
        let mut work = Vec::new();
        let mut gate_factors = BTreeMap::new();
        let mut product_factors = BTreeMap::new();
        self.families
            .iter()
            .zip(&self.strides)
            .map(|(members, stride)| {
                let block = &plan.blocks[members[0]];
                let first = self.positions[members[0]];
                let g = gate_factors
                    .entry(stride[0])
                    .or_insert_with(|| Factors::new(gates, stride[0]));
                let l = product_factors
                    .entry(stride[1])
                    .or_insert_with(|| Factors::new(products, stride[1]));
                let scales = members
                    .iter()
                    .map(|&i| {
                        let p = self.positions[i];
                        Block::scales_of_lane(g.scale(p.gate), l.scale(p.product), None)
                    })
                    .collect();
                work.clear();
                work.resize(block.work_len(), Components([F::ZERO; 3]));
                block.evaluate_at(
                    &mut work,
                    &g.local(),
                    &l.local(),
                    first.gate % stride[0],
                    first.product % stride[1],
                );
                block.propagate(&mut work);
                let registers =
                    (0..1 + block.slots.len()).chain(block.imports_start()..block.work_len());
                Template {
                    components: registers.map(|j| work[j]).collect(),
                    scales,
                    terms: 3,
                }
            })
            .collect()
    }

    /// Pair slab components with the copy scales in witness-lane order.
    /// Move the coefficient allocation into the last group that needs it.
    pub(super) fn witness_templates<const N: usize>(
        &self,
        plan: &Plan,
        layout: &Layout,
        mut templates: Vec<Template<N>>,
    ) -> Vec<Template<N>> {
        let mut scales = vec![Vec::new(); layout.groups.len()];
        for (i, p) in layout.positions.iter().enumerate() {
            if p.width != 1 {
                let (family, copy) = self.owners[i].expect("every witness group has a slab shape");
                assert_eq!(
                    self.owners[layout.groups[p.group]].map(|(f, _)| f),
                    Some(family)
                );
                scales[p.group].push(templates[family].scales[copy]);
            }
        }
        let family_of = |i: usize| {
            self.owners[i]
                .expect("every witness group has a slab shape")
                .0
        };
        let mut last_group = vec![0; templates.len()];
        for (group, &block) in layout.groups.iter().enumerate() {
            last_group[family_of(block)] = group;
        }
        layout
            .groups
            .iter()
            .zip(scales)
            .enumerate()
            .map(|(group, (&i, scales))| {
                let family = family_of(i);
                let template = &mut templates[family];
                // The constant and imports have already been applied. Keep
                // the leading constant's index so witness slots still start
                // at one, and omit the trailing import coefficients.
                let slots = 1 + plan.blocks[i].slots.len();
                let components = if last_group[family] == group {
                    let mut owned = std::mem::take(&mut template.components);
                    owned.truncate(slots);
                    owned
                } else {
                    template.components[..slots].to_vec()
                };
                Template {
                    components,
                    scales,
                    terms: template.terms,
                }
            })
            .collect()
    }

    /// Prepare a shared row for each local product, then place each copy
    /// with its own scales. Only unrelated blocks need individual weights.
    pub(super) fn temporary_weights(
        &self,
        plan: &Plan,
        layout: &Layout,
        gates: Table<'_>,
        products: Table<'_>,
    ) -> Option<TemporaryWeights> {
        const ZERO: Components<3> = Components([F::ZERO; 3]);
        let mut gate_factors = BTreeMap::new();
        let mut product_factors = BTreeMap::new();
        let groups: Vec<_> = self
            .families
            .iter()
            .zip(&self.strides)
            .map(|(members, stride)| {
                if !members.iter().any(|&i| layout.temporary_dependencies[i]) {
                    return None;
                }
                let b = &plan.blocks[members[0]];
                let p = self.positions[members[0]];
                let g = gate_factors
                    .entry(stride[0])
                    .or_insert_with(|| Factors::new(gates, stride[0]));
                let l = product_factors
                    .entry(stride[1])
                    .or_insert_with(|| Factors::new(products, stride[1]));
                let scales: Vec<_> = members
                    .iter()
                    .map(|&i| {
                        let p = self.positions[i];
                        Block::scales_of_lane(g.scale(p.gate), l.scale(p.product), None)
                    })
                    .collect();
                let mut components = vec![ZERO; b.work_len()];
                b.evaluate_at(
                    &mut components,
                    &g.local(),
                    &l.local(),
                    p.gate % stride[0],
                    p.product % stride[1],
                );
                let mut rows = vec![[F::ZERO; 3]; b.hidden_len];
                if rows.is_empty() {
                    b.propagate(&mut components);
                } else {
                    b.layer_propagate(&mut components, |k, weight| {
                        rows[k] = weight.0;
                        [ZERO; 2]
                    });
                }
                Some((components, Arc::<[[F; 3]]>::from(rows), scales))
            })
            .collect();

        let mut regions = Vec::new();
        let mut pending = vec![Vec::new(); plan.blocks.len()];
        let mut work = Vec::new();
        for (i, b) in plan.blocks.iter().enumerate().rev() {
            if !layout.temporary_dependencies[i] {
                continue;
            }
            let p = self.positions[i];
            if let Some((family, copy)) = self.owners[i] {
                let (components, rows, scales) = groups[family].as_ref()?;
                let scales = scales[copy];
                if !rows.is_empty() {
                    regions.push((
                        p.hidden,
                        RegionWeights::SlabCopy {
                            rows: Arc::clone(rows),
                            scales,
                        },
                    ));
                }
                let imports = &components[b.imports_start()..];
                plan.route_temporary_imports(layout, b, &mut pending, |j| {
                    imports[j].scaled(&scales)
                });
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
                let mut each = vec![F::ZERO; b.hidden_len];
                b.layer_propagate(&mut work, |k, w| {
                    each[k] = w;
                    [F::ZERO; 2]
                });
                regions.push((p.hidden, RegionWeights::Each(each)));
            }
            plan.route_temporary_imports(layout, b, &mut pending, |j| work[b.imports_start() + j]);
        }

        regions.sort_unstable_by_key(|&(start, _)| start);
        let mut covered = Vec::with_capacity(2 * regions.len() + 1);
        let mut end = 0;
        for (start, weights) in regions {
            if end < start {
                covered.push((end, RegionWeights::Zero(start - end)));
            }
            end = start + weights.len();
            covered.push((start, weights));
        }
        if end < plan.temporaries {
            covered.push((end, RegionWeights::Zero(plan.temporaries - end)));
        }
        let mut result = TemporaryWeights::new(plan.temporaries, covered)?;
        result.templates = groups
            .into_iter()
            .map(|group| group.map(|(components, _, _)| components))
            .collect();
        Some(result)
    }
}

// Packing along one axis. A band has a dyadic row length. Each rectangle
// holds one shape, so the local index is identical in each of its rows.
fn pack(
    lengths: &[usize],
    families: &[Vec<usize>],
    owners: &[Option<(usize, usize)>],
    minimum_stride: usize,
    order: usize,
) -> (Vec<usize>, Vec<usize>, usize) {
    let mut bands = BTreeMap::<_, Vec<usize>>::new();
    let mut starts = vec![0; lengths.len()];
    let mut strides = vec![1; families.len()];
    for (f, members) in families.iter().enumerate() {
        let length = lengths[members[0]];
        if length > 0 {
            bands
                .entry(length.next_power_of_two().max(minimum_stride))
                .or_default()
                .push(f);
        }
    }
    let mut end = 0usize;
    let mut occupied = Vec::new();
    for (stride, mut ids) in bands.into_iter().rev() {
        end = end.next_multiple_of(stride);
        ids.sort_unstable_by_key(|&f| {
            let length = lengths[families[f][0]];
            let copies = families[f].len();
            let rank = match order {
                0 => (copies * length, length),
                1 => (copies, length),
                2 => (length, copies),
                _ => unreachable!(),
            };
            (std::cmp::Reverse(rank), f)
        });
        let mut rows = vec![BTreeSet::from([0, stride])];
        let mut spans = vec![Vec::<(usize, usize)>::new()];
        for f in ids {
            let members = &families[f];
            let length = lengths[members[0]];
            rows.resize_with(rows.len() + members.len(), || BTreeSet::from([0, stride]));
            spans.resize_with(rows.len(), Vec::new);
            // Try each place that starts immediately after another shape.
            let (row, column) = (0..=rows.len() - members.len())
                .find_map(|row| {
                    let runs = &spans[row..row + members.len()];
                    let columns: BTreeSet<_> = rows[row..row + members.len()]
                        .iter()
                        .flat_map(|r| r.iter().copied())
                        .collect();
                    columns
                        .into_iter()
                        .take_while(|&x| x + length <= stride)
                        .find(|&x| {
                            runs.iter()
                                .all(|r| r.iter().all(|&(a, b)| b <= x || x + length <= a))
                        })
                        .map(|x| (row, x))
                })
                .unwrap();
            for (j, &i) in members.iter().enumerate() {
                starts[i] = end + (row + j) * stride + column;
                occupied.push((starts[i], starts[i] + length));
                spans[row + j].push((column, column + length));
                rows[row + j].insert(column + length);
            }
            while spans.last().is_some_and(Vec::is_empty) {
                rows.pop();
                spans.pop();
            }
            strides[f] = stride;
        }
        end += rows.len() * stride;
    }
    occupied.sort_unstable();
    let mut holes = BTreeSet::new();
    let mut used = 0;
    for (a, b) in occupied {
        assert!(a >= used);
        if a > used {
            holes.insert((a - used, used));
        }
        used = b;
    }
    // Discard the unused tail of the last row, then put unrelated blocks in
    // the smallest internal gaps in which they fit.
    end = used;
    let mut singles: Vec<_> = (0..lengths.len())
        .filter(|&i| owners[i].is_none() && lengths[i] != 0)
        .collect();
    singles.sort_unstable_by_key(|&i| (std::cmp::Reverse(lengths[i]), i));
    for i in singles {
        let len = lengths[i];
        if let Some(&(free, start)) = holes.range((len, 0)..).next() {
            holes.remove(&(free, start));
            starts[i] = start;
            if free > len {
                holes.insert((free - len, start + len));
            }
        } else {
            starts[i] = end;
            end += len;
        }
    }
    (starts, strides, end)
}

// Summing over the other coordinates factors an equality table even at
// Boolean points. Keep any transcript scale in the copy factor.
struct Factors<'a> {
    local_lo: Option<Vec<F>>,
    local_hi: Vec<F>,
    low: &'a [F],
    copy: Vec<F>,
    stride: usize,
}

impl<'a> Factors<'a> {
    fn new(table: Table<'a>, stride: usize) -> Self {
        if stride <= table.0.len() {
            let (lo, scales) = table.split(stride);
            let copy = table
                .1
                .iter()
                .flat_map(|&high| scales.iter().map(move |&low| high * low))
                .collect();
            Self {
                local_lo: Some(lo),
                local_hi: vec![F::ONE],
                low: &[],
                copy,
                stride,
            }
        } else {
            let group = stride / table.0.len();
            // The high vector can have a common scale. Its total is that
            // scale, which stays in the copy factor. A zero scale gives
            // a zero copy factor and needs no normalization.
            let scale: F = table.1.iter().copied().fold(F::ZERO, |a, b| a + b);
            let (mut local_hi, copy) = Table(table.1, &[]).split(group);
            if scale != F::ZERO {
                let inverse = scale.inverse();
                for low in &mut local_hi {
                    *low *= inverse;
                }
            }
            Self {
                local_lo: None,
                local_hi,
                low: table.0,
                copy,
                stride,
            }
        }
    }

    fn local(&self) -> Table<'_> {
        Table(self.local_lo.as_deref().unwrap_or(self.low), &self.local_hi)
    }

    fn scale(&self, address: usize) -> F {
        self.copy[address / self.stride]
    }
}
