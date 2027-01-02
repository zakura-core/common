//! Evaluate each repeated block's bytecode once for a group of proofs.
//! A proof lane here is independent of the block lanes in a template.

use super::super::execute::{Coefficient, Weight};
use super::{Components, F, Plan, ProjectedSlots, Table, Template, Templates, Weights};
use crate::{binary_field::independent_products, proof::try_lanes};
use std::{
    array::from_fn,
    ops::{Add, AddAssign, Mul},
};

#[derive(Clone, Copy)]
struct Lanes<const N: usize>([F; N]);

impl<const N: usize> Weight for Lanes<N> {
    const ZERO: Self = Self([F::ZERO; N]);
}

impl<const N: usize> Mul for Lanes<N> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        Self(independent_products(self.0, rhs.0))
    }
}

impl<const N: usize> Weights<Lanes<N>> for [Table<'_>; N] {
    #[inline(always)]
    fn at(&self, i: usize) -> Lanes<N> {
        let width = self[0].0.len();
        let low = self.map(|t| t.0[i & (width - 1)]);
        let high = self.map(|t| t.1[i >> width.trailing_zeros()]);
        Lanes(low) * Lanes(high)
    }
}

// Store components together for each proof. Propagation only uses XOR.
#[derive(Clone, Copy)]
struct Register<const M: usize, const N: usize>([Components<M>; N]);

impl<const M: usize, const N: usize> Coefficient for Register<M, N> {
    type Value = Lanes<N>;

    fn gate(x: Lanes<N>) -> Self {
        Self(x.0.map(Components::gate))
    }

    fn left(x: Lanes<N>) -> Self {
        Self(x.0.map(Components::left))
    }

    fn right(x: Lanes<N>) -> Self {
        Self(x.0.map(Components::right))
    }
}

impl<const M: usize, const N: usize> Add for Register<M, N> {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(from_fn(|i| self.0[i] + rhs.0[i]))
    }
}

impl<const M: usize, const N: usize> AddAssign for Register<M, N> {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ProjectionInput<'a> {
    pub(crate) gates: (&'a [F], &'a [F]),
    pub(crate) products: (&'a [F], &'a [F]),
    pub(crate) hidden: Option<(&'a [F], &'a [F], F, F)>,
}

impl Plan {
    pub(crate) fn project_many<const N: usize>(
        &self,
        inputs: [ProjectionInput<'_>; N],
        shared: bool,
    ) -> Option<[(ProjectedSlots<'_>, F); N]> {
        if inputs[0].hidden.is_some() {
            self.project_templates(inputs, shared, Templates::Layered)
        } else {
            self.project_templates(inputs, shared, Templates::Ordinary)
        }
    }

    fn project_templates<const M: usize, const N: usize>(
        &self,
        inputs: [ProjectionInput<'_>; N],
        shared: bool,
        store: fn(Vec<Template<M>>) -> Templates,
    ) -> Option<[(ProjectedSlots<'_>, F); N]> {
        let layout = self.alignment.as_ref()?;
        let mut templates: [_; N] = from_fn(|_| Vec::with_capacity(layout.groups.len()));
        let mut work = Vec::new();
        for &index in &layout.groups {
            let block = &self.blocks[index];
            let p = layout.positions[index];
            let tables = inputs.map(|x| {
                let hidden = x
                    .hidden
                    .filter(|_| block.hidden_len != 0)
                    .map(|(lo, hi, left, right)| (Table(lo, hi), [left, right]));
                super::super::Block::template_tables::<M>(
                    p.width,
                    Table(x.gates.0, x.gates.1),
                    Table(x.products.0, x.products.1),
                    hidden,
                )
            });
            let gates: [_; N] = from_fn(|i| Table(&tables[i].1[0], inputs[i].gates.1));
            let products: [_; N] = from_fn(|i| Table(&tables[i].1[1], inputs[i].products.1));
            work.clear();
            work.resize(block.work_len(), Register([Components([F::ZERO; M]); N]));
            block.evaluate_at(
                &mut work,
                &gates,
                &products,
                p.gate / p.width,
                p.product / p.width,
            );
            if block.hidden_len == 0 {
                block.propagate(&mut work);
            } else {
                let hidden: [_; N] =
                    from_fn(|i| Table(&tables[i].1[2], inputs[i].hidden.unwrap().1));
                block.layer_propagate(&mut work, |k, w| {
                    let q = hidden.at(p.hidden / p.width + k);
                    let mut left = Register([Components([F::ZERO; M]); N]);
                    let mut right = left;
                    for (lane, &weight) in left.0.iter_mut().zip(&q.0) {
                        lane.0[3] = weight;
                    }
                    for term in 0..3 {
                        let values = Lanes(w.0.map(|lane| lane.0[term])) * q;
                        for (lane, &value) in right.0.iter_mut().zip(&values.0) {
                            lane.0[4 + term] = value;
                        }
                    }
                    [left, right]
                });
            }
            let kept = (0..1 + block.slots.len()).chain(block.imports_start()..work.len());
            for (i, (scales, _)) in tables.into_iter().enumerate() {
                templates[i].push(Template {
                    components: kept.clone().map(|j| work[j].0[i]).collect(),
                    scales,
                    terms: if block.hidden_len == 0 { 3 } else { M },
                });
            }
        }
        // Each proof still routes its own imports and evaluates singleton blocks.
        try_lanes(inputs.into_iter().zip(templates).map(|(input, templates)| {
            let imports = if input.hidden.is_some() {
                &layout.coalesced_imports[..]
            } else {
                &[]
            };
            self.project_with(
                input.gates,
                input.products,
                shared,
                input.hidden,
                imports,
                templates,
                store,
            )
        }))
    }
}
