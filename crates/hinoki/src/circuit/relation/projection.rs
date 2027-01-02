//! Shared products for a verification-only relation.
//!
//! Within each degree, align the distinct slots of the early factors
//! in order of first use. The last factor has a separate list because
//! only that factor carries the equation weight. Two products share a
//! template iff these normalized instructions agree, including all
//! coefficients. The original product row, equation and concrete slots
//! remain inputs to every application, even for noncontiguous copies.

use super::{Coefficient, Fp, ProductRun, Relation, Var, Words, offset, span};
use alloc::vec::Vec;
use ff::Field;
use std::collections::HashMap;

#[derive(Default, PartialEq, Eq, Hash)]
struct Shape {
    // (destination, factor, coefficient) for the early factors.
    early: Vec<(u32, u32, Coefficient)>,
    last: Vec<Coefficient>,
}

pub(crate) struct Template {
    shape: Shape,
    coefficient: Coefficient,
    width: usize,
    // Each row is [product, equation, early slots..., last slots...].
    rows: Vec<u32>,
}

impl Template {
    fn compile(relation: &Relation, run: ProductRun<'_>) -> Vec<Self> {
        let mut groups = HashMap::new();
        let mut seen = HashMap::new();
        let mut row = Vec::new();
        for (index, (product, forms)) in run.iter().enumerate() {
            seen.clear();
            row.clear();
            row.extend([offset(index), product.equation]);
            let mut shape = Shape::default();
            for (factor, form) in forms.enumerate() {
                for &(slot, coefficient) in &relation.terms[span(&form)] {
                    if factor + 1 == run.degree {
                        row.push(slot);
                        shape.last.push(coefficient);
                    } else {
                        let &mut destination = seen.entry(slot).or_insert_with(|| {
                            row.push(slot);
                            offset(row.len() - 3)
                        });
                        shape.early.push((destination, offset(factor), coefficient));
                    }
                }
            }
            let width = row.len();
            let rows: &mut Vec<u32> = groups
                .entry((shape, product.coefficient, width))
                .or_default();
            rows.extend_from_slice(&row);
        }
        let mut templates: Vec<_> = groups
            .into_iter()
            .map(|((mut shape, coefficient, width), mut rows)| {
                rows.shrink_to_fit();
                shape.early.shrink_to_fit();
                shape.last.shrink_to_fit();
                Self {
                    shape,
                    coefficient,
                    width,
                    rows,
                }
            })
            .collect();
        // Keep the order independent of the map's seed.
        templates.sort_unstable_by_key(|template| template.rows[0]);
        templates
    }

    fn bytes(&self) -> usize {
        size_of::<Self>()
            + size_of_val(self.shape.early.as_slice())
            + size_of_val(self.shape.last.as_slice())
            + size_of_val(self.rows.as_slice())
    }

    /// Give a worker about as many products as in a flat job. A job
    /// for every rare shape would allocate scatter buffers for each.
    pub(crate) fn pieces(mut templates: &[Self], size: usize) -> impl Iterator<Item = &[Self]> {
        core::iter::from_fn(move || {
            if templates.is_empty() {
                return None;
            }
            let mut rows = 0;
            let mut end = 0;
            for template in templates {
                end += 1;
                rows += template.rows.len() / template.width;
                if rows >= size {
                    break;
                }
            }
            let (piece, rest) = templates.split_at(end);
            templates = rest;
            Some(piece)
        })
    }

    /// Evaluate each early slot's combination of factor weights once,
    /// then multiply it by the equality weight of each product row.
    pub(crate) fn add<const N: usize, W: Words>(
        templates: &[Self],
        relation: &Relation,
        eq: [&[Fp]; N],
        factors: [&[Fp]; N],
        lanes: &mut [(&[Fp], &mut W); N],
    ) {
        let mut scales = Vec::new();
        for template in templates {
            let early = template.width - template.shape.last.len() - 2;
            scales.clear();
            scales.resize(early, [Fp::ZERO; N]);
            for &(destination, factor, coefficient) in &template.shape.early {
                for (scale, factors) in scales[destination as usize].iter_mut().zip(factors) {
                    *scale += relation.scaled_coefficient(coefficient, factors[factor as usize]);
                }
            }
            let last =
                factors.map(|f| relation.scaled_coefficient(template.coefficient, f[f.len() - 1]));
            for row in template.rows.chunks_exact(template.width) {
                let w = eq.map(|weights| weights[row[0] as usize]);
                let (slots, tail) = row[2..].split_at(early);
                for (&slot, scale) in slots.iter().zip(&scales) {
                    for lane in 0..N {
                        lanes[lane].1.add(slot, || {
                            if scale[lane] == Fp::ONE {
                                w[lane]
                            } else {
                                scale[lane] * w[lane]
                            }
                        });
                    }
                }
                for lane in 0..N {
                    let (equations, words) = &mut lanes[lane];
                    let weighted = w[lane] * equations[row[1] as usize] * last[lane];
                    for (&slot, &coefficient) in tail.iter().zip(&template.shape.last) {
                        words.add(slot, || relation.scaled_coefficient(coefficient, weighted));
                    }
                }
            }
        }
    }
}

impl Relation {
    pub(super) fn prepare_products(&mut self) {
        let templates: Vec<_> = self
            .product_runs()
            .map(|run| Template::compile(self, run))
            .collect();
        let linear = self.equations.iter().map(|e| e.linear.len()).sum::<usize>();
        let flat = size_of_val(self.products.as_slice())
            + size_of_val(self.factor_bounds.as_slice())
            + size_of_val(self.terms.as_slice());
        let compact = templates
            .iter()
            .flatten()
            .map(Template::bytes)
            .sum::<usize>()
            + size_of_val(templates.as_slice())
            + linear * size_of::<(Var, Coefficient)>();
        if compact >= flat {
            return;
        }

        // The equation forms and product factors originally shared an arena.
        let mut terms = Vec::with_capacity(linear);
        for equation in &mut self.equations {
            let start = offset(terms.len());
            terms.extend_from_slice(&self.terms[span(&equation.linear)]);
            equation.linear = start..offset(terms.len());
        }
        self.terms = terms;
        self.products = Vec::new();
        self.factor_bounds = Vec::new();
        self.templates = Some(templates);
    }
}
