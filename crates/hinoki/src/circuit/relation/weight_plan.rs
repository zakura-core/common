//! Compile repeated forms for single-worker verifier coefficient accumulation.

use alloc::{vec, vec::Vec};

use ff::Field;

use super::{Coefficient, Fp, ProductRun, Relation, Span, offset, span};

/// The factors of a run use different projection scales. The last factor
/// additionally uses the product's equation weight and coefficient.
pub(super) struct ProductWeights {
    earlier: Vec<GroupedForms<u32>>,
    last: GroupedForms<LastWeight>,
}

#[derive(Clone, Copy)]
struct LastWeight {
    product: u32,
    equation: u32,
    coefficient: Coefficient,
}

/// Store one representative of each form and the sources of its weights.
/// A flat source table keeps the most common case of one source compact.
struct GroupedForms<W> {
    forms: Vec<(Span, u32)>,
    sources: Vec<W>,
}

impl<W: Copy> GroupedForms<W> {
    fn new(relation: &Relation, mut forms: Vec<(Span, W)>, key: impl Fn(W) -> u32) -> Self {
        let terms = |range: &Span| {
            relation.terms[span(range)]
                .iter()
                .map(|&(slot, coefficient)| (slot, coefficient.index()))
        };
        forms.sort_unstable_by(|(left, a), (right, b)| {
            terms(left)
                .cmp(terms(right))
                .then_with(|| key(*a).cmp(&key(*b)))
        });
        let mut representatives = Vec::new();
        let mut sources = Vec::with_capacity(forms.len());
        for group in forms.chunk_by(|(left, a), (right, b)| {
            relation.terms[span(left)] == relation.terms[span(right)] && key(*a) == key(*b)
        }) {
            representatives.push((group[0].0.clone(), offset(group.len())));
            sources.extend(group.iter().map(|(_, source)| *source));
        }
        representatives.shrink_to_fit();
        Self {
            forms: representatives,
            sources,
        }
    }

    fn add(&self, relation: &Relation, words: &mut [Fp], mut weight: impl FnMut(&[W]) -> Fp) {
        let mut sources = self.sources.as_slice();
        let mut words = words;
        for (form, len) in &self.forms {
            let (group, remaining) = sources.split_at(*len as usize);
            sources = remaining;
            relation.add_scaled_terms_in(&mut words, form, weight(group));
        }
    }
}

fn sum_weights(sources: &[u32], weights: &[Fp]) -> Fp {
    let (&first, rest) = sources.split_first().expect("a form has a source");
    rest.iter()
        .fold(weights[first as usize], |sum, &i| sum + weights[i as usize])
}

impl ProductWeights {
    pub(super) fn new(relation: &Relation, run: ProductRun<'_>) -> Self {
        let mut earlier = vec![Vec::new(); run.degree - 1];
        let mut last = Vec::new();
        for (i, (product, forms)) in run.iter().enumerate() {
            for (position, form) in forms.enumerate() {
                if form.is_empty() {
                    continue;
                }
                if let Some(column) = earlier.get_mut(position) {
                    column.push((form, offset(i)));
                } else {
                    last.push((
                        form,
                        LastWeight {
                            product: offset(i),
                            equation: product.equation,
                            coefficient: product.coefficient,
                        },
                    ));
                }
            }
        }
        Self {
            earlier: earlier
                .into_iter()
                .map(|forms| GroupedForms::new(relation, forms, |_| 0))
                .collect(),
            last: GroupedForms::new(relation, last, |source| source.coefficient.index()),
        }
    }

    pub(super) fn add(
        &self,
        relation: &Relation,
        words: &mut [Fp],
        eq: &[Fp],
        equations: &[Fp],
        scales: &[Fp],
        last_scales: &[Fp],
    ) {
        for (column, &scale) in self.earlier.iter().zip(scales) {
            let unit = scale == Fp::ONE;
            column.add(relation, words, |group| {
                let weight = sum_weights(group, eq);
                if unit { weight } else { scale * weight }
            });
        }
        // Each group shares the form and product coefficient, but its
        // products can belong to different equations.
        self.last.add(relation, words, |group| {
            let (&first, rest) = group.split_first().expect("a form has a source");
            let weight = |source: LastWeight| {
                eq[source.product as usize] * equations[source.equation as usize]
            };
            let sum = rest
                .iter()
                .fold(weight(first), |sum, &source| sum + weight(source));
            sum * last_scales[first.coefficient.index() as usize]
        });
    }
}
