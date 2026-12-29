//! What the compiler makes of the gates of a shape, once for the shape.
//!
//! A worker compiles the shape, and one thread writes the first gate of
//! it, which is what the rest of a key waits for. So the shape is kept as
//! what that thread reads to write a gate, and nothing more: a number for
//! each cell and for each coefficient, side by side. The polynomial that
//! the worker made is freed by the worker.

use alloc::{sync::Arc, vec::Vec};
use core::{
    mem::MaybeUninit,
    sync::atomic::{AtomicBool, AtomicU32, Ordering::Relaxed},
};
use ff::{Field, PrimeField};
use pasta_curves::pallas::Base as Fp;

use super::{Cell, Coefficient, Poly, Var, layout, room::Room};

/// What [`super::Compiler::gate`] makes of the gates of a
/// [`layout::Shape`]: the polynomial and the reads of a
/// [`super::CompiledGate`], with the number that the shape has for a cell
/// where the gate has the cell.
///
/// The polynomial is as [`super::Compiler::emit`] writes it, but for the
/// order of the terms of a form, which is the order of the slots of a
/// gate's cells: a form has one term for a cell and none that is zero, and
/// no product is zero. See [`super::Compiler::emit_shaped`].
pub(super) struct CompiledShape {
    /// The numbers of the cells that a gate reads, in the order of the
    /// reads.
    pub(super) cells: Vec<Cell>,
    /// The constant of the polynomial.
    pub(super) constant: Code,
    /// The terms of the forms of the polynomial, each the number of its
    /// cell and its coefficient: those of the linear form, then those of
    /// each form of each product.
    terms: Vec<ShapeTerm>,
    /// How many terms the linear form has.
    linear: usize,
    /// The coefficient of each product, and where its forms end among
    /// `forms`.
    products: Vec<(Code, u32)>,
    /// How many terms each form of each product has.
    forms: Vec<u32>,
    /// The canonical bytes of each coefficient of the polynomial that is
    /// not special, which a relation looks it up by. A circuit has shapes
    /// by the thousand whose coefficients are all their own, so a shape
    /// does not look for the ones that it has twice.
    pub(super) others: Vec<<Fp as PrimeField>::Repr>,
    /// The index of each of those in the relation, once the first gate of
    /// the shape has looked it up. [`NOT_INTERNED`] until then.
    pub(super) interned: Vec<AtomicU32>,
    /// Whether a gate of the shape has been written.
    written: AtomicBool,
    /// The address of a shape of the layout is in the key of its entry, so
    /// the shape stays while the entry does.
    _shape: Option<Arc<layout::Shape>>,
    /// What a gate of the shape adds to the tables of the relation.
    pub(super) room: Room,
}

/// A coefficient of a shape: one of [`Coefficient::special`] by its index,
/// or after them one of the shape's other coefficients by its place.
#[derive(Clone, Copy)]
pub(super) struct Code(u32);

impl Code {
    /// The place of the coefficient among the other coefficients of its
    /// shape, or its index if it is special.
    pub(super) fn other(self) -> Result<usize, Coefficient> {
        let specials = Coefficient::special().len() as u32;
        match self.0.checked_sub(specials) {
            Some(place) => Ok(place as usize),
            None => Err(Coefficient(self.0)),
        }
    }
}

/// A term of a form of a shape: the number of its cell, and its
/// coefficient.
pub(super) type ShapeTerm = (Cell, Code);

/// No coefficient has this index: a relation has fewer.
pub(super) const NOT_INTERNED: u32 = u32::MAX;

/// No slot has this number: a relation has fewer.
pub(super) const NO_SLOT: Var = Var::MAX;

impl CompiledShape {
    /// The shape of a gate that was compiled with the numbers of its
    /// cells for the cells. Distinct numbers are distinct cells.
    pub(super) fn new(mut poly: Poly, cells: Vec<Cell>, shape: Option<Arc<layout::Shape>>) -> Self {
        poly.linear.sort_by_key(|&(number, _)| number);
        poly.linear.dedup_by(|term, kept| {
            let same = term.0 == kept.0;
            if same {
                kept.1 += term.1;
            }
            same
        });
        poly.linear.retain(|&(_, c)| c != Fp::ZERO);
        poly.products.retain(|term| term.coefficient != Fp::ZERO);
        let room = Room::of(&poly);
        let mut others = Vec::new();
        let mut code = |value: Fp| {
            // Most coefficients are one of these three, and the comparison
            // is cheaper than the canonical bytes.
            for (index, special) in Coefficient::special() {
                if value == special {
                    return Code(index.0);
                }
            }
            others.push(value.to_repr());
            Code((Coefficient::special().len() + others.len() - 1) as u32)
        };
        let constant = code(poly.constant);
        let mut terms = Vec::with_capacity(room.terms());
        terms.extend(
            poly.linear
                .iter()
                .map(|&(number, value)| (number, code(value))),
        );
        let linear = terms.len();
        let mut forms = Vec::new();
        let mut products = Vec::with_capacity(poly.products.len());
        for product in &poly.products {
            for form in product.forms() {
                terms.extend(form.iter().map(|&(number, value)| (number, code(value))));
                forms.push(form.len() as u32);
            }
            products.push((code(product.coefficient), forms.len() as u32));
        }
        Self {
            cells,
            constant,
            terms,
            linear,
            products,
            forms,
            interned: (others.iter())
                .map(|_| AtomicU32::new(NOT_INTERNED))
                .collect(),
            others,
            written: AtomicBool::new(false),
            _shape: shape,
            room,
        }
    }

    /// Whether a gate of the shape has been written, which gave each
    /// coefficient of the shape its index. The gates are written by one
    /// thread.
    pub(super) fn is_written(&self) -> bool {
        self.written.load(Relaxed)
    }

    /// A gate of the shape has been written.
    pub(super) fn set_written(&self) {
        self.written.store(true, Relaxed);
    }

    /// How many terms a gate of the shape writes.
    pub(super) fn terms(&self) -> usize {
        self.terms.len()
    }

    /// The terms of the linear form, and after them those of the forms of
    /// the products, which [`Self::products`] says how to take apart.
    pub(super) fn linear(&self) -> (&[ShapeTerm], &[ShapeTerm]) {
        self.terms.split_at(self.linear)
    }

    /// The coefficient of each product, and how many terms each of its
    /// forms has.
    pub(super) fn products(&self) -> impl Iterator<Item = (Code, &[u32])> + '_ {
        let mut start = 0;
        self.products.iter().map(move |&(code, end)| {
            let forms = &self.forms[start..end as usize];
            start = end as usize;
            (code, forms)
        })
    }

    /// The index of a coefficient of the shape, once a gate of the shape
    /// has been written.
    pub(super) fn index(&self, code: Code) -> Coefficient {
        match code.other() {
            Ok(place) => Coefficient(self.interned[place].load(Relaxed)),
            Err(special) => special,
        }
    }

    /// Write the terms of a gate of the shape, as
    /// [`super::Compiler::emit_shaped`] writes them: each form in the order
    /// of the slots of its cells. `slots` has the slot of each cell that
    /// the gate reads, where the gate has the cell, and [`NO_SLOT`] for
    /// the others. A gate of the shape has been written, so every
    /// coefficient has its index.
    ///
    /// # Panics
    ///
    /// If `terms` is not the terms of the gate, or a cell has no slot.
    pub(super) fn write(
        &self,
        slots: &[Var],
        terms: &mut [MaybeUninit<(Var, Coefficient)>],
        ordered: &mut Vec<(Var, Coefficient)>,
    ) {
        assert_eq!(terms.len(), self.terms.len(), "a gate writes its terms");
        let (linear, mut rest) = self.linear();
        let mut terms = terms.iter_mut();
        let mut store = |form: &[ShapeTerm]| {
            ordered.clear();
            ordered.extend(form.iter().map(|&(number, code)| {
                let slot = slots[number as usize];
                assert_ne!(slot, NO_SLOT, "the cell was read");
                (slot, self.index(code))
            }));
            ordered.sort_unstable_by_key(|&(var, _)| var);
            for &written in ordered.iter() {
                let term = terms.next().expect("the forms are the terms");
                term.write(written);
            }
        };
        store(linear);
        for &form in &self.forms {
            let (form, after) = rest.split_at(form as usize);
            rest = after;
            store(form);
        }
        assert!(
            rest.is_empty() && terms.next().is_none(),
            "the forms are the terms"
        );
    }
}
