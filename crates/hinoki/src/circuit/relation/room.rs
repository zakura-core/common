//! How much the gates of a circuit write to the tables of a relation, so
//! that the tables have the room before the first gate is written.
//!
//! A table that grows as it is written is copied each time it outgrows its
//! room, to memory that nothing has written. The tables of a relation are
//! megabytes, and the gates are written on the thread that the rest of the
//! key waits for.

use alloc::vec::Vec;

use super::{Compiler, FactoredProduct, LinearForm, Poly};
use pasta_curves::pallas::Base as Fp;

/// What writing a polynomial adds to each table.
#[derive(Clone, Copy, Default)]
pub(super) struct Room {
    equations: usize,
    terms: usize,
    products: usize,
    factor_bounds: usize,
}

impl Room {
    /// What [`Compiler::emit`] adds for `poly`, which has no term and no
    /// product that is zero. With one it adds less.
    pub(super) fn of(poly: &Poly) -> Self {
        let terms = |product: &FactoredProduct<LinearForm, Fp>| {
            product.forms().map(Vec::len).sum::<usize>()
        };
        Self {
            equations: 1,
            terms: poly.linear.len() + poly.products.iter().map(terms).sum::<usize>(),
            products: poly.products.len(),
            // The start of the first form, and the end of each.
            factor_bounds: poly.products.iter().map(|product| 1 + product.len()).sum(),
        }
    }

    /// How many terms.
    pub(super) fn terms(&self) -> usize {
        self.terms
    }

    pub(super) fn add(&mut self, other: Self) {
        self.equations += other.equations;
        self.terms += other.terms;
        self.products += other.products;
        self.factor_bounds += other.factor_bounds;
    }
}

impl Compiler {
    /// Make room for `room` and a quarter more. The lookups are written
    /// after the gates, and a gate that is compiled in its turn is not
    /// counted, so a circuit writes somewhat more than its counted gates.
    /// With less room than it needs a table grows as it did.
    pub(super) fn make_room(&mut self, room: Room) {
        let more = |count: usize| count + count / 4;
        let relation = &mut self.relation;
        relation.equations.reserve(more(room.equations));
        relation.terms.reserve(more(room.terms));
        relation.products.reserve(more(room.products));
        relation.factor_bounds.reserve(more(room.factor_bounds));
        self.product_degrees.reserve(more(room.products));
    }
}
