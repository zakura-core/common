//! Substitute a uniquely determined private cell in all of its remaining gates.

use alloc::{vec, vec::Vec};

use super::{Atom, BTreeSet, Cell, CellMap, Expr, Field, Fp, Layout, PrimeField};

const MAX_DEGREE: usize = 6;
const MAX_TERMS: usize = 64;
const MAX_USERS: usize = 20;

impl Expr {
    // Collect signed summands of a gate, stopping at each product. Only
    // standalone advice terms with constant nonzero coefficients can be solved directly.
    fn linear_candidates(&self, weight: Fp, out: &mut Vec<(Cell, Fp)>) {
        match self {
            Self::Atom(Atom::Cell(c)) if weight != Fp::ZERO => out.push((*c, weight)),
            Self::Add(a, b) => {
                a.linear_candidates(weight, out);
                b.linear_candidates(weight, out);
            }
            Self::Neg(a) => a.linear_candidates(-weight, out),
            Self::Scale(k, a) => a.linear_candidates(*k * weight, out),
            _ => {}
        }
    }

    fn substituted(&self, needle: Cell, replacement: &Self) -> Self {
        match self {
            Self::Atom(Atom::Cell(c)) if *c == needle => replacement.clone(),
            Self::Atom(x) => Self::Atom(*x),
            Self::Neg(a) => Self::neg(a.substituted(needle, replacement)),
            Self::Scale(k, a) => Self::scale(a.substituted(needle, replacement), *k),
            Self::Add(a, b) => Self::add(
                a.substituted(needle, replacement),
                b.substituted(needle, replacement),
            ),
            Self::Mul(a, b) => Self::mul(
                a.substituted(needle, replacement),
                b.substituted(needle, replacement),
            ),
        }
    }

    fn used_in_product(&self, cell: Cell) -> bool {
        match self {
            Self::Atom(_) => false,
            Self::Neg(a) | Self::Scale(_, a) => a.used_in_product(cell),
            Self::Add(a, b) => a.used_in_product(cell) || b.used_in_product(cell),
            Self::Mul(_, _) => {
                let mut found = false;
                self.visit_cells(&mut |c| found |= c == cell);
                found
            }
        }
    }

    fn cost(&self) -> (usize, usize) {
        match self {
            Self::Atom(Atom::Const(_)) => (0, 1),
            Self::Atom(_) => (1, 1),
            Self::Neg(a) | Self::Scale(_, a) => a.cost(),
            Self::Add(a, b) => {
                let (x, n) = a.cost();
                let (y, m) = b.cost();
                (x.max(y), n.saturating_add(m))
            }
            Self::Mul(a, b) => {
                let (x, n) = a.cost();
                let (y, m) = b.cost();
                (x.saturating_add(y), n.saturating_mul(m))
            }
        }
    }
}

/// What an expression that `substituted` returns is, as far as its cost and
/// the constructors of [`Expr`] can tell: a constant, or anything else with
/// its cost.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Outcome {
    Constant(Fp),
    Other(usize, usize),
}

impl Outcome {
    fn of(expr: &Expr) -> Self {
        match expr.constant_value() {
            Some(value) => Self::Constant(value),
            None => {
                let (degree, terms) = expr.cost();
                Self::Other(degree, terms)
            }
        }
    }

    fn cost(self) -> (usize, usize) {
        match self {
            Self::Constant(_) => (0, 1),
            Self::Other(degree, terms) => (degree, terms),
        }
    }

    // As `Expr::scale`. A wrapper around an expression leaves its cost.
    fn scale(self, factor: Fp) -> Self {
        match self {
            _ if factor == Fp::ZERO => Self::Constant(Fp::ZERO),
            Self::Constant(value) => Self::Constant(value * factor),
            other => other,
        }
    }
}

impl Expr {
    /// The [`Outcome`] of `self.substituted(needle, r)` for a replacement
    /// `r` of outcome `replacement`, without building it. `substituted`
    /// builds every node again with the constructors, which fold constants,
    /// so this folds them the same way.
    fn substituted_outcome(&self, needle: Cell, replacement: Outcome) -> Outcome {
        use Outcome::{Constant, Other};
        match self {
            Self::Atom(Atom::Cell(c)) if *c == needle => replacement,
            Self::Atom(Atom::Cell(_)) => Other(1, 1),
            Self::Atom(Atom::Const(value)) => Constant(*value),
            Self::Neg(a) => a.substituted_outcome(needle, replacement).scale(-Fp::ONE),
            Self::Scale(k, a) => a.substituted_outcome(needle, replacement).scale(*k),
            Self::Add(a, b) => {
                let a = a.substituted_outcome(needle, replacement);
                let b = b.substituted_outcome(needle, replacement);
                match (a, b) {
                    (Constant(a), Constant(b)) => Constant(a + b),
                    (Constant(c), value) | (value, Constant(c)) if c == Fp::ZERO => value,
                    (a, b) => {
                        let ((x, n), (y, m)) = (a.cost(), b.cost());
                        Other(x.max(y), n.saturating_add(m))
                    }
                }
            }
            Self::Mul(a, b) => {
                let a = a.substituted_outcome(needle, replacement);
                let b = b.substituted_outcome(needle, replacement);
                match (a, b) {
                    (Constant(c), value) | (value, Constant(c)) => value.scale(c),
                    (Other(x, n), Other(y, m)) => Other(x.saturating_add(y), n.saturating_mul(m)),
                }
            }
        }
    }
}

// The gates that read each cell that can be inlined, in order. A cell has
// few readers, so a sorted vector serves better than a tree for each.
type Users = CellMap<Vec<usize>>;

/// Enter the gate at `row` as a reader of each of its cells that can be
/// inlined. Returns whether it has one.
fn register(users: &mut Users, row: usize, gate: &Expr, tracked: impl Fn(Cell) -> bool) -> bool {
    let mut any = false;
    gate.visit_cells(&mut |cell| {
        if !tracked(cell) {
            return;
        }
        any = true;
        let rows = users.entry(cell).or_default();
        // Rows mostly arrive in order.
        if rows.last().is_none_or(|&last| last < row) {
            rows.push(row);
        } else if let Err(at) = rows.binary_search(&row) {
            rows.insert(at, row);
        }
    });
    any
}

fn unregister(users: &mut Users, row: usize, gate: &Expr) {
    gate.visit_cells(&mut |cell| {
        if let Some(rows) = users.get_mut(&cell)
            && let Ok(at) = rows.binary_search(&row)
        {
            rows.remove(at);
        }
    });
}

impl Layout {
    pub(super) fn inline_private_advice(&mut self, reserved: &BTreeSet<Cell>, factored: bool) {
        // Only unrestricted private advice is ever inlined. Most cells are
        // not, so the readers of the others are not kept.
        // Every cell of every gate is asked this, so answer from a table.
        let mut unrestricted: Vec<bool> = (self.widths[..self.advice_len].iter())
            .map(|&width| width == Fp::NUM_BITS as u8)
            .collect();
        for &cell in reserved {
            if let Some(cell) = unrestricted.get_mut(cell as usize) {
                *cell = false;
            }
        }
        let tracked = |cell: Cell| unrestricted.get(cell as usize).copied().unwrap_or(false);
        let mut users = Users::default();
        // Whether a gate reads a cell that can be inlined. Most do not, and
        // such a gate defines none, so it is passed over below.
        // Which cells those are depends on the gate alone, so every gate
        // is read on all workers, and the readers are entered in order.
        let cells = |(_, gate): &(usize, Expr)| {
            let mut cells = Vec::new();
            gate.visit_cells(&mut |cell| {
                if tracked(cell) {
                    cells.push(cell);
                }
            });
            cells
        };
        #[cfg(feature = "multicore")]
        let cells: Vec<Vec<Cell>> = {
            use crate::multicore::prelude::*;
            self.gates.par_iter().map(cells).collect()
        };
        #[cfg(not(feature = "multicore"))]
        let cells: Vec<Vec<Cell>> = self.gates.iter().map(cells).collect();
        let mut reads: Vec<bool> = (cells.into_iter().enumerate())
            .map(|(row, cells)| {
                for &cell in &cells {
                    let rows = users.entry(cell).or_default();
                    // A cell that the gate reads twice is entered once.
                    if rows.last().is_none_or(|&last| last < row) {
                        rows.push(row);
                    }
                }
                !cells.is_empty()
            })
            .collect();

        let mut removed = vec![false; self.gates.len()];
        for (row, remove) in removed.iter_mut().enumerate() {
            if !reads[row] {
                continue;
            }
            let gate = &self.gates[row].1;
            let mut candidates = Vec::new();
            gate.linear_candidates(Fp::ONE, &mut candidates);
            candidates.retain(|&(cell, _)| tracked(cell) && users[&cell].len() <= MAX_USERS);
            // Preserve expression order on ties so the selected layout is deterministic.
            candidates.sort_by_key(|(cell, _)| users[cell].len());
            for (cell, coefficient) in candidates {
                let mut occurrences = 0;
                self.gates[row]
                    .1
                    .visit_cells(&mut |other| occurrences += usize::from(cell == other));
                if occurrences != 1 {
                    continue;
                }

                // The defining equation is k*x + p = 0 with k nonzero and x
                // absent from p. Reconstruct x = -p/k in reverse removal order.
                //
                // Most candidates are turned down below, so first work out
                // what -p/k is as far as its uses can tell, without building
                // it. Scaling by a nonzero factor leaves the cost of anything
                // but a constant, and only a constant needs the factor.
                let gate = &self.gates[row].1;
                let factor = || -coefficient.invert().unwrap();
                let outcome = match gate.substituted_outcome(cell, Outcome::Constant(Fp::ZERO)) {
                    Outcome::Constant(rest) => Outcome::Constant(rest * factor()),
                    other => other,
                };
                // Without factored gates the compiler materializes each inner
                // product. Keep the shared cell instead of paying for each use.
                let avoid_nesting = !factored && outcome.cost().0 > 1;
                // Commit the substitution only if every use fits, including
                // uses introduced into earlier rows by previous substitutions.
                // Most do not, so work out what each use would cost before
                // building any.
                let others = || users[&cell].iter().copied().filter(|&other| other != row);
                let fits = others().all(|other| {
                    let gate = &self.gates[other].1;
                    let (degree, terms) = gate.substituted_outcome(cell, outcome).cost();
                    !(avoid_nesting && gate.used_in_product(cell))
                        && degree <= MAX_DEGREE
                        && terms <= MAX_TERMS
                });
                if !fits {
                    continue;
                }
                let rest = gate.substituted(cell, &Expr::constant(Fp::ZERO));
                let value = Expr::scale(rest, factor());
                debug_assert_eq!(Outcome::of(&value), outcome);
                let changes: Vec<_> = others()
                    .map(|other| (other, self.gates[other].1.substituted(cell, &value)))
                    .collect();
                unregister(&mut users, row, &self.gates[row].1);
                *remove = true;
                for (other, next) in changes {
                    let gate = &mut self.gates[other].1;
                    unregister(&mut users, other, gate);
                    reads[other] = register(&mut users, other, &next, tracked);
                    *gate = next;
                }
                break;
            }
        }
        let mut removed = removed.into_iter();
        self.gates.retain(|_| !removed.next().unwrap());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An expression over four cells from the bits of `seed`. Constants of
    /// zero, one and minus one, and the nodes that the constructors would
    /// have folded, are all in reach.
    fn expr(seed: &mut u64, depth: usize) -> Expr {
        let mut next = |n: u64| {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (*seed >> 33) % n
        };
        let constants = [
            Fp::ZERO,
            Fp::ONE,
            -Fp::ONE,
            Fp::from(2),
            Fp::from(2).invert().unwrap(),
        ];
        let leaf = depth == 0 || next(4) == 0;
        match if leaf { next(2) } else { 2 + next(4) } {
            0 => Expr::Atom(Atom::Cell(next(4) as Cell)),
            1 => Expr::constant(constants[next(5) as usize]),
            2 => Expr::Neg(Box::new(expr(seed, depth - 1))),
            3 => {
                let factor = constants[next(5) as usize];
                Expr::Scale(factor, Box::new(expr(seed, depth - 1)))
            }
            4 => Expr::Add(
                Box::new(expr(seed, depth - 1)),
                Box::new(expr(seed, depth - 1)),
            ),
            _ => Expr::Mul(
                Box::new(expr(seed, depth - 1)),
                Box::new(expr(seed, depth - 1)),
            ),
        }
    }

    #[test]
    fn the_outcome_of_a_substitution_is_that_of_the_expression_it_builds() {
        let mut seed = 7;
        let zero = Expr::constant(Fp::ZERO);
        let mut constants = 0;
        for _ in 0..20_000 {
            let gate = expr(&mut seed, 5);
            // A replacement is itself built by the constructors.
            let replacement = expr(&mut seed, 4).substituted(3, &zero);
            let built = gate.substituted(0, &replacement);
            let outcome = gate.substituted_outcome(0, Outcome::of(&replacement));
            assert_eq!(
                outcome,
                Outcome::of(&built),
                "{gate:?} with {replacement:?}"
            );
            assert_eq!(outcome.cost(), built.cost());
            constants += usize::from(built.constant_value().is_some());
        }
        // Both kinds of outcome were tried.
        assert!((1_000..19_000).contains(&constants), "{constants}");
    }
}
