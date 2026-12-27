//! Substitute a uniquely determined private cell in all of its remaining gates.

use alloc::{vec, vec::Vec};

use alloc::{collections::BTreeMap, sync::Arc};

use super::{Atom, BTreeSet, Cell, CellMap, Expr, Field, Fp, Gate, Layout, PrimeField};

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

/// A cell that [`Expr::linear_candidates`] finds in an expression.
struct Candidate {
    cell: Cell,
    weight: Fp,
    /// What is left of the expression with zero in place of the cell.
    rest: Outcome,
}

/// The candidates of an expression, in its order.
fn candidates(expr: &Expr) -> Vec<Candidate> {
    let mut found = Vec::new();
    expr.linear_candidates(Fp::ONE, &mut found);
    (found.into_iter())
        .map(|(cell, weight)| Candidate {
            cell,
            weight,
            rest: expr.substituted_outcome(cell, Outcome::Constant(Fp::ZERO)),
        })
        .collect()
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

impl Gate {
    /// The number that the shape of the gate has for `cell`, to ask the
    /// shape's expression about, with the expression to ask. A cell that
    /// the gate does not read gets a number that the expression lacks.
    fn asked(&self, cell: Cell) -> (&Expr, Cell) {
        match self.view() {
            (expr, None) => (expr, cell),
            (expr, Some(cells)) => {
                let number = cells.iter().position(|&other| other == cell);
                (expr, number.map_or(Cell::MAX, |number| number as Cell))
            }
        }
    }

    /// [`Expr::substituted_outcome`] of the gate.
    fn substituted_outcome(&self, needle: Cell, replacement: Outcome) -> Outcome {
        let (expr, needle) = self.asked(needle);
        expr.substituted_outcome(needle, replacement)
    }

    /// [`Expr::used_in_product`] of the gate.
    fn used_in_product(&self, cell: Cell) -> bool {
        let (expr, cell) = self.asked(cell);
        expr.used_in_product(cell)
    }

    /// [`Expr::substituted`] of the gate.
    fn substituted(&self, needle: Cell, replacement: &Expr) -> Expr {
        match self {
            Self::Owned(expr) => expr.substituted(needle, replacement),
            Self::Shaped(..) => self.to_expr().substituted(needle, replacement),
        }
    }

    /// What is left of the gate with zero in place of `cell`, a candidate
    /// of it: [`Self::substituted_outcome`] with that.
    fn rest(&self, cell: Cell, known: &ShapeCandidates) -> Outcome {
        if let Self::Shaped(shape, cells) = self
            && let Some(candidates) = known.get(&Arc::as_ptr(shape).addr())
            && let Some(candidate) =
                (candidates.iter()).find(|candidate| cells[candidate.cell as usize] == cell)
        {
            return candidate.rest;
        }
        self.substituted_outcome(cell, Outcome::Constant(Fp::ZERO))
    }

    /// The cells that [`Expr::linear_candidates`] finds in the gate and
    /// that are `tracked`, with their weights, in the order of the
    /// expression, each with whether the gate reads the cell once.
    fn linear_candidates(
        &self,
        known: &ShapeCandidates,
        tracked: impl Fn(Cell) -> bool,
    ) -> Vec<(Cell, Fp, bool)> {
        let mut candidates = Vec::new();
        match self {
            Self::Owned(expr) => {
                expr.linear_candidates(Fp::ONE, &mut candidates);
                candidates.retain(|&(cell, _)| tracked(cell));
                (candidates.into_iter())
                    .map(|(cell, weight)| {
                        let mut occurrences = 0;
                        expr.visit_cells(&mut |other| occurrences += usize::from(cell == other));
                        (cell, weight, occurrences == 1)
                    })
                    .collect()
            }
            Self::Shaped(shape, cells) => {
                let of_shape = |candidates: &[Candidate]| {
                    (candidates.iter())
                        .map(|candidate| (candidate.cell as usize, candidate.weight))
                        .filter(|&(number, _)| tracked(cells[number]))
                        .map(|(number, weight)| (cells[number], weight, shape.uses[number] == 1))
                        .collect()
                };
                match known.get(&Arc::as_ptr(shape).addr()) {
                    Some(candidates) => of_shape(candidates),
                    None => of_shape(&self::candidates(&shape.expr)),
                }
            }
        }
    }
}

/// The candidates of the shapes of the gates that read a cell that can be
/// inlined, by where the shape is. Many gates have one shape, and what a
/// gate is asked before it changes is the same for all of them.
type ShapeCandidates = BTreeMap<usize, Vec<Candidate>>;

// The gates that read each cell that can be inlined, in order. A cell has
// few readers, so a sorted vector serves better than a tree for each.
type Users = CellMap<Vec<usize>>;

/// Enter the gate at `row` as a reader of each of its cells that can be
/// inlined. Returns whether it has one.
fn register(users: &mut Users, row: usize, gate: &Gate, tracked: impl Fn(Cell) -> bool) -> bool {
    let mut any = false;
    gate.each_cell(&mut |cell| {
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

fn unregister(users: &mut Users, row: usize, gate: &Gate) {
    gate.each_cell(&mut |cell| {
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
        let cells = |(_, gate): &(usize, Gate)| {
            let mut cells = Vec::new();
            gate.each_cell(&mut |cell| {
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

        // Whether a cell of a gate can be inlined is decided from that gate
        // and from the gates that read the cell. Nearly all of them are as
        // they were when the loop below comes to them, since it changes
        // only the readers of the cells it removes. So decide for every
        // candidate ahead, on all workers, from the gates as they are now.
        // The loop takes a decision from here if nothing it was made from
        // has changed, and makes it again otherwise.
        //
        // A decision is what the cell's value would be as far as its uses
        // can tell, and whether every use fits.
        let mut known = ShapeCandidates::new();
        for ((_, gate), _) in self.gates.iter().zip(&reads).filter(|&(_, &reads)| reads) {
            if let Some((shape, _)) = gate.shaped() {
                (known.entry(Arc::as_ptr(shape).addr())).or_insert_with(|| candidates(&shape.expr));
            }
        }
        let known = &known;
        let decide = |gates: &[(usize, Gate)], users: &Users, row: usize, cell, coefficient: Fp| {
            // The defining equation is k*x + p = 0 with k nonzero and x
            // absent from p. Reconstruct x = -p/k in reverse removal order.
            //
            // Most candidates are turned down, so work out what -p/k is as
            // far as its uses can tell, without building it. Scaling by a
            // nonzero factor leaves the cost of anything but a constant,
            // and only a constant needs the factor.
            let gate = &gates[row].1;
            let outcome = match gate.rest(cell, known) {
                Outcome::Constant(rest) => Outcome::Constant(rest * -coefficient.invert().unwrap()),
                other => other,
            };
            // Without factored gates the compiler materializes each inner
            // product. Keep the shared cell instead of paying for each use.
            let avoid_nesting = !factored && outcome.cost().0 > 1;
            // Commit the substitution only if every use fits, including
            // uses introduced into earlier rows by previous substitutions.
            let fits = (users[&cell].iter())
                .filter(|&&other| other != row)
                .all(|&other| {
                    let gate = &gates[other].1;
                    let (degree, terms) = gate.substituted_outcome(cell, outcome).cost();
                    !(avoid_nesting && gate.used_in_product(cell))
                        && degree <= MAX_DEGREE
                        && terms <= MAX_TERMS
                });
            (outcome, fits)
        };
        // The candidates of a gate in the order of the expression, each with
        // whether the gate reads the cell once.
        let candidates_of = |gate: &Gate| gate.linear_candidates(known, tracked);
        type Decision = Option<(Outcome, bool)>;
        // With one worker a decision made ahead saves nothing, and those
        // for candidates that the loop never reaches are made for nothing.
        #[cfg(feature = "multicore")]
        let one_worker = crate::multicore::current_num_threads() == 1;
        #[cfg(feature = "multicore")]
        let mut ahead: Vec<Vec<(Cell, Fp, bool, Decision)>> = {
            use crate::multicore::prelude::*;
            let (gates, users) = (&self.gates, &users);
            (0..gates.len())
                .into_par_iter()
                .map(|row| {
                    if !reads[row] || one_worker {
                        return Vec::new();
                    }
                    (candidates_of(&gates[row].1).into_iter())
                        .map(|(cell, coefficient, once)| {
                            let decided = (once && users[&cell].len() <= MAX_USERS)
                                .then(|| decide(gates, users, row, cell, coefficient));
                            (cell, coefficient, once, decided)
                        })
                        .collect()
                })
                .collect()
        };
        // The gates that the loop has replaced, and the cells whose readers
        // it has changed or replaced.
        #[cfg(feature = "multicore")]
        let mut changed = vec![false; self.gates.len()];
        #[cfg(feature = "multicore")]
        let mut touched = vec![false; unrestricted.len()];

        let mut removed = vec![false; self.gates.len()];
        for (row, remove) in removed.iter_mut().enumerate() {
            if !reads[row] {
                continue;
            }
            #[cfg(feature = "multicore")]
            let mut candidates = if changed[row] || one_worker {
                (candidates_of(&self.gates[row].1).into_iter())
                    .map(|(cell, coefficient, once)| (cell, coefficient, once, None))
                    .collect()
            } else {
                core::mem::take(&mut ahead[row])
            };
            #[cfg(not(feature = "multicore"))]
            let mut candidates: Vec<(Cell, Fp, bool, Decision)> =
                (candidates_of(&self.gates[row].1).into_iter())
                    .map(|(cell, coefficient, once)| (cell, coefficient, once, None))
                    .collect();
            candidates.retain(|&(cell, ..)| users[&cell].len() <= MAX_USERS);
            // Preserve expression order on ties so the selected layout is deterministic.
            candidates.sort_by_key(|(cell, ..)| users[cell].len());
            for (cell, coefficient, once, decided) in candidates {
                if !once {
                    continue;
                }
                // A decision made ahead stands if no reader of the cell has
                // changed since, this gate among them.
                #[cfg(feature = "multicore")]
                let decided = decided.filter(|_| !touched[cell as usize]);
                let (outcome, fits) =
                    decided.unwrap_or_else(|| decide(&self.gates, &users, row, cell, coefficient));
                if !fits {
                    continue;
                }
                let others = || users[&cell].iter().copied().filter(|&other| other != row);
                let gate = &self.gates[row].1;
                let rest = gate.substituted(cell, &Expr::constant(Fp::ZERO));
                let value = Expr::scale(rest, -coefficient.invert().unwrap());
                debug_assert_eq!(Outcome::of(&value), outcome);
                let changes: Vec<_> = others()
                    .map(|other| {
                        let next = self.gates[other].1.substituted(cell, &value);
                        (other, Gate::Owned(next))
                    })
                    .collect();
                // Every cell of a gate that goes or is replaced has its
                // readers changed, and so has every cell of what replaces it.
                #[cfg(feature = "multicore")]
                {
                    let mut touch = |gate: &Gate| {
                        gate.each_cell(&mut |cell| {
                            if let Some(touched) = touched.get_mut(cell as usize) {
                                *touched = true;
                            }
                        });
                    };
                    touch(&self.gates[row].1);
                    for (other, next) in &changes {
                        touch(&self.gates[*other].1);
                        touch(next);
                        changed[*other] = true;
                    }
                }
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
