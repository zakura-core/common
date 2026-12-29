//! Substitute a uniquely determined private cell in all of its remaining gates.

use alloc::{boxed::Box, vec, vec::Vec};

use alloc::sync::Arc;

use super::{
    Atom, BTreeSet, Cell, CellMap, Expr, Field, Fp, Gate, Layout, PrimeField, Shape,
    rewrites::{Memo, Rewrites, Rewritten, address},
};

const MAX_DEGREE: usize = 6;
const MAX_TERMS: usize = 64;
const MAX_USERS: usize = 20;

impl Expr {
    // Collect signed summands of a gate, stopping at each product. Only
    // standalone advice terms with constant nonzero coefficients can be solved directly.
    pub(super) fn linear_candidates(&self, weight: Fp, out: &mut Vec<(Cell, Fp)>) {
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

/// An [`Outcome`] as a key.
type OutcomeKey = (bool, [u8; 32]);

impl Outcome {
    fn key(self) -> OutcomeKey {
        match self {
            Self::Constant(value) => (false, value.to_repr()),
            Self::Other(degree, terms) => {
                let mut bytes = [0; 32];
                bytes[..8].copy_from_slice(&(degree as u64).to_le_bytes());
                bytes[8..16].copy_from_slice(&(terms as u64).to_le_bytes());
                (true, bytes)
            }
        }
    }
}

/// A gate of a shape with a value in place of a cell: the shape, the number
/// of the cell, the shape of the value, and for each cell of the value its
/// number in the gate if the gate reads it.
type Substitution = (usize, Cell, usize, Box<[Cell]>);

/// What inlining has asked of the shapes so far, and the rewrites it made.
/// Every answer depends on a gate only by its shape and by which of its
/// cells is asked about, so it is found once for a shape.
struct Asked {
    rewrites: Rewrites,
    /// What the passes below read from a shape, by the shape.
    read: Memo<usize, Read>,
    /// [`Expr::substituted_outcome`], by the shape, the number of the cell
    /// and the outcome that takes its place.
    outcomes: Memo<(usize, Cell, OutcomeKey), Outcome>,
    /// The value of a cell that a gate of a shape defines, by the shape and
    /// the number of the cell.
    values: Memo<(usize, Cell), Rewritten>,
    /// What each [`Substitution`] gave.
    substituted: Memo<Substitution, Rewritten>,
}

/// What inlining reads from the expression of a shape.
struct Read {
    /// What [`Expr::linear_candidates`] finds in it.
    linear: Vec<(Cell, Fp)>,
    /// Which cells it reads inside a product.
    in_product: Vec<bool>,
}

/// The number of `cell` among `cells`.
fn number_of(cells: &[Cell], cell: Cell) -> Option<Cell> {
    let number = cells.iter().position(|&other| other == cell);
    number.map(|number| number as Cell)
}

impl Asked {
    /// What inlining reads from `shape`. Only the shapes of the gates that
    /// read a cell that can be inlined are asked, and those are few.
    fn read(&mut self, shape: &Arc<Shape>) -> &Read {
        let Self { rewrites, read, .. } = self;
        read.entry(address(shape)).or_insert_with(|| {
            rewrites.hold(shape);
            let mut linear = Vec::new();
            shape.expr.linear_candidates(Fp::ONE, &mut linear);
            let mut in_product = vec![false; shape.uses.len()];
            shape.expr.mark_products(false, &mut in_product);
            Read { linear, in_product }
        })
    }

    /// [`Expr::used_in_product`] of the gate.
    fn used_in_product(&mut self, gate: &Gate, cell: Cell) -> bool {
        match gate {
            Gate::Owned(expr) => expr.used_in_product(cell),
            Gate::Shaped(shape, cells) => number_of(cells, cell)
                .is_some_and(|number| self.read(shape).in_product[number as usize]),
        }
    }

    /// The cells that [`Expr::linear_candidates`] finds in the gate and
    /// that are `tracked`, with their weights, in the order of the
    /// expression, each with whether the gate reads the cell once.
    fn linear_candidates(
        &mut self,
        gate: &Gate,
        tracked: impl Fn(Cell) -> bool,
    ) -> Vec<(Cell, Fp, bool)> {
        let mut candidates = Vec::new();
        match gate {
            Gate::Owned(expr) => {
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
            Gate::Shaped(shape, cells) => (self.read(shape).linear.iter())
                .map(|&(number, weight)| (number as usize, cells[number as usize], weight))
                .filter(|&(_, cell, _)| tracked(cell))
                .map(|(number, cell, weight)| (cell, weight, shape.uses[number] == 1))
                .collect(),
        }
    }

    /// [`Expr::substituted_outcome`] of the gate.
    fn substituted_outcome(&mut self, gate: &Gate, needle: Cell, replacement: Outcome) -> Outcome {
        match gate {
            Gate::Owned(expr) => expr.substituted_outcome(needle, replacement),
            Gate::Shaped(shape, cells) => {
                let Some(number) = number_of(cells, needle) else {
                    return shape.expr.substituted_outcome(Cell::MAX, replacement);
                };
                let key = (address(shape), number, replacement.key());
                if let Some(&known) = self.outcomes.get(&key) {
                    return known;
                }
                let outcome = shape.expr.substituted_outcome(number, replacement);
                self.rewrites.hold(shape);
                self.outcomes.insert(key, outcome);
                outcome
            }
        }
    }

    /// The value of `cell`, which a gate of `shape` with these `cells`
    /// defines with this `coefficient`: its shape and its cells.
    fn value(
        &mut self,
        shape: &Arc<Shape>,
        cells: &[Cell],
        cell: Cell,
        coefficient: Fp,
    ) -> (Arc<Shape>, Box<[Cell]>) {
        let number = number_of(cells, cell).expect("the gate reads the cell that it defines");
        let key = (address(shape), number);
        let value = match self.values.get(&key) {
            Some(known) => known,
            None => {
                let rest = shape.expr.substituted(number, &Expr::constant(Fp::ZERO));
                let value = Expr::scale(rest, -coefficient.invert().unwrap());
                let value = self.rewrites.shape_of(value);
                self.rewrites.hold(shape);
                self.values.entry(key).or_insert(value)
            }
        };
        let cells = value.from.iter().map(|&number| cells[number as usize]);
        (value.shape.clone(), cells.collect())
    }

    /// [`Expr::substituted`] of a gate of a shape, for a value of a shape.
    fn substituted(
        &mut self,
        (shape, cells): (&Arc<Shape>, &[Cell]),
        needle: Cell,
        (value, value_cells): (&Arc<Shape>, &[Cell]),
    ) -> Gate {
        let number = number_of(cells, needle).expect("a reader of the cell reads it");
        // The cells of the gate, and after them the cells of the value
        // that the gate does not read.
        let mut all = cells.to_vec();
        let places: Box<[Cell]> = (value_cells.iter())
            .map(|&cell| {
                number_of(cells, cell).unwrap_or_else(|| {
                    all.push(cell);
                    Cell::MAX
                })
            })
            .collect();
        let key = (address(shape), number, address(value), places);
        if let Some(known) = self.substituted.get(&key) {
            return known.gate(&all);
        }
        // Build it over the numbers of the cells in `all`.
        let mut next = cells.len() as Cell;
        let numbers: Vec<Cell> = (key.3.iter())
            .map(|&place| {
                if place != Cell::MAX {
                    return place;
                }
                next += 1;
                next - 1
            })
            .collect();
        let replacement = value.expr.with_cells(&numbers);
        let rewritten = (self.rewrites).shape_of(shape.expr.substituted(number, &replacement));
        self.rewrites.hold(shape);
        self.rewrites.hold(value);
        let gate = rewritten.gate(&all);
        self.substituted.insert(key, rewritten);
        gate
    }
}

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
    pub(super) fn inline_private_advice(
        &mut self,
        reserved: &BTreeSet<Cell>,
        factored: bool,
        rewrites: Rewrites,
    ) {
        let mut asked = Asked {
            rewrites,
            read: Memo::default(),
            outcomes: Memo::default(),
            values: Memo::default(),
            substituted: Memo::default(),
        };
        // Only unrestricted private advice is ever inlined. Most cells are
        // not, so the readers of the others are not kept.
        // Every cell of every gate is asked this. Its width answers for
        // all but the reserved cells, which have a flag each: a table of
        // the answers would be written for every cell of the circuit, and
        // the gates read few of them.
        let (widths, advice_len) = (&self.widths, self.advice_len);
        let mut held = super::cells::Flags::new(advice_len);
        for &cell in reserved {
            if (cell as usize) < advice_len {
                held.set(cell as usize);
            }
        }
        let tracked = |cell: Cell| {
            let cell = cell as usize;
            cell < advice_len && widths.get(cell) == Fp::NUM_BITS as u8 && !held.get(cell)
        };
        let mut users = Users::default();
        // Whether a gate reads a cell that can be inlined. Most do not, and
        // such a gate defines none, so it is passed over below.
        // Which cells those are depends on the gate alone, so the gates are
        // read in pieces on all workers, and the readers are entered in
        // order. A piece lists its reads together: few gates have any.
        const PIECE: usize = 1 << 12;
        let read = |(piece, gates): (usize, &[(usize, Gate)])| {
            let mut found = Vec::new();
            for (at, (_, gate)) in gates.iter().enumerate() {
                gate.each_cell(&mut |cell| {
                    if tracked(cell) {
                        found.push((piece * PIECE + at, cell));
                    }
                });
            }
            found
        };
        #[cfg(feature = "multicore")]
        let found: Vec<Vec<(usize, Cell)>> = {
            use crate::multicore::prelude::*;
            (self.gates.par_chunks(PIECE).enumerate())
                .map(read)
                .collect()
        };
        #[cfg(not(feature = "multicore"))]
        let found: Vec<Vec<(usize, Cell)>> =
            (self.gates.chunks(PIECE).enumerate()).map(read).collect();
        let mut reads = vec![false; self.gates.len()];
        for (row, cell) in found.into_iter().flatten() {
            reads[row] = true;
            let rows = users.entry(cell).or_default();
            // A cell that the gate reads twice is entered once.
            if rows.last().is_none_or(|&last| last < row) {
                rows.push(row);
            }
        }

        // Whether a cell of a gate can be inlined is decided from that gate
        // and from the gates that read the cell: what the cell's value
        // would be as far as its uses can tell, and whether every use fits.
        let decide = |asked: &mut Asked,
                      gates: &[(usize, Gate)],
                      users: &Users,
                      row: usize,
                      cell,
                      coefficient: Fp| {
            // The defining equation is k*x + p = 0 with k nonzero and x
            // absent from p. Reconstruct x = -p/k in reverse removal order.
            //
            // Most candidates are turned down, so work out what -p/k is as
            // far as its uses can tell, without building it. Scaling by a
            // nonzero factor leaves the cost of anything but a constant,
            // and only a constant needs the factor.
            let gate = &gates[row].1;
            let zero = Outcome::Constant(Fp::ZERO);
            let outcome = match asked.substituted_outcome(gate, cell, zero) {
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
                    let (degree, terms) = asked.substituted_outcome(gate, cell, outcome).cost();
                    !(avoid_nesting && asked.used_in_product(gate, cell))
                        && degree <= MAX_DEGREE
                        && terms <= MAX_TERMS
                });
            (outcome, fits)
        };

        let mut removed = vec![false; self.gates.len()];
        for (row, remove) in removed.iter_mut().enumerate() {
            if !reads[row] {
                continue;
            }
            // The candidates of a gate in the order of the expression, each
            // with whether the gate reads the cell once.
            let mut candidates = asked.linear_candidates(&self.gates[row].1, tracked);
            candidates.retain(|&(cell, ..)| users[&cell].len() <= MAX_USERS);
            // Preserve expression order on ties so the selected layout is deterministic.
            candidates.sort_by_key(|(cell, ..)| users[cell].len());
            for (cell, coefficient, once) in candidates {
                if !once {
                    continue;
                }
                let (outcome, fits) =
                    decide(&mut asked, &self.gates, &users, row, cell, coefficient);
                if !fits {
                    continue;
                }
                // The gate and the readers of the cell get a shape if they
                // have none, and what comes of them is found by shape.
                asked.rewrites.shape(&mut self.gates[row].1);
                let (shape, cells) = (self.gates[row].1.shaped()).expect("was given a shape");
                let (value, value_cells) = asked.value(shape, cells, cell, coefficient);
                debug_assert_eq!(Outcome::of(&value.expr), outcome);
                let others: Vec<usize> = (users[&cell].iter().copied())
                    .filter(|&other| other != row)
                    .collect();
                let changes: Vec<_> = (others.into_iter())
                    .map(|other| {
                        asked.rewrites.shape(&mut self.gates[other].1);
                        let reader = (self.gates[other].1.shaped()).expect("was given a shape");
                        let next = asked.substituted(reader, cell, (&value, &value_cells));
                        (other, next)
                    })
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
    fn asked() -> Asked {
        Asked {
            rewrites: Rewrites::default(),
            read: Memo::default(),
            outcomes: Memo::default(),
            values: Memo::default(),
            substituted: Memo::default(),
        }
    }

    /// The gate of `expr`, with a shape.
    fn shaped(asked: &mut Asked, expr: Expr) -> Gate {
        let mut gate = Gate::Owned(expr);
        asked.rewrites.shape(&mut gate);
        gate
    }

    fn written(expr: &Expr) -> alloc::string::String {
        alloc::format!("{expr:?}")
    }

    /// A gate that is rewritten by its shape is the gate that its tree
    /// would be rewritten to, the first time and when it is found again.
    #[test]
    fn a_substitution_by_shape_is_the_substitution_of_the_tree() {
        let mut seed = 11;
        let zero = Expr::constant(Fp::ZERO);
        let mut asked = asked();
        let mut tried = 0;
        for _ in 0..20_000 {
            let reader = expr(&mut seed, 4);
            // The value of a cell does not read the cell.
            let value = expr(&mut seed, 3).substituted(0, &zero);
            let mut reads = false;
            reader.visit_cells(&mut |cell| reads |= cell == 0);
            if !reads {
                continue;
            }
            // The same two over other cells are found again.
            for cells in [[0, 1, 2, 3], [7, 4, 6, 5]] {
                tried += 1;
                let (reader, value) = (reader.with_cells(&cells), value.with_cells(&cells));
                let expected = reader.substituted(cells[0], &value);
                let reader = shaped(&mut asked, reader);
                let value = shaped(&mut asked, value);
                let (reader, value) = (reader.shaped().unwrap(), value.shaped().unwrap());
                let gate = asked.substituted(reader, cells[0], value);
                assert_eq!(written(&gate.to_expr()), written(&expected));
            }
        }
        // At least half were found again.
        let built = asked.substituted.len();
        assert!(
            tried > 10_000 && built > 100 && built <= tried / 2,
            "{built} of {tried}"
        );
    }

    #[test]
    fn a_definition_put_in_by_shape_is_the_one_put_into_the_tree() {
        use alloc::collections::BTreeMap;

        let mut seed = 13u64;
        let mut rewrites = Rewrites::default();
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let weights = [Fp::ONE, -Fp::ONE, Fp::from(2), Fp::from(5)];
        for round in 0..5_000 {
            let mut seed = round;
            let gate = expr(&mut seed, 4);
            // Cells 0 and 1 have definitions over cells 2 to 5.
            let mut definitions = BTreeMap::new();
            let mut numbers = CellMap::<Cell>::default();
            for cell in 0..2 {
                let terms: Vec<(Cell, Fp)> = (0..1 + next(3))
                    .map(|_| (2 + next(4) as Cell, weights[next(4) as usize]))
                    .collect();
                // Definitions with the same weights have the same number.
                let number = (terms.iter()).fold(terms.len() as Cell, |number, (_, weight)| {
                    let at = weights.iter().position(|other| other == weight).unwrap();
                    number * 4 + at as Cell
                });
                numbers.insert(cell, number);
                definitions.insert(cell, terms);
            }
            let mut defined = super::super::cells::Flags::new(6);
            defined.set(0);
            defined.set(1);
            let mut expected = gate.clone();
            expected.substitute_linear(&definitions, &defined);
            let mut shaped = Gate::Owned(gate);
            rewrites.shape(&mut shaped);
            let (shape, cells) = shaped.shaped().unwrap();
            if !cells.iter().any(|&cell| cell < 2) {
                continue;
            }
            let rewritten = rewrites.defined(shape, cells, &definitions, &numbers, &defined);
            assert_eq!(written(&rewritten.to_expr()), written(&expected));
        }
    }
}
