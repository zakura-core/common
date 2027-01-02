//! Substitute a uniquely determined private cell in all of its remaining gates.

use alloc::{boxed::Box, vec, vec::Vec};

use alloc::sync::Arc;

use super::{
    Atom, Cell, CellMap, Expr, Field, Fp, Gate, Inlining, Layout, PrimeField, Shape,
    rewrites::{Memo, Rewrites, Rewritten, address},
};

const MAX_DEGREE: usize = 6;
const MAX_TERMS: usize = 64;
const MAX_USERS: usize = 20;

impl Expr {
    /// The cells that [`Self::linear_candidates`] finds, without their
    /// weights: `weighted` is whether the weight so far is not zero, which
    /// it is unless a factor on the way is.
    fn linear_cells(&self, weighted: bool, out: &mut Vec<Cell>) {
        match self {
            Self::Atom(Atom::Cell(c)) if weighted => out.push(*c),
            Self::Add(a, b) => {
                a.linear_cells(weighted, out);
                b.linear_cells(weighted, out);
            }
            Self::Neg(a) => a.linear_cells(weighted, out),
            Self::Scale(k, a) => a.linear_cells(weighted && *k != Fp::ZERO, out),
            _ => {}
        }
    }

    /// The weight that [`Self::linear_candidates`] finds for `needle`,
    /// which is one of its cells and is read once. Only the factors on the
    /// way to the cell are multiplied, and few weights are ever asked for.
    fn linear_weight(&self, needle: Cell) -> Option<Fp> {
        match self {
            Self::Atom(Atom::Cell(c)) if *c == needle => Some(Fp::ONE),
            Self::Add(a, b) => (a.linear_weight(needle)).or_else(|| b.linear_weight(needle)),
            Self::Neg(a) => a.linear_weight(needle).map(|weight| -weight),
            Self::Scale(k, a) => a.linear_weight(needle).map(|weight| *k * weight),
            _ => None,
        }
    }

    // Collect signed summands of a gate, stopping at each product. Only
    // standalone advice terms with constant nonzero coefficients can be solved directly.
    #[cfg(test)]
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

/// A gate of a shape with a value in place of a cell: the address of the
/// shape in two halves, the number of the cell, the address of the shape of
/// the value in two halves, and for each cell of the value its number in
/// the gate if the gate reads it. One list, so that a substitution is
/// looked up from a list that is written again for the next.
type Substitution = Box<[Cell]>;

/// What inlining has asked of the shapes so far, and the rewrites it made.
/// Every answer depends on a gate only by its shape and by which of its
/// cells is asked about, so it is found once for a shape.
struct Asked {
    rewrites: Rewrites,
    /// What the passes below read from a shape, by the shape.
    read: Memo<usize, Read>,
    /// [`Expr::substituted_outcome`], by the shape and the number of the
    /// cell: each outcome that took its place so far, with what it gave.
    /// A cell of a shape is given few outcomes.
    outcomes: Memo<(usize, Cell), Vec<(Outcome, Outcome)>>,
    /// The value of a cell that a gate of a shape defines, by the shape and
    /// the number of the cell.
    values: Memo<(usize, Cell), Rewritten>,
    /// What each [`Substitution`] gave.
    substituted: Memo<Substitution, Rewritten>,
    /// The cells and the [`Substitution`] of the last gate that had a
    /// value put in. The next is written over them.
    last: (Vec<Cell>, Vec<Cell>),
}

/// What inlining reads from the expression of a shape.
struct Read {
    /// What [`Expr::linear_cells`] finds in it.
    linear: Vec<Cell>,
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
            shape.expr.linear_cells(true, &mut linear);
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

    /// The cells that [`Expr::linear_cells`] finds in the gate, that are
    /// `tracked` and that the gate reads once, in the order of the
    /// expression. They take the place of what `candidates` had.
    fn linear_candidates(
        &mut self,
        gate: &Gate,
        tracked: impl Fn(Cell) -> bool,
        candidates: &mut Vec<Cell>,
    ) {
        candidates.clear();
        match gate {
            Gate::Owned(expr) => {
                expr.linear_cells(true, candidates);
                candidates.retain(|&cell| {
                    let mut occurrences = 0;
                    expr.visit_cells(&mut |other| occurrences += usize::from(cell == other));
                    occurrences == 1 && tracked(cell)
                });
            }
            Gate::Shaped(shape, cells) => {
                let linear = self.read(shape).linear.iter();
                let once = linear.filter(|&&number| shape.uses[number as usize] == 1);
                let once = once.map(|&number| cells[number as usize]);
                candidates.extend(once.filter(|&cell| tracked(cell)));
            }
        }
    }

    /// The weight of `cell` in the gate, which is one of its candidates.
    fn coefficient(gate: &Gate, cell: Cell) -> Fp {
        let weight = match gate {
            Gate::Owned(expr) => expr.linear_weight(cell),
            Gate::Shaped(shape, cells) => {
                number_of(cells, cell).and_then(|number| shape.expr.linear_weight(number))
            }
        };
        weight.expect("a candidate is a cell of the gate with a weight")
    }

    /// [`Expr::substituted_outcome`] of the gate.
    fn substituted_outcome(&mut self, gate: &Gate, needle: Cell, replacement: Outcome) -> Outcome {
        match gate {
            Gate::Owned(expr) => expr.substituted_outcome(needle, replacement),
            Gate::Shaped(shape, cells) => {
                let Some(number) = number_of(cells, needle) else {
                    return shape.expr.substituted_outcome(Cell::MAX, replacement);
                };
                let key = (address(shape), number);
                let known = self.outcomes.get(&key);
                let known =
                    known.and_then(|known| known.iter().find(|(given, _)| *given == replacement));
                if let Some(&(_, outcome)) = known {
                    return outcome;
                }
                let outcome = shape.expr.substituted_outcome(number, replacement);
                self.rewrites.hold(shape);
                let known = self.outcomes.entry(key).or_default();
                known.push((replacement, outcome));
                outcome
            }
        }
    }

    /// The value of `cell`, which a gate of `shape` with these `cells`
    /// defines: its shape and its cells.
    fn value(
        &mut self,
        shape: &Arc<Shape>,
        cells: &[Cell],
        cell: Cell,
    ) -> (Arc<Shape>, Box<[Cell]>) {
        let number = number_of(cells, cell).expect("the gate reads the cell that it defines");
        let key = (address(shape), number);
        let value = match self.values.get(&key) {
            Some(known) => known,
            None => {
                let coefficient = shape.expr.linear_weight(number);
                let coefficient = coefficient.expect("the cell that a gate defines has a weight");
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
        let (mut all, mut key) = core::mem::take(&mut self.last);
        // The cells of the gate, and after them the cells of the value
        // that the gate does not read.
        all.clear();
        all.extend_from_slice(cells);
        key.clear();
        let (of_shape, of_value) = (address(shape) as u64, address(value) as u64);
        let halves = |address: u64| [address as Cell, (address >> 32) as Cell];
        key.extend(halves(of_shape));
        key.push(number);
        key.extend(halves(of_value));
        const PLACES: usize = 5;
        for &cell in value_cells {
            key.push(number_of(cells, cell).unwrap_or_else(|| {
                all.push(cell);
                Cell::MAX
            }));
        }
        let gate = match self.substituted.get(&key[..]) {
            Some(known) => known.gate(&all),
            None => {
                // Build it over the numbers of the cells in `all`.
                let mut next = cells.len() as Cell;
                let numbers: Vec<Cell> = (key[PLACES..].iter())
                    .map(|&place| {
                        if place != Cell::MAX {
                            return place;
                        }
                        next += 1;
                        next - 1
                    })
                    .collect();
                let replacement = value.expr.with_cells(&numbers);
                let rewritten =
                    (self.rewrites).shape_of(shape.expr.substituted(number, &replacement));
                self.rewrites.hold(shape);
                self.rewrites.hold(value);
                let gate = rewritten.gate(&all);
                self.substituted.insert(key.as_slice().into(), rewritten);
                gate
            }
        };
        self.last = (all, key);
        gate
    }
}

/// The gates that read each cell that can be inlined, in order.
///
/// A cell has few readers, and thousands of cells have some. So the lists
/// are kept in one place, each with some room, and a cell has the number
/// of its list. A list that outgrows its room moves to the end.
struct Users {
    /// The number of each cell that a gate reads, or has read.
    numbers: CellMap<u32>,
    /// Where the list of each number is among `rows`, how many rows it
    /// has, and how many it has room for.
    lists: Vec<[usize; 3]>,
    rows: Vec<usize>,
}

impl Users {
    /// The readers of each cell, from the cells that each gate reads, as
    /// pieces of the gates in order. A gate may read a cell more than once.
    fn new(found: &[Vec<(usize, Cell)>]) -> Self {
        let mut numbers = CellMap::<u32>::default();
        let mut lists: Vec<[usize; 3]> = Vec::new();
        // One more than the last row that was counted for each number: a
        // cell that a gate reads twice is entered once.
        let mut last: Vec<usize> = Vec::new();
        // The number of the cell of each reading that is counted.
        const AGAIN: u32 = u32::MAX;
        let mut counted = Vec::with_capacity(found.iter().map(Vec::len).sum());
        for &(row, cell) in found.iter().flatten() {
            let next = lists.len() as u32;
            let number = *numbers.entry(cell).or_insert(next);
            if number == next {
                debug_assert!(next != AGAIN);
                lists.push([0; 3]);
                last.push(0);
            }
            let (list, last) = (&mut lists[number as usize], &mut last[number as usize]);
            if *last == row + 1 {
                counted.push(AGAIN);
                continue;
            }
            *last = row + 1;
            list[2] += 1;
            counted.push(number);
        }
        let mut start = 0;
        for list in &mut lists {
            list[0] = start;
            start += list[2];
        }
        let mut rows = vec![0; start];
        for (&(row, _), &number) in found.iter().flatten().zip(&counted) {
            if number == AGAIN {
                continue;
            }
            let list = &mut lists[number as usize];
            rows[list[0] + list[1]] = row;
            list[1] += 1;
        }
        Self {
            numbers,
            lists,
            rows,
        }
    }

    /// The gates that read `cell`, in order.
    fn of(&self, cell: Cell) -> &[usize] {
        match self.numbers.get(&cell) {
            Some(&number) => {
                let [start, len, _] = self.lists[number as usize];
                &self.rows[start..start + len]
            }
            None => &[],
        }
    }

    /// Enter the gate at `row` as a reader of `cell`, if it is not one.
    fn enter(&mut self, cell: Cell, row: usize) {
        let next = self.lists.len() as u32;
        let number = *self.numbers.entry(cell).or_insert(next) as usize;
        if number == self.lists.len() {
            self.lists.push([0; 3]);
        }
        let [start, len, room] = self.lists[number];
        let list = &self.rows[start..start + len];
        // Rows mostly arrive in order.
        let at = if list.last().is_none_or(|&last| last < row) {
            len
        } else {
            match list.binary_search(&row) {
                Ok(_) => return,
                Err(at) => at,
            }
        };
        let start = if len < room {
            start
        } else {
            let moved = self.rows.len();
            let room = (2 * room).max(4);
            self.rows.extend_from_within(start..start + len);
            self.rows.resize(moved + room, 0);
            self.lists[number] = [moved, len, room];
            moved
        };
        self.rows
            .copy_within(start + at..start + len, start + at + 1);
        self.rows[start + at] = row;
        self.lists[number][1] = len + 1;
    }

    /// Take the gate at `row` from the readers of `cell`, if it is one.
    fn leave(&mut self, cell: Cell, row: usize) {
        let Some(&number) = self.numbers.get(&cell) else {
            return;
        };
        let [start, len, _] = self.lists[number as usize];
        if let Ok(at) = self.rows[start..start + len].binary_search(&row) {
            self.rows
                .copy_within(start + at + 1..start + len, start + at);
            self.lists[number as usize][1] = len - 1;
        }
    }
}

/// Enter the gate at `row` as a reader of each of its cells that can be
/// inlined. Returns whether it has one.
fn register(users: &mut Users, row: usize, gate: &Gate, tracked: impl Fn(Cell) -> bool) -> bool {
    let mut any = false;
    gate.each_cell(&mut |cell| {
        if tracked(cell) {
            any = true;
            users.enter(cell, row);
        }
    });
    any
}

fn unregister(users: &mut Users, row: usize, gate: &Gate) {
    gate.each_cell(&mut |cell| users.leave(cell, row));
}

/// The gate at `row` was `old` and is now `new`: take it from the readers
/// of the cells that it read, and enter it as [`register`] does. Returns
/// what [`register`] does.
///
/// A gate that has a value put in place of a cell reads most of the cells
/// that it read before, and it stays a reader of those.
fn reregister(
    users: &mut Users,
    row: usize,
    old: &Gate,
    new: &Gate,
    tracked: impl Fn(Cell) -> bool,
) -> bool {
    let (Gate::Shaped(_, before), Gate::Shaped(_, after)) = (old, new) else {
        unregister(users, row, old);
        return register(users, row, new, tracked);
    };
    for &cell in before.iter() {
        if !after.contains(&cell) {
            users.leave(cell, row);
        }
    }
    let mut any = false;
    for &cell in after.iter() {
        if tracked(cell) {
            any = true;
            if !before.contains(&cell) {
                users.enter(cell, row);
            }
        }
    }
    any
}

impl Layout {
    pub(super) fn inline_private_advice(
        &mut self,
        reserved: &super::cells::Flags,
        inlining: Inlining,
        rewrites: Rewrites,
    ) {
        let mut asked = Asked {
            rewrites,
            read: Memo::default(),
            outcomes: Memo::default(),
            values: Memo::default(),
            substituted: Memo::default(),
            last: Default::default(),
        };
        // Only unrestricted private advice is ever inlined. Most cells are
        // not, so the readers of the others are not kept.
        // Every cell of every gate is asked this. Its width answers for
        // all but the reserved cells, which have a flag each: a table of
        // the answers would be written for every cell of the circuit, and
        // the gates read few of them.
        let (widths, advice_len) = (&self.widths, self.advice_len);
        let tracked = |cell: Cell| {
            let cell = cell as usize;
            cell < advice_len && widths.get(cell) == Fp::NUM_BITS as u8 && !reserved.get(cell)
        };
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
        for &(row, _) in found.iter().flatten() {
            reads[row] = true;
        }
        let mut users = Users::new(&found);
        drop(found);

        // Whether a cell of a gate can be inlined is decided from that gate
        // and from the gates that read the cell: what the cell's value
        // would be as far as its uses can tell, and whether every use fits.
        let decide =
            |asked: &mut Asked, gates: &[(usize, Gate)], users: &Users, row: usize, cell| {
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
                    Outcome::Constant(rest) => {
                        let coefficient = Asked::coefficient(gate, cell);
                        Outcome::Constant(rest * -coefficient.invert().unwrap())
                    }
                    other => other,
                };
                // Without factored gates the compiler materializes each inner
                // product. Keep the shared cell instead of paying for each use.
                let nonlinear = outcome.cost().0 > 1;
                let avoid_nesting = inlining == Inlining::Unfactored && nonlinear;
                let mut readers = users.of(cell).iter().copied().filter(|&other| other != row);
                if inlining == Inlining::FactoredKeepShared
                    && nonlinear
                    && readers.clone().nth(1).is_some()
                {
                    return (outcome, false);
                }
                // Commit the substitution only if every use fits, including
                // uses introduced into earlier rows by previous substitutions.
                let fits = readers.all(|other| {
                    let gate = &gates[other].1;
                    let (degree, terms) = asked.substituted_outcome(gate, cell, outcome).cost();
                    !(avoid_nesting && asked.used_in_product(gate, cell))
                        && degree <= MAX_DEGREE
                        && terms <= MAX_TERMS
                });
                (outcome, fits)
            };

        let mut removed = vec![false; self.gates.len()];
        // What the candidates of a gate are read into, one gate after
        // another.
        let mut linear: Vec<Cell> = Vec::new();
        let mut candidates: Vec<(usize, Cell)> = Vec::new();
        for (row, remove) in removed.iter_mut().enumerate() {
            if !reads[row] {
                continue;
            }
            // The candidates of a gate in the order of the expression: the
            // cells that it reads once, each with how many gates read it.
            asked.linear_candidates(&self.gates[row].1, tracked, &mut linear);
            candidates.clear();
            candidates.extend(linear.iter().filter_map(|&cell| {
                let readers = users.of(cell).len();
                (readers <= MAX_USERS).then_some((readers, cell))
            }));
            // Preserve expression order on ties so the selected layout is deterministic.
            candidates.sort_by_key(|&(readers, _)| readers);
            for &(_, cell) in &candidates {
                let (outcome, fits) = decide(&mut asked, &self.gates, &users, row, cell);
                if !fits {
                    continue;
                }
                // The gate and the readers of the cell get a shape if they
                // have none, and what comes of them is found by shape.
                asked.rewrites.shape(&mut self.gates[row].1);
                let (shape, cells) = (self.gates[row].1.shaped()).expect("was given a shape");
                let (value, value_cells) = asked.value(shape, cells, cell);
                debug_assert_eq!(Outcome::of(&value.expr), outcome);
                let others: Vec<usize> = (users.of(cell).iter().copied())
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
                    reads[other] = reregister(&mut users, other, gate, &next, tracked);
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

    /// The readers of each cell are those that a list of its own for each
    /// cell would have, as gates come and go.
    #[test]
    fn the_readers_of_a_cell_are_the_gates_that_entered_and_did_not_leave() {
        use alloc::collections::BTreeMap;

        let mut seed = 5u64;
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) % n) as usize
        };
        // Gates in order, each reading a few of forty cells, some twice.
        let found: Vec<Vec<(usize, Cell)>> = (0..6)
            .map(|piece| {
                let rows = (0..50).flat_map(|at| {
                    let row = piece * 50 + at;
                    let cells: Vec<_> = (0..next(5)).map(|_| (row, next(40) as Cell)).collect();
                    cells
                });
                rows.collect()
            })
            .collect();
        let mut expected = BTreeMap::<Cell, Vec<usize>>::new();
        for &(row, cell) in found.iter().flatten() {
            let rows = expected.entry(cell).or_default();
            if !rows.contains(&row) {
                rows.push(row);
            }
        }
        let mut users = Users::new(&found);
        let same = |users: &Users, expected: &BTreeMap<Cell, Vec<usize>>| {
            for cell in 0..50 {
                let rows = expected.get(&cell).map_or(&[][..], |rows| rows);
                assert_eq!(users.of(cell), rows, "cell {cell}");
            }
        };
        same(&users, &expected);
        // Cells 40 to 49 have no reader at first.
        let (mut entered, mut left) = (0, 0);
        for _ in 0..20_000 {
            let (cell, row) = (next(50) as Cell, next(400));
            let rows = expected.entry(cell).or_default();
            if next(2) == 0 {
                if let Err(at) = rows.binary_search(&row) {
                    rows.insert(at, row);
                    entered += 1;
                }
                users.enter(cell, row);
            } else {
                if let Ok(at) = rows.binary_search(&row) {
                    rows.remove(at);
                    left += 1;
                }
                users.leave(cell, row);
            }
            same(&users, &expected);
        }
        assert!(entered > 2_000 && left > 2_000, "{entered} {left}");
    }

    /// The candidates of an expression are found without their weights,
    /// and the weight of one that is read once is found for it alone.
    #[test]
    fn the_cells_and_a_weight_are_those_of_the_candidates() {
        let mut seed = 3;
        let (mut cells, mut weights) = (0, 0);
        for _ in 0..20_000 {
            let expr = expr(&mut seed, 5);
            let mut expected = Vec::new();
            expr.linear_candidates(Fp::ONE, &mut expected);
            let mut found = Vec::new();
            expr.linear_cells(true, &mut found);
            let expected_cells: Vec<Cell> = expected.iter().map(|&(cell, _)| cell).collect();
            assert_eq!(found, expected_cells, "{expr:?}");
            cells += found.len();
            for &(cell, weight) in &expected {
                let mut occurrences = 0;
                expr.visit_cells(&mut |other| occurrences += usize::from(cell == other));
                if occurrences == 1 {
                    assert_eq!(expr.linear_weight(cell), Some(weight), "{expr:?}");
                    weights += 1;
                }
            }
        }
        assert!(cells > 5_000 && weights > 2_000, "{cells} {weights}");
    }

    /// A gate that changes is a reader of the cells that entering it anew
    /// would make it one of.
    #[test]
    fn a_gate_that_changes_reads_what_it_would_if_it_were_entered_anew() {
        let mut seed = 17u64;
        let mut next = |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) % n) as usize
        };
        let shape = Arc::new(Shape::of(Expr::constant(Fp::ZERO)).0);
        // A gate of some of thirty cells, in any order.
        let gate = |next: &mut dyn FnMut(u64) -> usize| {
            let mut cells: Vec<Cell> = (0..30).filter(|_| next(3) == 0).collect();
            for at in (1..cells.len()).rev() {
                cells.swap(at, next(at as u64 + 1));
            }
            Gate::Shaped(shape.clone(), cells.into())
        };
        // Every third cell cannot be inlined.
        let tracked = |cell: Cell| !cell.is_multiple_of(3);
        let mut gates: Vec<Gate> = (0..40).map(|_| gate(&mut next)).collect();
        let mut users = Users::new(&[]);
        let mut anew = Users::new(&[]);
        for (row, gate) in gates.iter().enumerate() {
            register(&mut users, row, gate, tracked);
            register(&mut anew, row, gate, tracked);
        }
        for _ in 0..2_000 {
            let row = next(40);
            let new = gate(&mut next);
            let any = reregister(&mut users, row, &gates[row], &new, tracked);
            unregister(&mut anew, row, &gates[row]);
            assert_eq!(any, register(&mut anew, row, &new, tracked));
            gates[row] = new;
            for cell in 0..30 {
                assert_eq!(users.of(cell), anew.of(cell));
                assert!(tracked(cell) || users.of(cell).is_empty());
            }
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
            last: Default::default(),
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
