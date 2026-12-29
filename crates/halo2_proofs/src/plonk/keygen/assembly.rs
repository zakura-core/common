//! Static circuit assembly that does not prepare univariate polynomials: fixed
//! columns, selectors and copy cycles. Native key generation keeps its own assembly.

use std::{
    collections::{BTreeMap, VecDeque},
    ops::Range,
    sync::{Arc, Mutex},
};

use ff::Field;

use super::super::{
    Assigned, Error,
    circuit::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Expression, Fixed,
        FloorPlanner, Instance, Selector,
    },
    lookup, permutation,
};
use crate::circuit::Value;

/// What a fixed column is given.
#[derive(Clone, Copy, Debug)]
enum Given<F> {
    /// A row and its value.
    Cell(usize, F),
    /// A row, and the numerator and denominator of its value.
    Fraction(usize, F, F),
    /// A value for every row from the given one to the last usable one.
    Fill(usize, F),
}

/// A fixed column of a synthesized circuit, as far as it was given: its
/// values, and for each row the place of the row's value among them.
///
/// A circuit of thousands of rows is given a few values in most of its fixed
/// columns, and most rows of a column are zero. A row is a small number
/// here, in place of a field element, so the columns of a circuit are a
/// fraction of the memory, and whether a row is zero is read from the row
/// alone: it is zero exactly if its place is 0.
///
/// The rows after the last one of the column are zero.
#[derive(Clone, Debug)]
pub struct FixedColumn<F> {
    /// The first value is zero. No row refers to another value that is
    /// zero. A value may be held more than once, and a value that no row
    /// refers to is left from a cell that was given another value later.
    values: Vec<F>,
    places: Vec<u32>,
}

impl<F: Field> FixedColumn<F> {
    /// Whether the first value is zero and every row refers to it or to a
    /// value that is not zero.
    fn zero_is_first_alone(&self) -> bool {
        let held = |place: &u32| {
            (self.values.get(*place as usize)).is_some_and(|value| !bool::from(value.is_zero()))
        };
        (self.values.first()).is_some_and(|zero| bool::from(zero.is_zero()))
            && self.places.iter().all(|place| *place == 0 || held(place))
    }

    /// The number of rows that the column was given. The rows after them
    /// are zero.
    pub fn len(&self) -> usize {
        self.places.len()
    }

    /// Whether the column was given no row.
    pub fn is_empty(&self) -> bool {
        self.places.is_empty()
    }

    /// The value of a row, which is zero on the rows after those that the
    /// column was given.
    #[inline]
    pub fn cell(&self, row: usize) -> F {
        match self.places.get(row) {
            Some(&place) => self.values[place as usize],
            None => F::ZERO,
        }
    }

    /// The values that the rows refer to. The first is zero.
    pub fn values(&self) -> &[F] {
        &self.values
    }

    /// For each row that the column was given, the place of its value in
    /// [`Self::values`]. A row is zero exactly if its place is 0.
    pub fn places(&self) -> &[u32] {
        &self.places
    }
}

/// A fixed column as far as it was given, from what it was given in order,
/// with the numerator and denominator of each row that holds a fraction.
/// Such a row is zero in the column, until its fraction is worked out.
/// `end` is the row after the last that a fill reaches.
///
/// The rows after the last given one are zero and are not written. The
/// last value given to a cell is the one it holds.
fn fixed_column<F: Field>(
    given: &[Given<F>],
    end: usize,
) -> (FixedColumn<F>, BTreeMap<usize, (F, F)>) {
    // The length the column ends with, so that it is asked for once.
    let rows = given.iter().fold(0, |rows: usize, given| match *given {
        Given::Cell(row, _) | Given::Fraction(row, ..) => rows.max(row + 1),
        Given::Fill(from, _) => from.max(end),
    });
    let mut places: Vec<u32> = Vec::with_capacity(rows);
    // A value for each thing given, at most, and zero.
    let mut values = Vec::with_capacity(given.len() + 1);
    values.push(F::ZERO);
    // The place of a value that is held from now on. Zero has one place.
    let held = |values: &mut Vec<F>, value: F| -> u32 {
        if bool::from(value.is_zero()) {
            return 0;
        }
        values.push(value);
        u32::try_from(values.len() - 1).expect("a column is given fewer than 2^32 values")
    };
    let mut fractions = BTreeMap::new();
    for given in given {
        match *given {
            Given::Cell(row, value) => {
                if places.len() <= row {
                    places.resize(row + 1, 0);
                }
                places[row] = held(&mut values, value);
                // The cell may have held a fraction before.
                if !fractions.is_empty() {
                    fractions.remove(&row);
                }
            }
            Given::Fraction(row, numerator, denominator) => {
                if places.len() <= row {
                    places.resize(row + 1, 0);
                }
                // Zero until the fraction is worked out, and the row is
                // given the place then if the fraction is not zero.
                places[row] = 0;
                fractions.insert(row, (numerator, denominator));
            }
            Given::Fill(from, filler) => {
                places.truncate(from);
                places.resize(from, 0);
                let filler = held(&mut values, filler);
                places.resize(from.max(end), filler);
                fractions.retain(|&row, _| row < from);
            }
        }
    }
    debug_assert_eq!(places.len(), rows);
    (FixedColumn { values, places }, fractions)
}

/// The copies of a circuit, whose cycles are joined on another worker while
/// the circuit is synthesized.
///
/// Joining the cycles of a copy reads and writes tables of every cell that
/// a copy has named, and nothing that the synthesis reads before it ends.
/// So a copy is only checked and written down when it is made. The copies
/// are joined in the order they were made, which is what the cycles depend
/// on, by whichever worker is free, or when the circuit is finished.
#[derive(Debug)]
struct Copies {
    places: permutation::keygen::Places,
    /// The copies made since the last ones were handed over.
    made: Vec<(u32, u32)>,
    joining: Arc<Joining>,
}

/// The copies that are handed over, and the cycles they are joined in.
#[derive(Debug)]
struct Joining {
    /// The copies that are not joined yet, oldest first.
    waiting: Mutex<VecDeque<Vec<(u32, u32)>>>,
    /// Only the holder takes from `waiting`, so the copies are joined in
    /// order. `None` once the circuit is finished.
    cycles: Mutex<Option<permutation::keygen::CopyCycles>>,
}

impl Joining {
    /// Join the copies that wait, oldest first, in `cycles`.
    fn join(&self, cycles: &mut permutation::keygen::CopyCycles) {
        loop {
            // Not kept while the copies are joined: the synthesis hands
            // more over meanwhile.
            let next = self
                .waiting
                .lock()
                .expect("no panic with the lock")
                .pop_front();
            let Some(copies) = next else { break };
            for (left, right) in copies {
                cycles.join(left, right);
            }
        }
    }
}

impl Copies {
    /// How many copies are handed over at once.
    const AT_ONCE: usize = 1 << 11;

    fn new(cycles: permutation::keygen::CopyCycles) -> Self {
        Self {
            places: cycles.places(),
            made: Vec::new(),
            joining: Arc::new(Joining {
                waiting: Mutex::new(VecDeque::new()),
                cycles: Mutex::new(Some(cycles)),
            }),
        }
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        let copy = (self.places).of(left_column, left_row, right_column, right_row)?;
        if self.made.capacity() == 0 {
            self.made.reserve_exact(Self::AT_ONCE);
        }
        self.made.push(copy);
        if self.made.len() == Self::AT_ONCE {
            self.hand_over();
            // Nothing waits for this. A worker that is free joins what
            // waits, and `finish` joins whatever is left then. With one
            // worker, which may be the one that synthesizes, that is all.
            #[cfg(feature = "multicore")]
            if crate::multicore::current_num_threads() > 1 {
                let joining = Arc::clone(&self.joining);
                maybe_rayon::spawn(move || {
                    let mut cycles = joining.cycles.lock().expect("no panic with the lock");
                    if let Some(cycles) = cycles.as_mut() {
                        joining.join(cycles);
                    }
                });
            }
        }
        Ok(())
    }

    fn hand_over(&mut self) {
        let copies = core::mem::take(&mut self.made);
        let mut waiting = (self.joining.waiting.lock()).expect("no panic with the lock");
        waiting.push_back(copies);
    }

    /// The cycles of all the copies, without what only joining them needed.
    fn finish(mut self) -> permutation::keygen::CopyCycles {
        self.hand_over();
        let mut cycles = (self.joining.cycles.lock()).expect("no panic with the lock");
        let mut cycles = cycles.take().expect("the cycles are taken once, here");
        self.joining.join(&mut cycles);
        cycles.finish()
    }
}

/// Records the fixed cells, selectors and copies of a circuit during synthesis.
#[derive(Debug)]
pub struct Assembly<F: Field> {
    pub(super) k: u32,
    // What each fixed column was given, in order. A column is written when
    // the circuit is finished: its rows are fresh memory then, and the
    // columns are written beside each other, where writing a cell as it is
    // assigned waits for its page on the thread that runs the circuit.
    fixed: Vec<Vec<Given<F>>>,
    copies: Copies,
    pub(super) selectors: Vec<Vec<bool>>,
    // A range of available rows for assignment and copies.
    pub(super) usable_rows: Range<usize>,
    // The advice columns that require binary bindings, and their assigned cells.
    binary_bound: Vec<usize>,
    binary_bound_cells: Vec<(usize, usize)>,
}

/// A synthesized circuit whose selectors are compressed into fixed columns.
#[derive(Debug)]
pub struct Assembled<F: Field> {
    cs: ConstraintSystem<F>,
    permutation: permutation::keygen::CopyCycles,
    /// The values of the fixed columns, with the compressed selectors last.
    ///
    /// A column has at most [`Self::rows`] rows and can have fewer: it ends
    /// with the last row that was assigned, or that one of its selectors is
    /// enabled on, and every row after that is zero. A circuit has many
    /// fixed columns, and most are zero from early on. [`Self::fixed_cell`]
    /// gives the value of any row.
    pub fixed: Vec<FixedColumn<F>>,
    /// The rows available for assignments and copies.
    pub usable_rows: Range<usize>,
    /// The number of rows.
    pub rows: usize,
    /// The assigned cells, as distinct (column index, row) pairs in order, of the
    /// advice columns that require binary bindings.
    pub binary_bound_cells: Vec<(usize, usize)>,
}

impl<F: Field> Assembled<F> {
    /// Returns the value of a fixed column on a row, which is zero on the
    /// rows after those that [`Self::fixed`] holds.
    ///
    /// # Panics
    ///
    /// Panics if there is no such column.
    pub fn fixed_cell(&self, column: usize, row: usize) -> F {
        self.fixed[column].cell(row)
    }

    /// Returns the number of advice columns.
    pub fn num_advice_columns(&self) -> usize {
        self.cs.num_advice_columns
    }

    /// Returns the number of instance columns.
    pub fn num_instance_columns(&self) -> usize {
        self.cs.num_instance_columns
    }

    /// Returns the indices of the advice columns that require binary bindings.
    pub fn binary_bound_advice(&self) -> impl Iterator<Item = usize> {
        self.cs.binary_bound_advice.keys().copied()
    }

    /// Returns each advice column whose cells have a required bit width, with the width.
    pub fn advice_widths(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.cs
            .advice_widths
            .iter()
            .map(|(&column, &width)| (column, width))
    }

    /// Returns the configured context of a binary binding for the advice column.
    pub fn binary_binding_context(&self, column: usize) -> Option<&[u8]> {
        self.cs
            .binary_bound_advice
            .get(&column)
            .map(|requirement| requirement.context.as_ref())
    }

    /// Returns the required bit width if the column needs exact binary bindings.
    pub fn binary_binding_exact_width(&self, column: usize) -> Option<usize> {
        self.cs
            .binary_bound_advice
            .get(&column)
            .and_then(|requirement| requirement.exact_width)
    }

    /// Returns the type and index of each column in the permutation argument.
    pub fn copy_columns(&self) -> Vec<(Any, usize)> {
        let columns = self.cs.permutation.get_columns();
        columns
            .iter()
            .map(|column| (*column.column_type(), column.index()))
            .collect()
    }

    /// Returns the copy cycles. A cell of them is a position in
    /// [`Self::copy_columns`] and a row.
    pub fn copy_cycles(&self) -> &permutation::keygen::CopyCycles {
        &self.permutation
    }

    /// Returns the polynomials of all gates, in order.
    pub fn gate_polynomials(&self) -> impl Iterator<Item = &Expression<F>> {
        self.cs.gates.iter().flat_map(|gate| gate.polynomials())
    }

    /// Returns the lookup arguments, in order.
    pub fn lookups(&self) -> &[lookup::Argument<F>] {
        &self.cs.lookups
    }
}

/// Synthesizes a configured circuit over `2^k` rows without evaluating its witness.
pub fn assemble<F, ConcreteCircuit>(
    k: u32,
    cs: ConstraintSystem<F>,
    config: ConcreteCircuit::Config,
    circuit: &ConcreteCircuit,
) -> Result<Assembled<F>, Error>
where
    F: Field,
    ConcreteCircuit: Circuit<F>,
{
    let mut assembly = Assembly::new(k, &cs)?;

    // Synthesize the circuit to obtain URS
    ConcreteCircuit::FloorPlanner::synthesize(
        &mut assembly,
        circuit,
        config,
        cs.constants.clone(),
    )?;

    Ok(assembly.finish(cs))
}

impl<F: Field> Assembly<F> {
    /// Creates an empty assembly over `2^k` rows for a configured circuit.
    pub fn new(k: u32, cs: &ConstraintSystem<F>) -> Result<Self, Error> {
        if cs.invalid_query {
            return Err(Error::Synthesis);
        }
        let rows = 1usize.checked_shl(k).ok_or(Error::BoundsFailure)?;
        if rows < cs.minimum_rows() {
            return Err(Error::not_enough_rows_available(k));
        }

        Ok(Self {
            k,
            fixed: vec![Vec::new(); cs.num_fixed_columns],
            copies: Copies::new(permutation::keygen::CopyCycles::new(rows, &cs.permutation)?),
            // Each asked for by itself, so that the allocator hands out rows
            // that are false already and nothing is written to them here.
            selectors: (0..cs.num_selectors).map(|_| vec![false; rows]).collect(),
            usable_rows: 0..rows - (cs.blinding_factors() + 1),
            binary_bound: cs.binary_bound_advice.keys().copied().collect(),
            binary_bound_cells: Vec::new(),
        })
    }
}

impl<F: Field> Assembly<F> {
    /// Compresses the selectors and evaluates the fixed columns. `cs` must be the
    /// constraint system that this assembly was created for.
    pub fn finish(self, cs: ConstraintSystem<F>) -> Assembled<F> {
        let rows = 1usize << self.k;
        let end = self.usable_rows.end;
        let (copies, given, selectors) = (self.copies, self.fixed, self.selectors);
        // The cycles, the fixed columns and the selectors do not depend on
        // one another, and nothing else runs beside the synthesis, so the
        // workers are free: they take the three at once, and a column each.
        let fixed_columns = || {
            #[cfg(feature = "multicore")]
            let columns: Vec<_> = {
                use crate::multicore::{IntoParallelIterator, ParallelIterator};
                (given.into_par_iter())
                    .map(|given| fixed_column(&given, end))
                    .collect()
            };
            #[cfg(not(feature = "multicore"))]
            let columns: Vec<_> = (given.iter())
                .map(|given| fixed_column(given, end))
                .collect();
            let (mut fixed, fractions): (Vec<FixedColumn<F>>, Vec<_>) = columns.into_iter().unzip();
            // A fraction needs its denominator inverted, which is done for
            // all of them at once. A zero denominator gives zero. Fixed
            // columns seldom hold a fraction.
            if fractions.iter().any(|column| !column.is_empty()) {
                use ff::BatchInvert;
                let cells = || {
                    (fractions.iter().enumerate()).flat_map(|(column, rows)| {
                        rows.iter().map(move |(&row, of)| (column, row, of))
                    })
                };
                let mut denominators: Vec<F> =
                    cells().map(|(.., &(_, denominator))| denominator).collect();
                denominators.iter_mut().batch_invert();
                for ((column, row, &(numerator, _)), inverse) in cells().zip(denominators) {
                    let (value, column) = (numerator * inverse, &mut fixed[column]);
                    if !bool::from(value.is_zero()) {
                        column.values.push(value);
                        column.places[row] = u32::try_from(column.values.len() - 1)
                            .expect("a column is given fewer than 2^32 values");
                    }
                }
            }
            fixed
        };
        let ((permutation, mut fixed), (cs, selector_polys, _)) = crate::multicore::join(
            || crate::multicore::join(|| copies.finish(), fixed_columns),
            // A column is kept as far as it was assigned, and a selector's
            // as far as it is enabled. The rows after that are zero, and
            // nothing is written for them.
            || cs.compress_selectors_as_places(selectors),
        );
        debug_assert!(fixed.iter().all(|column| column.len() <= rows));
        // A selector's column has zero first and no other zero.
        let selector_columns =
            (selector_polys.into_iter()).map(|(values, places)| FixedColumn { values, places });
        fixed.extend(selector_columns);
        debug_assert!(fixed.iter().all(FixedColumn::zero_is_first_alone));
        let binary_bound_cells = {
            let mut cells = self.binary_bound_cells;
            cells.sort_unstable();
            cells.dedup();
            cells
        };

        Assembled {
            cs,
            fixed,
            permutation,
            usable_rows: self.usable_rows,
            rows,
            binary_bound_cells,
        }
    }
}

impl<F: Field> Assignment<F> for Assembly<F> {
    fn enter_region<NR, N>(&mut self, _: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
        // Do nothing; we don't care about regions in this context.
    }

    fn exit_region(&mut self) {
        // Do nothing; we don't care about regions in this context.
    }

    fn enable_selector<A, AR>(&mut self, _: A, selector: &Selector, row: usize) -> Result<(), Error>
    where
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        self.selectors[selector.0][row] = true;

        Ok(())
    }

    fn query_instance(&self, _: Column<Instance>, row: usize) -> Result<Value<F>, Error> {
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        // There is no instance in this context.
        Ok(Value::unknown())
    }

    fn assign_advice<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Advice>,
        row: usize,
        _: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Assigned<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        // Record delegated addresses without evaluating any advice.
        if self.binary_bound.contains(&column.index()) {
            self.binary_bound_cells.push((column.index(), row));
        }
        Ok(())
    }

    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Fixed>,
        row: usize,
        to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Assigned<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        // The usable rows are all rows of the column, so only the column
        // itself can be out of bounds.
        let col = self
            .fixed
            .get_mut(column.index())
            .ok_or(Error::BoundsFailure)?;
        col.push(match to().into_field().assign()? {
            Assigned::Zero => Given::Cell(row, F::ZERO),
            Assigned::Trivial(value) => Given::Cell(row, value),
            Assigned::Rational(numerator, denominator) => {
                Given::Fraction(row, numerator, denominator)
            }
        });

        Ok(())
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        if !self.usable_rows.contains(&left_row) || !self.usable_rows.contains(&right_row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        self.copies
            .copy(left_column, left_row, right_column, right_row)
    }

    fn fill_from_row(
        &mut self,
        column: Column<Fixed>,
        from_row: usize,
        to: Value<Assigned<F>>,
    ) -> Result<(), Error> {
        if !self.usable_rows.contains(&from_row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        let col = self
            .fixed
            .get_mut(column.index())
            .ok_or(Error::BoundsFailure)?;

        // One value for all the rows, so a fraction is worked out here.
        col.push(Given::Fill(from_row, to.assign()?.evaluate()));

        Ok(())
    }

    fn push_namespace<NR, N>(&mut self, _: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
        // Do nothing; we don't care about namespaces in this context.
    }

    fn pop_namespace(&mut self, _: Option<String>) {
        // Do nothing; we don't care about namespaces in this context.
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pasta_curves::Fp;

    use crate::plonk::ConstraintSystem;

    /// What `finish` leaves in the first rows of the only fixed column. With
    /// `rest`, the rows after them are zero.
    fn column(
        assign: impl FnOnce(&mut Assembly<Fp>, Column<Fixed>),
        rows: usize,
        rest: bool,
    ) -> Vec<Fp> {
        let mut cs = ConstraintSystem::<Fp>::default();
        let column = cs.fixed_column();
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assign(&mut assembly, column);
        let done = assembly.finish(cs);
        assert!(done.fixed[0].len() <= 16);
        let whole: Vec<Fp> = (0..16).map(|row| done.fixed_cell(0, row)).collect();
        // A row says by its place alone whether it is zero, and the value
        // of a row is the one in its place.
        let column = &done.fixed[0];
        assert!(column.zero_is_first_alone());
        assert_eq!(column.is_empty(), column.len() == 0);
        for (row, &place) in column.places().iter().enumerate() {
            assert_eq!(column.values()[place as usize], whole[row]);
            assert_eq!(place == 0, whole[row] == Fp::ZERO, "row {row}");
        }
        let zero = whole[rows..].iter().all(|value| *value == Fp::ZERO);
        assert!(zero || !rest);
        whole[..rows].to_vec()
    }

    fn put(assembly: &mut Assembly<Fp>, column: Column<Fixed>, row: usize, value: Assigned<Fp>) {
        (assembly.assign_fixed(|| "", column, row, || Value::known(value))).unwrap();
    }

    #[test]
    fn fixed_fractions_are_evaluated_in_place_and_zero_denominators_give_zero() {
        let fraction = |numerator, denominator: u64| {
            Assigned::Rational(Fp::from(numerator), Fp::from(denominator))
        };
        let values = column(
            |assembly, column| {
                put(assembly, column, 1, fraction(6, 2));
                put(assembly, column, 2, fraction(5, 0));
                put(assembly, column, 4, Assigned::Trivial(Fp::from(7)));
                put(assembly, column, 5, fraction(9, 3));
            },
            6,
            true,
        );
        let expected = [0, 3, 0, 0, 7, 3].map(Fp::from);
        assert_eq!(values, expected);
    }

    /// The last value assigned to a cell is the one it holds, whether the
    /// earlier one or the later one is the fraction.
    #[test]
    fn a_fixed_cell_holds_what_it_was_assigned_last() {
        let half_of_eight = Assigned::Rational(Fp::from(8), Fp::from(2));
        let values = column(
            |assembly, column| {
                put(assembly, column, 0, half_of_eight);
                put(assembly, column, 0, Assigned::Trivial(Fp::from(5)));
                put(assembly, column, 1, Assigned::Trivial(Fp::from(5)));
                put(assembly, column, 1, half_of_eight);
                put(assembly, column, 2, half_of_eight);
                put(assembly, column, 2, Assigned::Zero);
            },
            3,
            true,
        );
        assert_eq!(values, [5, 4, 0].map(Fp::from));
    }

    /// A fill replaces the rows from its first one, fractions among them,
    /// and may itself be a fraction.
    #[test]
    fn a_fill_replaces_the_fractions_of_its_rows() {
        let third_of_nine = Assigned::Rational(Fp::from(9), Fp::from(3));
        let values = column(
            |assembly, column| {
                put(assembly, column, 0, third_of_nine);
                put(assembly, column, 3, third_of_nine);
                let filler = Value::known(Assigned::Rational(Fp::from(8), Fp::from(4)));
                assembly.fill_from_row(column, 2, filler).unwrap();
            },
            5,
            false,
        );
        assert_eq!(values, [3, 0, 2, 2, 2].map(Fp::from));
    }

    /// A selector's column says where the selector is enabled by the places
    /// of its rows, and ends with the last row that it is enabled on.
    #[test]
    fn a_selector_column_has_a_place_for_each_row_to_its_last_enabled_one() {
        let mut cs = ConstraintSystem::<Fp>::default();
        let advice = cs.advice_column();
        let (first, second) = (cs.selector(), cs.selector());
        // Two gates of one degree, on rows that they do not share, are
        // combined in one column. A selector outside any gate has its own.
        for selector in [first, second] {
            cs.create_gate("on", |meta| {
                let on = meta.query_selector(selector);
                [on * meta.query_advice(advice, crate::poly::Rotation::cur())]
            });
        }
        // A gate of a higher degree leaves room for the two in one column.
        cs.create_gate("high", |meta| {
            let advice = meta.query_advice(advice, crate::poly::Rotation::cur());
            let square = advice.clone() * advice.clone();
            [square.clone() * square * advice]
        });
        let third = cs.complex_selector();
        let mut assembly = Assembly::new(4, &cs).unwrap();
        for (selector, rows) in [(first, [1, 4]), (second, [2, 7]), (third, [0, 3])] {
            for row in rows {
                assembly.enable_selector(|| "", &selector, row).unwrap();
            }
        }
        let done = assembly.finish(cs);
        assert_eq!(done.fixed.len(), 2);
        let rows = |column: usize| -> Vec<u64> {
            let column = &done.fixed[column];
            assert!(column.zero_is_first_alone());
            (0..column.len())
                .map(|row| {
                    let value = column.cell(row);
                    (0..4u64)
                        .find(|n| Fp::from(*n) == value)
                        .expect("a small number")
                })
                .collect()
        };
        // The selector by itself comes first, and is one where it is enabled.
        assert_eq!(rows(0), [1, 0, 0, 1]);
        // The combined column has the number of each selector on its rows.
        assert_eq!(rows(1), [0, 1, 2, 0, 1, 0, 0, 2]);
        assert_eq!(done.fixed_cell(1, 8), Fp::ZERO);
        assert_eq!(done.fixed_cell(1, 15), Fp::ZERO);
    }

    /// Copies are handed over to be joined while more are made. The cycles
    /// are the ones that joining each copy as it is made gives, with the
    /// cells in the same order.
    #[test]
    fn copies_joined_later_give_the_cycles_of_copies_joined_at_once() {
        const K: u32 = 9;
        let mut cs = ConstraintSystem::<Fp>::default();
        let columns: Vec<Column<Any>> = (0..3).map(|_| cs.advice_column().into()).collect();
        for column in &columns {
            cs.enable_equality(*column);
        }
        let mut assembly = Assembly::new(K, &cs).unwrap();
        let mut at_once = permutation::keygen::CopyCycles::new(1 << K, &cs.permutation).unwrap();
        let usable = assembly.usable_rows.end;
        // More copies than are handed over at once, several times over,
        // and some left for `finish`. Most cells are named many times.
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = |below: usize| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize % below
        };
        for _ in 0..3 * Copies::AT_ONCE + 17 {
            let (left, right) = (columns[next(3)], columns[next(3)]);
            let (left_row, right_row) = (next(usable), next(usable));
            assembly.copy(left, left_row, right, right_row).unwrap();
            at_once.copy(left, left_row, right, right_row).unwrap();
        }
        // A copy that is refused is refused when it is made.
        assert!(assembly.copy(columns[0], 0, columns[1], usable).is_err());
        let outside: Column<Any> = cs.advice_column().into();
        assert!(assembly.copy(columns[0], 0, outside, 0).is_err());

        let done = assembly.finish(cs);
        let cycles = done.copy_cycles();
        let named: Vec<_> = cycles.named().collect();
        assert_eq!(named, at_once.named().collect::<Vec<_>>());
        assert!(named.len() > 1000);
        for (column, row) in named {
            assert_eq!(cycles.next(column, row), at_once.next(column, row));
        }
    }
}
