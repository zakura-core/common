use alloc::{format, string::String, vec, vec::Vec};
use core::cmp;
use core::fmt;
use core::marker::PhantomData;

use ff::Field;

use crate::{
    circuit::{
        Cell, Layouter, Region, RegionIndex, RegionStart, Table, TableLayouter, Value,
        layouter::{ColumnRows, RegionLayouter, RegionShape},
        table_layouter::{SimpleTableLayouter, compute_table_lengths},
    },
    plonk::{
        Advice, Any, Assigned, Assignment, Circuit, Column, Error, Fixed, FloorPlanner, Instance,
        PlacedRegion, Selector, TableColumn,
    },
};

/// A simple [`FloorPlanner`] that performs minimal optimizations.
///
/// This floor planner is suitable for debugging circuits. It aims to reflect the circuit
/// "business logic" in the circuit layout as closely as possible. It uses a single-pass
/// layouter that does not reorder regions for optimal packing.
#[derive(Debug)]
pub struct SimpleFloorPlanner;

impl FloorPlanner for SimpleFloorPlanner {
    fn synthesize<F: Field, CS: Assignment<F>, C: Circuit<F>>(
        cs: &mut CS,
        circuit: &C,
        config: C::Config,
        constants: Vec<Column<Fixed>>,
    ) -> Result<(), Error> {
        let layouter = SingleChipLayouter::new(cs, constants)?;
        circuit.synthesize(config, layouter)
    }
}

/// A [`Layouter`] for a single-chip circuit.
pub struct SingleChipLayouter<'a, F: Field, CS: Assignment<F> + 'a> {
    cs: &'a mut CS,
    constants: Vec<Column<Fixed>>,
    /// Stores the starting row for each region.
    regions: Vec<RegionStart>,
    /// Stores the first empty row for each column.
    columns: ColumnRows,
    /// Stores the table fixed columns.
    table_columns: Vec<TableColumn>,
    /// What the last region that was run once asked for, kept for its room.
    asked: AskedOf<F>,
    /// Whether the assignment said where a region goes. Release builds
    /// then keep only the constants column's next free row in `columns`.
    placed: bool,
    _marker: PhantomData<F>,
}

impl<'a, F: Field, CS: Assignment<F> + 'a> fmt::Debug for SingleChipLayouter<'a, F, CS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SingleChipLayouter")
            .field("regions", &self.regions)
            .field("columns", &self.columns)
            .finish()
    }
}

impl<'a, F: Field, CS: Assignment<F>> SingleChipLayouter<'a, F, CS> {
    /// Creates a new single-chip layouter.
    pub fn new(cs: &'a mut CS, constants: Vec<Column<Fixed>>) -> Result<Self, Error> {
        let ret = SingleChipLayouter {
            cs,
            constants,
            regions: vec![],
            columns: ColumnRows::default(),
            table_columns: vec![],
            asked: AskedOf::default(),
            placed: false,
            _marker: PhantomData,
        };
        Ok(ret)
    }
}

impl<'a, F: Field, CS: Assignment<F> + 'a> Layouter<F> for SingleChipLayouter<'a, F, CS> {
    type Root = Self;

    fn assign_region<A, AR, N, NR>(&mut self, name: N, mut assignment: A) -> Result<AR, Error>
    where
        A: FnMut(Region<'_, F>) -> Result<AR, Error>,
        N: Fn() -> NR,
        NR: Into<String>,
    {
        let region_index = self.regions.len();

        // An assignment that remembers where this region went has it run
        // once. Debug builds find its shape as well, and compare.
        match self.cs.placed_region(region_index) {
            Some(placed) => {
                if cfg!(debug_assertions) {
                    let mut shape = RegionShape::new(region_index.into());
                    let region: &mut dyn RegionLayouter<F> = &mut shape;
                    assignment(region.into())?;
                    assert_eq!(self.place(shape), placed, "a region moved");
                }
                return self.assign_placed_region(name, assignment, placed);
            }
            // The assignment answers for every region or for none.
            None if self.placed => return Err(Error::Synthesis),
            None => {}
        }

        // Get shape of the region. An assignment that skips advice gets
        // nothing from a second run that the first cannot write down, so
        // its regions are run once.
        let once = self.cs.skips_advice();
        let mut shape = RegionShape::new(region_index.into());
        let mut asked = AskedOf::default();
        let mut first = None;
        if once {
            let mut region = AskedRegion {
                shape,
                cs: &*self.cs,
                asked: core::mem::take(&mut self.asked),
                constants: vec![],
            };
            first = Some({
                let region: &mut dyn RegionLayouter<F> = &mut region;
                assignment(region.into())
            }?);
            shape = region.shape;
            asked = region.asked;
            asked.constants = region.constants;
        } else {
            let region: &mut dyn RegionLayouter<F> = &mut shape;
            assignment(region.into())?;
        }

        let placed = self.place(shape);
        let region_start = placed.start;
        self.regions.push(region_start.into());
        self.cs.region_placed(region_index, placed);

        // Assign region cells.
        self.cs.enter_region(name);
        let (result, constants_to_assign) = match first {
            Some(result) => {
                let passed = asked.pass_on(self.cs, &self.regions, region_start);
                let constants = core::mem::take(&mut asked.constants);
                asked.clear();
                self.asked = asked;
                passed?;
                (result, constants)
            }
            None => {
                let mut region = SingleChipLayouterRegion::new(self, region_index.into());
                let result = {
                    let region: &mut dyn RegionLayouter<F> = &mut region;
                    assignment(region.into())
                }?;
                (result, region.constants)
            }
        };
        self.cs.exit_region();
        self.assign_constants(constants_to_assign)?;
        Ok(result)
    }

    fn assign_table<A, N, NR>(&mut self, name: N, mut assignment: A) -> Result<(), Error>
    where
        A: FnMut(Table<'_, F>) -> Result<(), Error>,
        N: Fn() -> NR,
        NR: Into<String>,
    {
        // Maintenance hazard: there is near-duplicate code in `v1::AssignmentPass::assign_table`.
        // Assign table cells.
        self.cs.enter_region(name);
        let mut table = SimpleTableLayouter::new(self.cs, &self.table_columns);
        {
            let table: &mut dyn TableLayouter<F> = &mut table;
            assignment(table.into())
        }?;
        let default_and_assigned = table.default_and_assigned;
        self.cs.exit_region();

        // Check that all table columns have the same length `first_unused`,
        // and all cells up to that length are assigned.
        let first_unused = compute_table_lengths(&default_and_assigned)?;

        // Record these columns so that we can prevent them from being used again.
        for (column, _) in &default_and_assigned {
            self.table_columns.push(*column);
        }

        for (col, (default_val, _)) in default_and_assigned {
            // default_val must be Some because we must have assigned
            // at least one cell in each column, and in that case we checked
            // that all cells up to first_unused were assigned.
            self.cs
                .fill_from_row(col.inner(), first_unused, default_val.unwrap())?;
        }

        Ok(())
    }

    fn constrain_instance(
        &mut self,
        cell: Cell,
        instance: Column<Instance>,
        row: usize,
    ) -> Result<(), Error> {
        self.cs.copy(
            cell.column,
            *self.regions[*cell.region_index] + cell.row_offset,
            instance.into(),
            row,
        )
    }

    fn get_root(&mut self) -> &mut Self::Root {
        self
    }

    fn push_namespace<NR, N>(&mut self, name_fn: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
        self.cs.push_namespace(name_fn)
    }

    fn pop_namespace(&mut self, gadget_name: Option<String>) {
        self.cs.pop_namespace(gadget_name)
    }
}

impl<'a, F: Field, CS: Assignment<F> + 'a> SingleChipLayouter<'a, F, CS> {
    /// Lay out a region of this shape. We implement the simplest approach
    /// here: position the region starting at the earliest row for which none
    /// of the columns are in use.
    fn place(&mut self, shape: RegionShape) -> PlacedRegion {
        let mut start = 0;
        for &column in &shape.distinct {
            start = cmp::max(start, self.columns.get(column));
        }

        // Update column usage information.
        for column in shape.distinct {
            *self.columns.row_mut(column) = start + shape.row_count;
        }
        let constants = (self.constants.first()).map_or(0, |&column| {
            self.columns.get(Column::<Any>::from(column).into())
        });
        PlacedRegion { start, constants }
    }

    /// Run a region once, at the place that the assignment remembers.
    fn assign_placed_region<A, AR, N, NR>(
        &mut self,
        name: N,
        mut assignment: A,
        placed: PlacedRegion,
    ) -> Result<AR, Error>
    where
        A: FnMut(Region<'_, F>) -> Result<AR, Error>,
        N: Fn() -> NR,
        NR: Into<String>,
    {
        let region_index = self.regions.len();
        self.placed = true;
        self.regions.push(placed.start.into());
        self.cs.enter_region(name);
        let mut region = SingleChipLayouterRegion::new(self, region_index.into());
        let result = {
            let region: &mut dyn RegionLayouter<F> = &mut region;
            assignment(region.into())
        }?;
        let constants = region.constants;
        self.cs.exit_region();
        if let Some(&column) = self.constants.first() {
            *self.columns.row_mut(Column::<Any>::from(column).into()) = placed.constants;
        }
        self.assign_constants(constants)?;
        Ok(result)
    }

    /// Assign a region's constants. For the simple floor planner, we assign
    /// constants in order in the first `constants` column.
    fn assign_constants(
        &mut self,
        constants_to_assign: Vec<(Assigned<F>, Cell)>,
    ) -> Result<(), Error> {
        if self.constants.is_empty() {
            if !constants_to_assign.is_empty() {
                return Err(Error::NotEnoughColumnsForConstants);
            }
        } else {
            let constants_column = self.constants[0];
            let next_constant_row = self
                .columns
                .row_mut(Column::<Any>::from(constants_column).into());
            for (constant, advice) in constants_to_assign {
                self.cs.assign_fixed(
                    || format!("Constant({:?})", constant.evaluate()),
                    constants_column,
                    *next_constant_row,
                    || Value::known(constant),
                )?;
                self.cs.copy(
                    constants_column.into(),
                    *next_constant_row,
                    advice.column,
                    *self.regions[*advice.region_index] + advice.row_offset,
                )?;
                *next_constant_row += 1;
            }
        }
        Ok(())
    }
}

/// One thing that a region asked of its layouter.
#[derive(Clone, Copy, Debug)]
enum Asked {
    Selector(Selector, usize),
    Advice(Column<Advice>, usize),
    /// Several advice cells from an offset, and which way they were given.
    AdviceBatch(Batch, Column<Advice>, usize, usize),
    /// A fixed cell. Its value is the next of the values.
    Fixed(Column<Fixed>, usize),
    /// An advice cell that is a copy of an instance cell on a row.
    FromInstance(Column<Advice>, usize, Column<Instance>, usize),
    /// A copy. Its cells are the next of the copies.
    Equal,
}

/// Which method gave several advice cells.
#[derive(Clone, Copy, Debug)]
enum Batch {
    Plain,
    PreviousDenominator,
    PreviousDenominatorSquared,
}

/// Everything that a region asked of its layouter, in order.
#[derive(Debug)]
struct AskedOf<F: Field> {
    asked: Vec<Asked>,
    fixed: Vec<Value<Assigned<F>>>,
    equal: Vec<(Cell, Cell)>,
    constants: Vec<(Assigned<F>, Cell)>,
}

impl<F: Field> Default for AskedOf<F> {
    fn default() -> Self {
        Self {
            asked: vec![],
            fixed: vec![],
            equal: vec![],
            constants: vec![],
        }
    }
}

impl<F: Field> AskedOf<F> {
    fn clear(&mut self) {
        self.asked.clear();
        self.fixed.clear();
        self.equal.clear();
        self.constants.clear();
    }

    /// Ask `cs` for what the region asked for, in the same order, now that
    /// the region starts at `start`. This is what [`SingleChipLayouterRegion`]
    /// asks of `cs` as the region runs, but for the annotations, which are
    /// empty, and the advice values, which are unknown.
    fn pass_on<CS: Assignment<F>>(
        &self,
        cs: &mut CS,
        regions: &[RegionStart],
        start: usize,
    ) -> Result<(), Error> {
        let unknown = || Value::<Assigned<F>>::unknown();
        let mut fixed = self.fixed.iter();
        let mut equal = self.equal.iter();
        for asked in &self.asked {
            match *asked {
                Asked::Selector(selector, offset) => {
                    cs.enable_selector(|| "", &selector, start + offset)?;
                }
                Asked::Advice(column, offset) => {
                    cs.assign_advice(|| "", column, start + offset, unknown)?;
                }
                Asked::AdviceBatch(batch, column, offset, len) => {
                    let row = start.checked_add(offset).ok_or(Error::BoundsFailure)?;
                    let (name, to) = (|_| "", |_| unknown());
                    match batch {
                        Batch::Plain => cs.assign_advice_batch(name, column, row, len, to),
                        Batch::PreviousDenominator => cs
                            .assign_advice_batch_with_previous_denominator(
                                name, column, row, len, to,
                            ),
                        Batch::PreviousDenominatorSquared => cs
                            .assign_advice_batch_with_previous_denominator_squared(
                                name, column, row, len, to,
                            ),
                    }?;
                }
                Asked::Fixed(column, offset) => {
                    let value = *fixed.next().expect("a value for each fixed cell");
                    cs.assign_fixed(|| "", column, start + offset, || value)?;
                }
                Asked::FromInstance(advice, offset, instance, row) => {
                    cs.assign_advice(|| "", advice, start + offset, unknown)?;
                    cs.copy(advice.into(), start + offset, instance.into(), row)?;
                }
                Asked::Equal => {
                    let (left, right) = equal.next().expect("two cells for each copy");
                    cs.copy(
                        left.column,
                        *regions[*left.region_index] + left.row_offset,
                        right.column,
                        *regions[*right.region_index] + right.row_offset,
                    )?;
                }
            }
        }
        Ok(())
    }
}

/// A region that is run once. It finds the shape of the region as
/// [`RegionShape`] does, and writes down what the region asks for, to pass
/// on when the region has a place.
struct AskedRegion<'c, F: Field, CS: Assignment<F>> {
    shape: RegionShape,
    /// For the instance, which has a place already.
    cs: &'c CS,
    asked: AskedOf<F>,
    constants: Vec<(Assigned<F>, Cell)>,
}

impl<'c, F: Field, CS: Assignment<F>> fmt::Debug for AskedRegion<'c, F, CS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AskedRegion")
            .field("shape", &self.shape)
            .field("asked", &self.asked)
            .finish()
    }
}

impl<'c, F: Field, CS: Assignment<F>> RegionLayouter<F> for AskedRegion<'c, F, CS> {
    fn enable_selector<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        selector: &Selector,
        offset: usize,
    ) -> Result<(), Error> {
        RegionLayouter::<F>::enable_selector(&mut self.shape, annotation, selector, offset)?;
        self.asked.asked.push(Asked::Selector(*selector, offset));
        Ok(())
    }

    fn assign_advice<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        let cell = self.shape.assign_advice(annotation, column, offset, to)?;
        self.asked.asked.push(Asked::Advice(column, offset));
        Ok(cell)
    }

    fn assign_advice_batch<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        self.batch(Batch::Plain, annotation, column, offset, len, to)
    }

    fn assign_advice_batch_with_previous_denominator<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        let batch = Batch::PreviousDenominator;
        self.batch(batch, annotation, column, offset, len, to)
    }

    fn assign_advice_batch_with_previous_denominator_squared<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        let batch = Batch::PreviousDenominatorSquared;
        self.batch(batch, annotation, column, offset, len, to)
    }

    fn assign_advice_from_constant<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        constant: Assigned<F>,
    ) -> Result<Cell, Error> {
        let advice =
            self.assign_advice(annotation, column, offset, &mut || Value::known(constant))?;
        self.constrain_constant(advice, constant)?;

        Ok(advice)
    }

    fn assign_advice_from_instance<'v>(
        &mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        instance: Column<Instance>,
        row: usize,
        advice: Column<Advice>,
        offset: usize,
    ) -> Result<(Cell, Value<F>), Error> {
        let value = self.cs.query_instance(instance, row)?;
        let (cell, _): (Cell, Value<F>) =
            (self.shape).assign_advice_from_instance(annotation, instance, row, advice, offset)?;
        let asked = Asked::FromInstance(advice, offset, instance, row);
        self.asked.asked.push(asked);
        Ok((cell, value))
    }

    fn instance_value(
        &mut self,
        instance: Column<Instance>,
        row: usize,
    ) -> Result<Value<F>, Error> {
        self.cs.query_instance(instance, row)
    }

    fn assign_fixed<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Fixed>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        // The assignment asks for the value once, and so does this.
        let value = to();
        let cell = (self.shape).assign_fixed(annotation, column, offset, &mut || value)?;
        self.asked.asked.push(Asked::Fixed(column, offset));
        self.asked.fixed.push(value);
        Ok(cell)
    }

    fn constrain_constant(&mut self, cell: Cell, constant: Assigned<F>) -> Result<(), Error> {
        self.constants.push((constant, cell));
        Ok(())
    }

    fn constrain_equal(&mut self, left: Cell, right: Cell) -> Result<(), Error> {
        self.asked.asked.push(Asked::Equal);
        self.asked.equal.push((left, right));
        Ok(())
    }
}

impl<'c, F: Field, CS: Assignment<F>> AskedRegion<'c, F, CS> {
    fn batch<'v>(
        &'v mut self,
        batch: Batch,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        if len == 0 {
            return Ok(());
        }
        (self.shape).assign_advice_batch(annotation, column, offset, len, to)?;
        let asked = Asked::AdviceBatch(batch, column, offset, len);
        self.asked.asked.push(asked);
        Ok(())
    }
}

struct SingleChipLayouterRegion<'r, 'a, F: Field, CS: Assignment<F> + 'a> {
    layouter: &'r mut SingleChipLayouter<'a, F, CS>,
    region_index: RegionIndex,
    /// Stores the constants to be assigned, and the cells to which they are copied.
    constants: Vec<(Assigned<F>, Cell)>,
}

impl<'r, 'a, F: Field, CS: Assignment<F> + 'a> fmt::Debug
    for SingleChipLayouterRegion<'r, 'a, F, CS>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SingleChipLayouterRegion")
            .field("layouter", &self.layouter)
            .field("region_index", &self.region_index)
            .finish()
    }
}

impl<'r, 'a, F: Field, CS: Assignment<F> + 'a> SingleChipLayouterRegion<'r, 'a, F, CS> {
    fn new(layouter: &'r mut SingleChipLayouter<'a, F, CS>, region_index: RegionIndex) -> Self {
        SingleChipLayouterRegion {
            layouter,
            region_index,
            constants: vec![],
        }
    }
}

impl<'r, 'a, F: Field, CS: Assignment<F> + 'a> RegionLayouter<F>
    for SingleChipLayouterRegion<'r, 'a, F, CS>
{
    fn enable_selector<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        selector: &Selector,
        offset: usize,
    ) -> Result<(), Error> {
        self.layouter.cs.enable_selector(
            annotation,
            selector,
            *self.layouter.regions[*self.region_index] + offset,
        )
    }

    fn assign_advice<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        self.layouter.cs.assign_advice(
            annotation,
            column,
            *self.layouter.regions[*self.region_index] + offset,
            to,
        )?;

        Ok(Cell {
            region_index: self.region_index,
            row_offset: offset,
            column: column.into(),
        })
    }

    fn assign_advice_batch<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        if len == 0 {
            return Ok(());
        }

        let offset = self.layouter.regions[*self.region_index]
            .checked_add(offset)
            .ok_or(Error::BoundsFailure)?;
        self.layouter
            .cs
            .assign_advice_batch(annotation, column, offset, len, to)
    }

    fn assign_advice_bits<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        columns: &'v [Column<Advice>],
        offset: usize,
        bits: Value<u64>,
    ) -> Result<Cell, Error> {
        let first = *columns.first().ok_or(Error::BoundsFailure)?;
        let row = self.layouter.regions[*self.region_index]
            .checked_add(offset)
            .ok_or(Error::BoundsFailure)?;
        self.layouter
            .cs
            .assign_advice_bits(annotation, columns, row, bits)?;

        Ok(Cell {
            region_index: self.region_index,
            row_offset: offset,
            column: first.into(),
        })
    }

    fn assign_advice_batch_with_previous_denominator<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        if len == 0 {
            return Ok(());
        }

        let offset = self.layouter.regions[*self.region_index]
            .checked_add(offset)
            .ok_or(Error::BoundsFailure)?;
        self.layouter
            .cs
            .assign_advice_batch_with_previous_denominator(annotation, column, offset, len, to)
    }

    fn assign_advice_batch_with_previous_denominator_squared<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        if len == 0 {
            return Ok(());
        }

        let offset = self.layouter.regions[*self.region_index]
            .checked_add(offset)
            .ok_or(Error::BoundsFailure)?;
        self.layouter
            .cs
            .assign_advice_batch_with_previous_denominator_squared(
                annotation, column, offset, len, to,
            )
    }

    fn assign_advice_from_constant<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        constant: Assigned<F>,
    ) -> Result<Cell, Error> {
        let advice =
            self.assign_advice(annotation, column, offset, &mut || Value::known(constant))?;
        self.constrain_constant(advice, constant)?;

        Ok(advice)
    }

    fn assign_advice_from_instance<'v>(
        &mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        instance: Column<Instance>,
        row: usize,
        advice: Column<Advice>,
        offset: usize,
    ) -> Result<(Cell, Value<F>), Error> {
        let value = self.layouter.cs.query_instance(instance, row)?;

        let cell = self.assign_advice(annotation, advice, offset, &mut || value.to_field())?;

        self.layouter.cs.copy(
            cell.column,
            *self.layouter.regions[*cell.region_index] + cell.row_offset,
            instance.into(),
            row,
        )?;

        Ok((cell, value))
    }

    fn instance_value(
        &mut self,
        instance: Column<Instance>,
        row: usize,
    ) -> Result<Value<F>, Error> {
        self.layouter.cs.query_instance(instance, row)
    }

    fn assign_fixed<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Fixed>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        self.layouter.cs.assign_fixed(
            annotation,
            column,
            *self.layouter.regions[*self.region_index] + offset,
            to,
        )?;

        Ok(Cell {
            region_index: self.region_index,
            row_offset: offset,
            column: column.into(),
        })
    }

    fn constrain_constant(&mut self, cell: Cell, constant: Assigned<F>) -> Result<(), Error> {
        self.constants.push((constant, cell));
        Ok(())
    }

    fn constrain_equal(&mut self, left: Cell, right: Cell) -> Result<(), Error> {
        self.layouter.cs.copy(
            left.column,
            *self.layouter.regions[*left.region_index] + left.row_offset,
            right.column,
            *self.layouter.regions[*right.region_index] + right.row_offset,
        )?;

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use pasta_curves::vesta;

    use alloc::{format, string::String, vec, vec::Vec};

    use ff::Field;
    use pasta_curves::Fp;

    use super::SimpleFloorPlanner;
    use crate::{
        circuit::Value,
        dev::MockProver,
        plonk::{
            Advice, Any, Assigned, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed,
            FloorPlanner, Instance, PlacedRegion, Selector,
        },
    };

    #[test]
    fn not_enough_columns_for_constants() {
        struct MyCircuit {}

        impl Circuit<vesta::Scalar> for MyCircuit {
            type Config = Column<Advice>;
            type FloorPlanner = SimpleFloorPlanner;

            fn without_witnesses(&self) -> Self {
                MyCircuit {}
            }

            fn configure(meta: &mut crate::plonk::ConstraintSystem<vesta::Scalar>) -> Self::Config {
                meta.advice_column()
            }

            fn synthesize(
                &self,
                config: Self::Config,
                mut layouter: impl crate::circuit::Layouter<vesta::Scalar>,
            ) -> Result<(), crate::plonk::Error> {
                layouter.assign_region(
                    || "assign constant",
                    |mut region| {
                        region.assign_advice_from_constant(
                            || "one",
                            config,
                            0,
                            vesta::Scalar::one(),
                        )
                    },
                )?;

                Ok(())
            }
        }

        let circuit = MyCircuit {};
        assert!(matches!(
            MockProver::run(3, &circuit, vec![]).unwrap_err(),
            Error::NotEnoughColumnsForConstants,
        ));
    }

    /// What an assignment is asked, and on which rows. It reads no advice.
    struct Seen {
        once: bool,
        asked: Vec<String>,
        /// Where the planner put the regions, or where they went before.
        placed: Vec<PlacedRegion>,
        remembers: bool,
    }

    impl Assignment<Fp> for Seen {
        fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
            self.asked.push(format!("enter {}", name().into()));
        }

        fn exit_region(&mut self) {
            self.asked.push("exit".into());
        }

        fn skips_advice(&self) -> bool {
            self.once
        }

        fn placed_region(&self, index: usize) -> Option<PlacedRegion> {
            self.placed.get(index).copied().filter(|_| self.remembers)
        }

        fn region_placed(&mut self, index: usize, placed: PlacedRegion) {
            assert_eq!(index, self.placed.len());
            self.placed.push(placed);
        }

        fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
            &mut self,
            _: A,
            selector: &Selector,
            row: usize,
        ) -> Result<(), Error> {
            self.asked.push(format!("selector {} {row}", selector.0));
            Ok(())
        }

        fn query_instance(&self, _: Column<Instance>, _: usize) -> Result<Value<Fp>, Error> {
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
            VR: Into<Assigned<Fp>>,
            A: FnOnce() -> AR,
            AR: Into<String>,
        {
            self.asked.push(format!("advice {} {row}", column.index()));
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
            VR: Into<Assigned<Fp>>,
            A: FnOnce() -> AR,
            AR: Into<String>,
        {
            let value = to().into_field().evaluate().assign()?;
            self.asked
                .push(format!("fixed {} {row} {value:?}", column.index()));
            Ok(())
        }

        fn copy(
            &mut self,
            left: Column<Any>,
            left_row: usize,
            right: Column<Any>,
            right_row: usize,
        ) -> Result<(), Error> {
            self.asked
                .push(format!("copy {left:?} {left_row} {right:?} {right_row}"));
            Ok(())
        }

        fn fill_from_row(
            &mut self,
            _: Column<Fixed>,
            _: usize,
            _: Value<Assigned<Fp>>,
        ) -> Result<(), Error> {
            Ok(())
        }

        fn push_namespace<NR: Into<String>, N: FnOnce() -> NR>(&mut self, _: N) {}

        fn pop_namespace(&mut self, _: Option<String>) {}
    }

    #[derive(Clone)]
    struct Columns {
        a: Column<Advice>,
        b: Column<Advice>,
        fixed: Column<Fixed>,
        constants: Column<Fixed>,
        instance: Column<Instance>,
        selector: Selector,
    }

    /// Two regions that ask for everything a region can, the second of
    /// them for a cell of the first. `runs` counts the times a region ran.
    struct Everything {
        runs: core::cell::Cell<usize>,
    }

    impl Circuit<Fp> for Everything {
        type Config = Columns;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self {
                runs: Default::default(),
            }
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Columns {
            let columns = Columns {
                a: meta.advice_column(),
                b: meta.advice_column(),
                fixed: meta.fixed_column(),
                constants: meta.fixed_column(),
                instance: meta.instance_column(),
                selector: meta.selector(),
            };
            meta.enable_constant(columns.constants);
            meta.enable_equality(columns.a);
            meta.enable_equality(columns.b);
            meta.enable_equality(columns.instance);
            columns
        }

        fn synthesize(
            &self,
            columns: Columns,
            mut layouter: impl crate::circuit::Layouter<Fp>,
        ) -> Result<(), Error> {
            let one = || Value::known(Fp::ONE);
            let ran = || self.runs.set(self.runs.get() + 1);
            let first = layouter.assign_region(
                || "first",
                |mut region| {
                    ran();
                    columns.selector.enable(&mut region, 1)?;
                    let first = region.assign_advice(|| "", columns.a, 0, one)?;
                    region.assign_fixed(|| "", columns.fixed, 2, || Value::known(Fp::from(7)))?;
                    region.assign_advice_from_constant(|| "", columns.b, 1, Fp::from(3))?;
                    region.assign_advice_batch(|_| "", columns.a, 3, 2, |_| one())?;
                    let row = [columns.b, columns.a];
                    region.assign_advice_bits(|_| "", &row, 2, Value::known(0b10))?;
                    Ok(first)
                },
            )?;
            layouter.assign_region(
                || "second",
                |mut region| {
                    ran();
                    region.assign_advice_from_instance(|| "", columns.instance, 1, columns.b, 0)?;
                    region.instance_value(columns.instance, 0)?;
                    let cell = region.assign_advice(|| "", columns.a, 2, one)?;
                    region.constrain_equal(cell.cell(), first.cell())?;
                    region.constrain_constant(cell.cell(), Fp::from(5))?;
                    let rational = |_| Value::known(Assigned::Trivial(Fp::ONE));
                    region.assign_advice_batch_with_previous_denominator(
                        |_| "",
                        columns.b,
                        1,
                        2,
                        rational,
                    )?;
                    region.assign_advice_batch_with_previous_denominator_squared(
                        |_| "",
                        columns.b,
                        3,
                        0,
                        rational,
                    )?;
                    region.assign_advice_batch_with_previous_denominator_squared(
                        |_| "",
                        columns.a,
                        3,
                        1,
                        rational,
                    )
                },
            )
        }
    }

    /// An assignment that skips advice is asked for the same things, in the
    /// same order and on the same rows, as one whose regions run twice.
    #[test]
    fn a_region_run_once_asks_for_what_it_asks_for_run_twice() {
        let asked = |once: bool| {
            let circuit = Everything {
                runs: Default::default(),
            };
            let mut cs = ConstraintSystem::default();
            let columns = Everything::configure(&mut cs);
            let mut seen = Seen {
                once,
                asked: vec![],
                placed: vec![],
                remembers: false,
            };
            let constants = vec![columns.constants];
            SimpleFloorPlanner::synthesize(&mut seen, &circuit, columns, constants).unwrap();
            (seen.asked, circuit.runs.get())
        };
        let (twice, runs_twice) = asked(false);
        let (once, runs_once) = asked(true);
        assert_eq!((runs_twice, runs_once), (4, 2));
        assert_eq!(once, twice);
        // The second region is below the first in the columns they share,
        // and its copy names the cell of the first by the row it has there.
        assert!(twice.contains(&"advice 0 7".into()), "{twice:?}");
        assert!(
            twice
                .iter()
                .any(|asked| asked.starts_with("copy") && asked.ends_with(" 0"))
        );
        assert!(twice.len() > 20, "{twice:?}");
    }

    /// An assignment that remembers where the regions went is asked for the
    /// same things, in the same order and on the same rows, as one that has
    /// the planner place them, and release builds run each region once.
    #[test]
    fn a_region_put_where_it_went_before_asks_for_what_it_asked_for_there() {
        let asked = |once: bool, placed: Option<Vec<PlacedRegion>>| {
            let circuit = Everything {
                runs: Default::default(),
            };
            let mut cs = ConstraintSystem::default();
            let columns = Everything::configure(&mut cs);
            let mut seen = Seen {
                once,
                asked: vec![],
                remembers: placed.is_some(),
                placed: placed.unwrap_or_default(),
            };
            let constants = vec![columns.constants];
            SimpleFloorPlanner::synthesize(&mut seen, &circuit, columns, constants)
                .map(|()| (seen.asked, seen.placed, circuit.runs.get()))
        };
        let (found, placed, runs) = asked(false, None).unwrap();
        assert_eq!(runs, 4);
        assert_eq!(placed.len(), 2);
        // The second region is below the first, and so are its constants.
        assert!(placed[1].start > placed[0].start && placed[1].constants > placed[0].constants);
        let debug = cfg!(debug_assertions);
        for once in [false, true] {
            let (remembered, kept, runs) = asked(once, Some(placed.clone())).unwrap();
            assert_eq!(remembered, found);
            assert_eq!(kept, placed);
            assert_eq!(runs, if debug { 4 } else { 2 });
        }
        // One that remembers fewer regions than the circuit has is refused.
        assert!(matches!(
            asked(false, Some(placed[..1].to_vec())),
            Err(Error::Synthesis)
        ));
    }

    /// One row of bits, asked for whole or one cell after another.
    struct BitRow {
        whole: bool,
    }

    impl Circuit<Fp> for BitRow {
        type Config = Columns;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self { whole: self.whole }
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Columns {
            Everything::configure(meta)
        }

        fn synthesize(
            &self,
            columns: Columns,
            mut layouter: impl crate::circuit::Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(
                || "bits",
                |mut region| {
                    columns.selector.enable(&mut region, 0)?;
                    let row = [columns.b, columns.a];
                    let bits = [Fp::ONE, Fp::ZERO];
                    let cells = if self.whole {
                        region.assign_advice_bits(|_| "", &row, 1, Value::known(0b01))?
                    } else {
                        let bit = |index: usize| move || Value::known(bits[index]);
                        [
                            region.assign_advice(|| "", row[0], 1, bit(0))?,
                            region.assign_advice(|| "", row[1], 1, bit(1))?,
                        ]
                    };
                    // A cell is pinned to its bit where the region says it is.
                    for (cell, bit) in cells.iter().zip(bits) {
                        cell.value().assert_if_known(|value| **value == bit);
                        region.constrain_constant(cell.cell(), bit)?;
                    }
                    Ok(())
                },
            )
        }
    }

    /// A row of bits asks an assignment for its cells one after another, in
    /// the order of its columns, and returns those cells with their bits.
    #[test]
    fn a_row_of_bits_asks_for_its_cells_one_by_one() {
        let asked = |whole: bool, once: bool| {
            let mut cs = ConstraintSystem::default();
            let columns = BitRow::configure(&mut cs);
            let mut seen = Seen {
                once,
                asked: vec![],
                remembers: false,
                placed: vec![],
            };
            let constants = vec![columns.constants];
            SimpleFloorPlanner::synthesize(&mut seen, &BitRow { whole }, columns, constants)
                .unwrap();
            seen.asked
        };
        for once in [false, true] {
            let apart = asked(false, once);
            assert_eq!(asked(true, once), apart);
            let advice = apart.iter().filter(|asked| asked.starts_with("advice"));
            assert_eq!(advice.collect::<Vec<_>>(), ["advice 1 1", "advice 0 1"]);
        }
        MockProver::run(4, &BitRow { whole: true }, vec![vec![]])
            .unwrap()
            .assert_satisfied();
    }
}
