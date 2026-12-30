//! Implementations of common circuit layouters.

use alloc::string::String;
use alloc::vec::Vec;
use core::cmp;
use core::fmt;

#[cfg(feature = "std")]
use std::collections::HashSet;

// Without `std` the planner keys its maps in order instead.
#[cfg(not(feature = "std"))]
use alloc::collections::BTreeSet as HashSet;

use ff::Field;

#[deprecated(note = "use halo2_proofs::circuit::TableLayouter instead")]
pub use super::table_layouter::TableLayouter;

use super::{Cell, RegionIndex, Value};
use crate::plonk::{Advice, Any, Assigned, Column, Error, Fixed, Instance, Selector, bit};

/// Helper trait for implementing a custom [`Layouter`].
///
/// This trait is used for implementing region assignments:
///
/// ```ignore
/// impl<'a, F: FieldExt, C: Chip<F>, CS: Assignment<F> + 'a> Layouter<C> for MyLayouter<'a, C, CS> {
///     fn assign_region(
///         &mut self,
///         assignment: impl FnOnce(Region<'_, F, C>) -> Result<(), Error>,
///     ) -> Result<(), Error> {
///         let region_index = self.regions.len();
///         self.regions.push(self.current_gate);
///
///         let mut region = MyRegion::new(self, region_index);
///         {
///             let region: &mut dyn RegionLayouter<F> = &mut region;
///             assignment(region.into())?;
///         }
///         self.current_gate += region.row_count;
///
///         Ok(())
///     }
/// }
/// ```
///
/// TODO: It would be great if we could constrain the columns in these types to be
/// "logical" columns that are guaranteed to correspond to the chip (and have come from
/// `Chip::Config`).
///
/// [`Layouter`]: super::Layouter
pub trait RegionLayouter<F: Field>: fmt::Debug {
    /// Enables a selector at the given offset.
    fn enable_selector<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        selector: &Selector,
        offset: usize,
    ) -> Result<(), Error>;

    /// Assign an advice column value (witness)
    fn assign_advice<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error>;

    /// Assigns a contiguous range of advice cells in one column.
    ///
    /// The annotation and value closures receive a zero-based index in
    /// `0..len`; index `i` assigns row `offset + i`. The default implementation
    /// delegates to [`Self::assign_advice`]. A zero-length batch is a no-op.
    fn assign_advice_batch<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        let end = offset.checked_add(len).ok_or(Error::BoundsFailure)?;
        for (index, offset) in (offset..end).enumerate() {
            self.assign_advice(&|| annotation(index), column, offset, &mut || to(index))?;
        }
        Ok(())
    }

    /// Assigns the low bits of `bits` across one row of advice: bit `i`, as
    /// zero or one, to `columns[i]` at `offset`. A column past the 64th gets
    /// zero.
    ///
    /// Returns the cell in the first column, and [`Error::BoundsFailure`] when
    /// there is no column. The annotation closure receives an index into
    /// `columns`. The default implementation delegates to
    /// [`Self::assign_advice`], one column after another in the order given.
    fn assign_advice_bits<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        columns: &'v [Column<Advice>],
        offset: usize,
        bits: Value<u64>,
    ) -> Result<Cell, Error> {
        let mut first = None;
        for (index, column) in columns.iter().enumerate() {
            let cell = self.assign_advice(&|| annotation(index), *column, offset, &mut || {
                bits.map(|bits| Assigned::from(bit::<F>(bits, index)))
            })?;
            first.get_or_insert(cell);
        }
        first.ok_or(Error::BoundsFailure)
    }

    /// Assigns rational advice with an untrusted previous-batch equality hint.
    fn assign_advice_batch_with_previous_denominator<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        self.assign_advice_batch(annotation, column, offset, len, to)
    }

    /// Assigns rational advice with an untrusted previous-batch square hint.
    fn assign_advice_batch_with_previous_denominator_squared<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        self.assign_advice_batch(annotation, column, offset, len, to)
    }

    /// Assigns a constant value to the column `advice` at `offset` within this region.
    ///
    /// The constant value will be assigned to a cell within one of the fixed columns
    /// configured via `ConstraintSystem::enable_constant`.
    ///
    /// Returns the advice cell that has been equality-constrained to the constant.
    fn assign_advice_from_constant<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        constant: Assigned<F>,
    ) -> Result<Cell, Error>;

    /// Assign the value of the instance column's cell at absolute location
    /// `row` to the column `advice` at `offset` within this region.
    ///
    /// Returns the advice cell that has been equality-constrained to the
    /// instance cell, and its value if known.
    fn assign_advice_from_instance<'v>(
        &mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        instance: Column<Instance>,
        row: usize,
        advice: Column<Advice>,
        offset: usize,
    ) -> Result<(Cell, Value<F>), Error>;

    /// Returns the value of the instance column's cell at absolute location `row`.
    fn instance_value(&mut self, instance: Column<Instance>, row: usize)
    -> Result<Value<F>, Error>;

    /// Assigns a fixed value
    fn assign_fixed<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Fixed>,
        offset: usize,
        to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error>;

    /// Constrains a cell to have a constant value.
    ///
    /// Returns an error if the cell is in a column where equality has not been enabled.
    fn constrain_constant(&mut self, cell: Cell, constant: Assigned<F>) -> Result<(), Error>;

    /// Constraint two cells to have the same value.
    ///
    /// Returns an error if either of the cells is not within the given permutation.
    fn constrain_equal(&mut self, left: Cell, right: Cell) -> Result<(), Error>;
}

/// The shape of a region. For a region at a certain index, we track
/// the set of columns it uses as well as the number of rows it uses.
#[derive(Clone, Debug)]
pub struct RegionShape {
    pub(super) region_index: RegionIndex,
    // The columns of the region, each once, in the order of their first
    // use. A planner that only goes through them reads this.
    pub(super) distinct: Vec<RegionColumn>,
    // The same columns as the set that `columns` returns. With `std` it is
    // made when first asked for: a circuit of many small regions would
    // otherwise hash every column of every region.
    #[cfg(feature = "std")]
    columns: std::sync::OnceLock<HashSet<RegionColumn>>,
    #[cfg(not(feature = "std"))]
    columns: HashSet<RegionColumn>,
    pub(super) last_column: Option<RegionColumn>,
    // A bit for each column in `distinct`. A region assigns the same few
    // columns on every row, and a bit answers for them without a search.
    seen: SeenColumns,
    pub(super) row_count: usize,
}

/// The kind of a column as an index, and its index within the kind.
fn column_slot(column: RegionColumn) -> (usize, usize) {
    match column {
        RegionColumn::Column(column) => match column.column_type() {
            Any::Advice => (0, column.index()),
            Any::Fixed => (1, column.index()),
            Any::Instance => (2, column.index()),
        },
        RegionColumn::Selector(selector) => (3, selector.0),
    }
}

/// A row for each column, zero for a column that was never given one. This
/// is a map from columns to rows without a hash of the column.
#[derive(Clone, Debug, Default)]
pub(super) struct ColumnRows([Vec<usize>; 4]);

impl ColumnRows {
    /// The row of `column`.
    pub(super) fn get(&self, column: RegionColumn) -> usize {
        let (kind, index) = column_slot(column);
        self.0[kind].get(index).copied().unwrap_or(0)
    }

    /// The row of `column`, to change.
    pub(super) fn row_mut(&mut self, column: RegionColumn) -> &mut usize {
        let (kind, index) = column_slot(column);
        let rows = &mut self.0[kind];
        if rows.len() <= index {
            rows.resize(index + 1, 0);
        }
        &mut rows[index]
    }
}

/// A set of columns as a bit for each index, for each kind of column.
#[derive(Clone, Debug, Default)]
struct SeenColumns([Vec<u64>; 4]);

impl SeenColumns {
    /// Add `column`. Returns whether it was not in the set.
    fn insert(&mut self, column: RegionColumn) -> bool {
        let (kind, index) = column_slot(column);
        let words = &mut self.0[kind];
        let (word, bit) = (index / 64, 1u64 << (index % 64));
        if words.len() <= word {
            words.resize(word + 1, 0);
        }
        let new = words[word] & bit == 0;
        words[word] |= bit;
        new
    }
}

/// The virtual column involved in a region. This includes concrete columns,
/// as well as selectors that are not concrete columns at this stage.
#[derive(Eq, PartialEq, Copy, Clone, Debug, Hash)]
pub enum RegionColumn {
    /// Concrete column
    Column(Column<Any>),
    /// Virtual column representing a (boolean) selector
    Selector(Selector),
}

impl From<Column<Any>> for RegionColumn {
    fn from(column: Column<Any>) -> RegionColumn {
        RegionColumn::Column(column)
    }
}

impl From<Selector> for RegionColumn {
    fn from(selector: Selector) -> RegionColumn {
        RegionColumn::Selector(selector)
    }
}

impl Ord for RegionColumn {
    fn cmp(&self, other: &Self) -> cmp::Ordering {
        match (self, other) {
            (Self::Column(a), Self::Column(b)) => a.cmp(b),
            (Self::Selector(a), Self::Selector(b)) => a.0.cmp(&b.0),
            (Self::Column(_), Self::Selector(_)) => cmp::Ordering::Less,
            (Self::Selector(_), Self::Column(_)) => cmp::Ordering::Greater,
        }
    }
}

impl PartialOrd for RegionColumn {
    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl RegionShape {
    /// Create a new `RegionShape` for a region at `region_index`.
    pub fn new(region_index: RegionIndex) -> Self {
        RegionShape {
            region_index,
            distinct: Vec::new(),
            columns: Default::default(),
            last_column: None,
            seen: SeenColumns::default(),
            row_count: 0,
        }
    }

    /// A shape with the given columns and rows.
    #[cfg(test)]
    pub(super) fn with_columns(
        region_index: RegionIndex,
        columns: impl IntoIterator<Item = RegionColumn>,
        row_count: usize,
    ) -> Self {
        let mut shape = Self::new(region_index);
        for column in columns {
            shape.use_column(column);
        }
        shape.last_column = None;
        shape.row_count = row_count;
        shape
    }

    fn use_column(&mut self, column: RegionColumn) {
        if self.last_column != Some(column) {
            if self.seen.insert(column) {
                self.distinct.push(column);
                #[cfg(not(feature = "std"))]
                self.columns.insert(column);
            }
            self.last_column = Some(column);
        }
    }

    /// Get the `region_index` of a `RegionShape`.
    pub fn region_index(&self) -> RegionIndex {
        self.region_index
    }

    /// Get a reference to the set of `columns` used in a `RegionShape`.
    ///
    /// The set is a `HashSet` with the `std` feature and a `BTreeSet` without
    /// it. A dependent that builds both ways should use only what the two
    /// share, such as `iter`, `contains` and `len`, and not rely on the
    /// columns' order.
    pub fn columns(&self) -> &HashSet<RegionColumn> {
        #[cfg(feature = "std")]
        return self
            .columns
            .get_or_init(|| self.distinct.iter().copied().collect());
        #[cfg(not(feature = "std"))]
        &self.columns
    }

    /// Get the `row_count` of a `RegionShape`.
    pub fn row_count(&self) -> usize {
        self.row_count
    }
}

impl<F: Field> RegionLayouter<F> for RegionShape {
    fn enable_selector<'v>(
        &'v mut self,
        _: &'v (dyn Fn() -> String + 'v),
        selector: &Selector,
        offset: usize,
    ) -> Result<(), Error> {
        // Track the selector's fixed column as part of the region's shape.
        self.use_column((*selector).into());
        self.row_count = cmp::max(self.row_count, offset + 1);
        Ok(())
    }

    fn assign_advice<'v>(
        &'v mut self,
        _: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        _to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        self.use_column(Column::<Any>::from(column).into());
        self.row_count = cmp::max(self.row_count, offset + 1);

        Ok(Cell {
            region_index: self.region_index,
            row_offset: offset,
            column: column.into(),
        })
    }

    fn assign_advice_batch<'v>(
        &'v mut self,
        _: &'v (dyn Fn(usize) -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        len: usize,
        _to: &'v mut (dyn FnMut(usize) -> Value<Assigned<F>> + 'v),
    ) -> Result<(), Error> {
        if len != 0 {
            self.use_column(Column::<Any>::from(column).into());
            let end = offset.checked_add(len).ok_or(Error::BoundsFailure)?;
            self.row_count = cmp::max(self.row_count, end);
        }
        Ok(())
    }

    fn assign_advice_from_constant<'v>(
        &'v mut self,
        annotation: &'v (dyn Fn() -> String + 'v),
        column: Column<Advice>,
        offset: usize,
        constant: Assigned<F>,
    ) -> Result<Cell, Error> {
        // The rest is identical to witnessing an advice cell.
        self.assign_advice(annotation, column, offset, &mut || Value::known(constant))
    }

    fn assign_advice_from_instance<'v>(
        &mut self,
        _: &'v (dyn Fn() -> String + 'v),
        _: Column<Instance>,
        _: usize,
        advice: Column<Advice>,
        offset: usize,
    ) -> Result<(Cell, Value<F>), Error> {
        self.use_column(Column::<Any>::from(advice).into());
        self.row_count = cmp::max(self.row_count, offset + 1);

        Ok((
            Cell {
                region_index: self.region_index,
                row_offset: offset,
                column: advice.into(),
            },
            Value::unknown(),
        ))
    }

    fn instance_value(
        &mut self,
        _instance: Column<Instance>,
        _row: usize,
    ) -> Result<Value<F>, Error> {
        Ok(Value::unknown())
    }

    fn assign_fixed<'v>(
        &'v mut self,
        _: &'v (dyn Fn() -> String + 'v),
        column: Column<Fixed>,
        offset: usize,
        _to: &'v mut (dyn FnMut() -> Value<Assigned<F>> + 'v),
    ) -> Result<Cell, Error> {
        self.use_column(Column::<Any>::from(column).into());
        self.row_count = cmp::max(self.row_count, offset + 1);

        Ok(Cell {
            region_index: self.region_index,
            row_offset: offset,
            column: column.into(),
        })
    }

    fn constrain_constant(&mut self, _cell: Cell, _constant: Assigned<F>) -> Result<(), Error> {
        // Global constants don't affect the region shape.
        Ok(())
    }

    fn constrain_equal(&mut self, _left: Cell, _right: Cell) -> Result<(), Error> {
        // Equality constraints don't affect the region shape.
        Ok(())
    }
}
