//! Advice collection for Hinoki, which retains only the cells that a compiled
//! relation reads.

use alloc::{string::String, vec, vec::Vec};
use core::ops::RangeTo;
use ff::Field;

use super::{
    Error,
    assigned::evaluate_columns,
    circuit::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Fixed, FloorPlanner, Instance,
        PlacedRegion, Selector,
    },
};
use crate::{circuit::Value, plonk::Assigned};

struct WitnessCollection<'a, F: Field, Storage> {
    k: u32,
    advice: Storage,
    instances: &'a [&'a [F]],
    usable_rows: RangeTo<usize>,
    placement: Placement<'a>,
    _marker: core::marker::PhantomData<F>,
}

/// What a collection knows of where the circuit's regions go. Only a build
/// with `std` remembers them, so each build makes some of these and not others.
#[allow(dead_code)]
enum Placement<'a> {
    /// Nothing, and it does not listen.
    Unknown,
    /// What the planner has said so far in this run.
    Learning(Vec<PlacedRegion>),
    /// Every region, from an earlier run, and how many the planner asked for.
    Known(&'a [PlacedRegion], core::cell::Cell<usize>),
}

trait AdviceStorage<F> {
    fn slot(&mut self, column: usize, row: usize) -> Result<Option<&mut Assigned<F>>, Error>;
}

/// Maps the cells read by a compiled relation into a compact advice vector.
#[derive(Debug, Default)]
pub struct AdviceSelection {
    rows: usize,
    columns: usize,
    masks: Vec<u64>,
    ranks: Vec<u32>,
    len: usize,
    /// Where the planner put each region of the circuit, once a first
    /// synthesis has found out. A circuit's layout does not depend on its
    /// witness, so later ones run each region once.
    #[cfg(feature = "std")]
    placed: std::sync::OnceLock<Vec<PlacedRegion>>,
}

impl AdviceSelection {
    const WORD_BITS: usize = u64::BITS as usize;

    /// Selects the advice cells `reads`, given as `column * rows + row`, out of
    /// `cells` in total.
    pub fn new(rows: usize, cells: usize, reads: impl Iterator<Item = usize>) -> Self {
        assert!(cells <= u32::MAX as usize);
        let mut masks = vec![0u64; cells.div_ceil(Self::WORD_BITS)];
        for cell in reads {
            assert!(cell < cells);
            masks[cell / Self::WORD_BITS] |= 1 << (cell % Self::WORD_BITS);
        }
        let mut rank = 0u32;
        // Each rank counts the selected cells in all preceding words.
        let ranks = masks
            .iter()
            .map(|mask| {
                let before = rank;
                rank += mask.count_ones();
                before
            })
            .collect();
        Self {
            rows,
            columns: cells / rows,
            masks,
            ranks,
            len: rank as usize,
            #[cfg(feature = "std")]
            placed: std::sync::OnceLock::new(),
        }
    }

    /// Returns the position of a cell among the selected ones.
    pub fn rank(&self, cell: usize) -> Option<usize> {
        let word = cell / Self::WORD_BITS;
        let mask = *self.masks.get(word)?;
        let bit = 1u64 << (cell % Self::WORD_BITS);
        (mask & bit != 0).then(|| (self.ranks[word] + (mask & (bit - 1)).count_ones()) as usize)
    }

    fn len(&self) -> usize {
        self.len
    }
}

struct SelectedAdvice<'a, F> {
    selection: &'a AdviceSelection,
    values: Vec<Assigned<F>>,
}

impl<F> AdviceStorage<F> for SelectedAdvice<'_, F> {
    fn slot(&mut self, column: usize, row: usize) -> Result<Option<&mut Assigned<F>>, Error> {
        if column >= self.selection.columns || row >= self.selection.rows {
            return Err(Error::BoundsFailure);
        }
        let cell = column * self.selection.rows + row;
        Ok(self
            .selection
            .rank(cell)
            .map(|index| &mut self.values[index]))
    }
}

/// Synthesizes a circuit with its witness and returns the selected advice values.
/// Instance reads past the supplied values of a column return zero up to the
/// end of the usable rows, matching the padding in the compiled relation.
/// The circuit cannot use the rows from `unusable_rows_start` on.
pub fn synthesize_selected_advice<'a, F, C>(
    circuit: &C,
    instances: &'a [&'a [F]],
    unusable_rows_start: usize,
    selection: &AdviceSelection,
) -> Result<Vec<F>, Error>
where
    F: Field,
    C: Circuit<F>,
{
    let mut cs = ConstraintSystem::default();
    let config = C::configure(&mut cs);
    if !selection.rows.is_power_of_two() || cs.num_advice_columns != selection.columns {
        return Err(Error::BoundsFailure);
    }
    #[cfg(feature = "std")]
    let placement = match selection.placed.get() {
        Some(placed) => Placement::Known(placed, core::cell::Cell::new(0)),
        None => Placement::Learning(Vec::new()),
    };
    #[cfg(not(feature = "std"))]
    let placement = Placement::Unknown;
    let mut witness = WitnessCollection {
        k: selection.rows.trailing_zeros(),
        advice: SelectedAdvice {
            selection,
            values: vec![Assigned::Zero; selection.len()],
        },
        instances,
        usable_rows: ..unusable_rows_start,
        placement,
        _marker: core::marker::PhantomData,
    };
    C::FloorPlanner::synthesize(&mut witness, circuit, config, cs.constants)?;
    match witness.placement {
        // A circuit that stops short of its regions is not the one remembered.
        Placement::Known(placed, asked) if asked.get() != placed.len() => {
            return Err(Error::Synthesis);
        }
        #[cfg(feature = "std")]
        Placement::Learning(placed) => {
            // Another thread may have got there first, with the same answer.
            let _ = selection.placed.set(placed);
        }
        _ => {}
    }
    let [values] = evaluate_columns(vec![witness.advice.values])
        .try_into()
        .expect("one column of selected advice");
    Ok(values)
}

impl<'a, F: Field, Storage: AdviceStorage<F>> Assignment<F> for WitnessCollection<'a, F, Storage> {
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

    fn placed_region(&self, index: usize) -> Option<PlacedRegion> {
        let Placement::Known(placed, asked) = &self.placement else {
            return None;
        };
        asked.set(asked.get().max(index + 1));
        placed.get(index).copied()
    }

    fn region_placed(&mut self, index: usize, placed: PlacedRegion) {
        if let Placement::Learning(so_far) = &mut self.placement {
            debug_assert_eq!(index, so_far.len());
            so_far.push(placed);
        }
    }

    fn enable_selector<A, AR>(&mut self, _: A, _: &Selector, _: usize) -> Result<(), Error>
    where
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        // We only care about advice columns here

        Ok(())
    }

    fn query_instance(&self, column: Column<Instance>, row: usize) -> Result<Value<F>, Error> {
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        let column = self
            .instances
            .get(column.index())
            .ok_or(Error::BoundsFailure)?;
        Ok(Value::known(column.get(row).copied().unwrap_or(F::ZERO)))
    }

    fn assign_advice<V, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Advice>,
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

        // Evaluate every callback, including unretained cells, in the original
        // order. Assignment can have side effects and can fail.
        let value = to().into_field().assign()?;
        if let Some(slot) = self.advice.slot(column.index(), row)? {
            *slot = value;
        }

        Ok(())
    }

    fn assign_advice_bits<A, AR>(
        &mut self,
        _: A,
        columns: &[Column<Advice>],
        row: usize,
        bits: Value<u64>,
    ) -> Result<(), Error>
    where
        A: Fn(usize) -> AR,
        AR: Into<String>,
    {
        if columns.is_empty() {
            return Ok(());
        }
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        let bits = bits.assign()?;
        for (index, column) in columns.iter().enumerate() {
            if let Some(slot) = self.advice.slot(column.index(), row)? {
                *slot = Assigned::from(super::assigned::bit::<F>(bits, index));
            }
        }

        Ok(())
    }

    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        _: A,
        _: Column<Fixed>,
        _: usize,
        _: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<Assigned<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        // We only care about advice columns here

        Ok(())
    }

    fn copy(&mut self, _: Column<Any>, _: usize, _: Column<Any>, _: usize) -> Result<(), Error> {
        // We only care about advice columns here

        Ok(())
    }

    fn fill_from_row(
        &mut self,
        _: Column<Fixed>,
        _: usize,
        _: Value<Assigned<F>>,
    ) -> Result<(), Error> {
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
    use pasta_curves::pallas::Base as Fp;

    use super::*;

    #[test]
    fn instance_reads_pad_only_usable_rows_of_supplied_columns() {
        let selection = AdviceSelection::new(16, 0, std::iter::empty());
        let witness = WitnessCollection {
            k: 4,
            advice: SelectedAdvice {
                selection: &selection,
                values: vec![],
            },
            instances: &[&[Fp::from(9)], &[]],
            usable_rows: ..10,
            placement: Placement::Unknown,
            _marker: std::marker::PhantomData,
        };
        let read = |column, row| {
            witness
                .query_instance(Column::new(column, Instance), row)?
                .assign()
        };
        assert_eq!(read(0, 0).unwrap(), Fp::from(9));
        assert_eq!(read(0, 1).unwrap(), Fp::ZERO);
        assert_eq!(read(1, 9).unwrap(), Fp::ZERO);
        assert!(matches!(read(2, 0), Err(Error::BoundsFailure)));
        assert!(matches!(
            read(0, 10),
            Err(Error::NotEnoughRowsAvailable { .. })
        ));
    }

    #[test]
    fn selected_advice_keeps_the_last_assignment_and_checks_unretained_cells() {
        let selection = AdviceSelection::new(128, 256, [129, 0, 65, 65].into_iter());
        assert_eq!(
            [0, 65, 129].map(|cell| selection.rank(cell)),
            [Some(0), Some(1), Some(2)]
        );
        assert_eq!(selection.rank(64), None);
        let mut witness = WitnessCollection {
            k: 7,
            advice: SelectedAdvice {
                selection: &selection,
                values: vec![Assigned::Zero; selection.len()],
            },
            instances: &[] as &[&[Fp]],
            usable_rows: ..127,
            placement: Placement::Unknown,
            _marker: core::marker::PhantomData,
        };
        let column = Column::<Advice>::new(1, Advice);
        for value in [1, 2] {
            witness
                .assign_advice(|| "", column, 1, || Value::known(Fp::from(value)))
                .unwrap();
        }
        assert!(matches!(
            witness.assign_advice(|| "", column, 0, Value::<Fp>::unknown),
            Err(Error::Synthesis)
        ));
        assert_eq!(
            witness
                .advice
                .values
                .into_iter()
                .map(Assigned::evaluate)
                .collect::<Vec<_>>(),
            [Fp::ZERO, Fp::ZERO, Fp::from(2)]
        );
    }

    /// `regions` regions of three rows, each with a cell from a constant.
    /// `runs` counts the times a region ran.
    struct Stack<'a> {
        regions: u64,
        runs: &'a core::cell::Cell<usize>,
    }

    impl Circuit<Fp> for Stack<'_> {
        type Config = [Column<Advice>; 2];
        type FloorPlanner = crate::circuit::SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self { ..*self }
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
            let columns = [meta.advice_column(), meta.advice_column()];
            let constants = meta.fixed_column();
            meta.enable_constant(constants);
            meta.enable_equality(columns[0]);
            columns
        }

        fn synthesize(
            &self,
            [a, b]: Self::Config,
            mut layouter: impl crate::circuit::Layouter<Fp>,
        ) -> Result<(), Error> {
            for region in 0..self.regions {
                layouter.assign_region(
                    || "three rows",
                    |mut cells| {
                        self.runs.set(self.runs.get() + 1);
                        cells.assign_advice_from_constant(|| "", a, 0, Fp::from(7))?;
                        cells.assign_advice(|| "", a, 2, || Value::known(Fp::from(10 + region)))?;
                        cells.assign_advice(|| "", b, 0, || Value::known(Fp::from(20 + region)))?;
                        Ok(())
                    },
                )?;
            }
            Ok(())
        }
    }

    /// The first synthesis finds where the regions go. Later ones return the
    /// same advice, in release builds from one run of each region, and
    /// refuse a circuit with another number of regions.
    #[test]
    fn a_later_synthesis_puts_the_regions_where_the_first_did() {
        let selection = AdviceSelection::new(16, 32, 0..32);
        let runs = core::cell::Cell::new(0);
        let advice = |regions| {
            let circuit = Stack {
                regions,
                runs: &runs,
            };
            synthesize_selected_advice(&circuit, &[], 12, &selection)
        };
        let first = advice(3).unwrap();
        assert_eq!(runs.take(), 6);
        for region in 0..3 {
            let row = 3 * region as usize;
            assert_eq!(first[row], Fp::from(7));
            assert_eq!(first[row + 2], Fp::from(10 + region));
            assert_eq!(first[16 + row], Fp::from(20 + region));
        }
        assert_eq!(advice(3).unwrap(), first);
        assert_eq!(runs.take(), if cfg!(debug_assertions) { 6 } else { 3 });
        for regions in [2, 4] {
            assert!(matches!(advice(regions), Err(Error::Synthesis)));
        }
    }

    /// One row of bits in three columns, asked for whole or cell by cell.
    struct BitRow {
        whole: bool,
        bits: Value<u64>,
        offset: usize,
    }

    impl Circuit<Fp> for BitRow {
        type Config = [Column<Advice>; 3];
        type FloorPlanner = crate::circuit::SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self {
                bits: Value::unknown(),
                ..*self
            }
        }

        fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
            core::array::from_fn(|_| meta.advice_column())
        }

        fn synthesize(
            &self,
            columns: Self::Config,
            mut layouter: impl crate::circuit::Layouter<Fp>,
        ) -> Result<(), Error> {
            layouter.assign_region(
                || "bits",
                |mut region| {
                    if self.whole {
                        region.assign_advice_bits(|_| "", &columns, self.offset, self.bits)?;
                        return Ok(());
                    }
                    for (index, column) in columns.into_iter().enumerate() {
                        let bit = self.bits.map(|bits| Fp::from((bits >> index) & 1));
                        region.assign_advice(|| "", column, self.offset, || bit)?;
                    }
                    Ok(())
                },
            )
        }
    }

    #[test]
    fn a_row_of_bits_is_collected_as_its_cells_are_one_by_one() {
        // Row 1 of the first and the last column is read, and of the middle
        // one is not.
        let selection = AdviceSelection::new(8, 24, [1, 17].into_iter());
        let collect = |whole, bits, offset| {
            let circuit = BitRow {
                whole,
                bits,
                offset,
            };
            synthesize_selected_advice(&circuit, &[], 6, &selection)
        };
        for bits in [0b000, 0b001, 0b010, 0b100, 0b101, u64::MAX] {
            let whole = collect(true, Value::known(bits), 1).unwrap();
            assert_eq!(whole, collect(false, Value::known(bits), 1).unwrap());
            assert_eq!(whole, [bits & 1, (bits >> 2) & 1].map(Fp::from));
        }
        for whole in [true, false] {
            assert!(matches!(
                collect(whole, Value::unknown(), 1),
                Err(Error::Synthesis)
            ));
            assert!(matches!(
                collect(whole, Value::known(1), 6),
                Err(Error::NotEnoughRowsAvailable { .. })
            ));
        }
    }

    #[test]
    fn a_bit_past_the_sixty_fourth_is_zero() {
        use super::super::assigned::bit;

        assert_eq!(bit::<Fp>(1 << 63, 63), Fp::ONE);
        assert_eq!(bit::<Fp>(!(1 << 63), 63), Fp::ZERO);
        assert_eq!(bit::<Fp>(u64::MAX, 64), Fp::ZERO);
    }
}
