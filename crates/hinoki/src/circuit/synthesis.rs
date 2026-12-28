//! Locate the circuit cells used by delegated hashes during key generation.

use std::fmt;

#[cfg(feature = "test-check")]
use ff::Field;
use pasta_curves::pallas::Base as Fp;

use super::layout::CellAddress;
use halo2_proofs::{
    circuit::Value,
    plonk::{
        Advice, Any, Assigned, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed,
        FloorPlanner, Instance, Selector,
        backend::{self, Assembled, Assembly, constant_columns},
    },
};

/// Return the column part of a [`CellAddress`] for a configured advice column.
pub fn advice_column_index(column: Column<Advice>) -> usize {
    backend::advice_column_index(column)
}

/// Static circuit data retained after visiting advice cell addresses.
pub struct CircuitLayout(Assembled<Fp>);

impl CircuitLayout {
    /// The binary binding context that the circuit configured for this column, if any.
    pub fn binary_binding_context(&self, column: Column<Advice>) -> Option<&[u8]> {
        self.0.binary_binding_context(advice_column_index(column))
    }

    /// The synthesized circuit, for a key.
    pub(crate) fn into_assembled(self) -> Assembled<Fp> {
        self.0
    }

    /// Run static synthesis, visiting advice assignments with their region index,
    /// region name, advice column, and absolute row. Advice values are not evaluated.
    /// Use this when the delegated hash boundaries depend on floor planning.
    pub fn from_circuit<C: Circuit<Fp>>(
        k: u32,
        circuit: &C,
        visit: impl FnMut(usize, &str, CellAddress),
    ) -> Result<Self, Error> {
        let mut cs = ConstraintSystem::default();
        let config = C::configure(&mut cs);
        let mut assignment = CircuitAssignment {
            assembly: Assembly::new(k, &cs)?,
            visit,
            next: 0,
            current: None,
        };
        C::FloorPlanner::synthesize(&mut assignment, circuit, config, constant_columns(&cs))?;
        Ok(Self(assignment.assembly.finish(cs)))
    }
}

impl fmt::Debug for CircuitLayout {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CircuitLayout")
            .field("rows", &self.0.rows)
            .finish_non_exhaustive()
    }
}

/// The values that a circuit assigns to its advice cells, and the public inputs that they
/// expose. A test reads what a witness says from it.
#[cfg(feature = "test-check")]
#[derive(Debug)]
pub struct AdviceTrace {
    columns: Vec<Vec<Option<Fp>>>,
    instance: Vec<Vec<Fp>>,
}

#[cfg(feature = "test-check")]
impl AdviceTrace {
    /// Run synthesis over `2^k` rows with the witness of `circuit`. Each public input that
    /// a cell is copied to takes the value of that cell if it differs from the one in
    /// `instance`, so that the public inputs follow the witness.
    pub fn from_circuit<C: Circuit<Fp>>(
        k: u32,
        circuit: &C,
        instance: &[&[Fp]],
    ) -> Result<Self, Error> {
        let mut cs = ConstraintSystem::default();
        let config = C::configure(&mut cs);
        // The index of a column is not public. Columns are equal if their indices are.
        let mut columns = ConstraintSystem::<Fp>::default();
        let mut trace = TracedAssignment {
            instance_columns: (instance.iter())
                .map(|_| columns.instance_column().into())
                .collect(),
            instance,
            rows: 1 << k,
            advice: Vec::new(),
            copies: Vec::new(),
        };
        C::FloorPlanner::synthesize(&mut trace, circuit, config, constant_columns(&cs))?;
        let mut exposed: Vec<Vec<Fp>> = instance.iter().map(|column| column.to_vec()).collect();
        for ((column, row), cell) in trace.copies {
            let value = trace.advice[cell.0][cell.1].unwrap_or(Fp::ZERO);
            if instance[column]
                .get(row)
                .is_some_and(|public| *public != value)
            {
                exposed[column][row] = value;
            }
        }
        Ok(Self {
            columns: trace.advice,
            instance: exposed,
        })
    }

    /// The value of an assigned cell.
    pub fn value(&self, (column, row): CellAddress) -> Option<Fp> {
        *self.columns.get(column)?.get(row)?
    }

    /// The public inputs, as the witness exposes them.
    pub fn instance(&self) -> &[Vec<Fp>] {
        &self.instance
    }
}

#[cfg(feature = "test-check")]
struct TracedAssignment<'a> {
    instance: &'a [&'a [Fp]],
    instance_columns: Vec<Column<Any>>,
    rows: usize,
    advice: Vec<Vec<Option<Fp>>>,
    /// A public input, by column and row, and an advice cell that is copied to it.
    copies: Vec<(CellAddress, CellAddress)>,
}

#[cfg(feature = "test-check")]
impl TracedAssignment<'_> {
    fn instance_index(&self, column: Column<Any>) -> Option<usize> {
        self.instance_columns.iter().position(|&own| own == column)
    }
}

#[cfg(feature = "test-check")]
impl Assignment<Fp> for TracedAssignment<'_> {
    fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, _: N) {}

    fn exit_region(&mut self) {}

    fn assign_advice<T, VR, A, AR>(
        &mut self,
        _: A,
        column: Column<Advice>,
        row: usize,
        to: T,
    ) -> Result<(), Error>
    where
        T: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        let column = advice_column_index(column);
        while self.advice.len() <= column {
            self.advice.push(vec![None; self.rows]);
        }
        let cell = &mut self.advice[column][row];
        to().map(|value| *cell = Some(value.into().evaluate()));
        Ok(())
    }

    fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
        &mut self,
        _: A,
        _: &Selector,
        _: usize,
    ) -> Result<(), Error> {
        Ok(())
    }

    fn query_instance(&self, column: Column<Instance>, row: usize) -> Result<Value<Fp>, Error> {
        let column = self.instance_index(column.into()).ok_or(Error::Synthesis)?;
        let value = self.instance[column].get(row).copied().unwrap_or(Fp::ZERO);
        Ok(Value::known(value))
    }

    fn assign_fixed<T, VR, A, AR>(
        &mut self,
        _: A,
        _: Column<Fixed>,
        _: usize,
        _: T,
    ) -> Result<(), Error>
    where
        T: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        Ok(())
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        for ((public, row), (cell, cell_row)) in [
            ((left_column, left_row), (right_column, right_row)),
            ((right_column, right_row), (left_column, left_row)),
        ] {
            if let (Some(public), Ok(cell)) = (
                self.instance_index(public),
                Column::<Advice>::try_from(cell),
            ) {
                let cell = (advice_column_index(cell), cell_row);
                self.copies.push(((public, row), cell));
            }
        }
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

struct CircuitAssignment<V> {
    assembly: Assembly<Fp>,
    visit: V,
    next: usize,
    current: Option<(usize, String)>,
}

impl<V: FnMut(usize, &str, CellAddress)> Assignment<Fp> for CircuitAssignment<V> {
    fn enter_region<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
        let name = name().into();
        self.assembly.enter_region(|| name.as_str());
        self.current = Some((self.next, name));
        self.next += 1;
    }

    fn exit_region(&mut self) {
        self.assembly.exit_region();
        self.current = None;
    }

    /// Neither this nor the assembly reads a value of advice or an
    /// annotation of a cell, so a region is run once.
    fn skips_advice(&self) -> bool {
        true
    }

    fn assign_advice<T, VR, A, AR>(
        &mut self,
        annotation: A,
        column: Column<Advice>,
        row: usize,
        to: T,
    ) -> Result<(), Error>
    where
        T: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.assembly.assign_advice(annotation, column, row, to)?;
        if let Some((index, name)) = &self.current {
            (self.visit)(*index, name, (advice_column_index(column), row));
        }
        Ok(())
    }

    fn enable_selector<A: FnOnce() -> AR, AR: Into<String>>(
        &mut self,
        annotation: A,
        selector: &Selector,
        row: usize,
    ) -> Result<(), Error> {
        self.assembly.enable_selector(annotation, selector, row)
    }

    fn query_instance(&self, column: Column<Instance>, row: usize) -> Result<Value<Fp>, Error> {
        self.assembly.query_instance(column, row)
    }

    fn assign_fixed<T, VR, A, AR>(
        &mut self,
        annotation: A,
        column: Column<Fixed>,
        row: usize,
        to: T,
    ) -> Result<(), Error>
    where
        T: FnOnce() -> Value<VR>,
        VR: Into<Assigned<Fp>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.assembly.assign_fixed(annotation, column, row, to)
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        left_row: usize,
        right_column: Column<Any>,
        right_row: usize,
    ) -> Result<(), Error> {
        self.assembly
            .copy(left_column, left_row, right_column, right_row)
    }

    fn fill_from_row(
        &mut self,
        column: Column<Fixed>,
        from_row: usize,
        to: Value<Assigned<Fp>>,
    ) -> Result<(), Error> {
        self.assembly.fill_from_row(column, from_row, to)
    }

    fn push_namespace<NR: Into<String>, N: FnOnce() -> NR>(&mut self, name: N) {
        self.assembly.push_namespace(name);
    }

    fn pop_namespace(&mut self, name: Option<String>) {
        self.assembly.pop_namespace(name);
    }
}
