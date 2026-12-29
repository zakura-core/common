use crate::{CellAddress, advice_column_index};
use ff::Field;
use halo2_proofs::{
    circuit::Value,
    plonk::{
        Advice, Any, Assigned, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed,
        FloorPlanner, Instance, Selector, backend::constant_columns,
    },
};
use pasta_curves::pallas::Base as Fp;

/// The values that a circuit assigns to its advice cells, and the public inputs that they
/// expose. A test reads what a witness says from it.
#[derive(Debug)]
pub struct AdviceTrace {
    columns: Vec<Vec<Option<Fp>>>,
    instance: Vec<Vec<Fp>>,
}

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

struct TracedAssignment<'a> {
    instance: &'a [&'a [Fp]],
    instance_columns: Vec<Column<Any>>,
    rows: usize,
    advice: Vec<Vec<Option<Fp>>>,
    /// A public input, by column and row, and an advice cell that is copied to it.
    copies: Vec<(CellAddress, CellAddress)>,
}

impl TracedAssignment<'_> {
    fn instance_index(&self, column: Column<Any>) -> Option<usize> {
        self.instance_columns.iter().position(|&own| own == column)
    }
}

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
