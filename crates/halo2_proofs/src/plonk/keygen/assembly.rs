//! Static circuit assembly for Hinoki: fixed columns, selectors and copy cycles.
//!
//! Native key generation keeps its own assembly. This one also rejects a second
//! assignment to a fixed cell, and records the cells that need binary bindings.

use std::ops::Range;

use ff::Field;

use super::super::{
    Assigned, Error,
    assigned::evaluate_columns,
    circuit::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Fixed, FloorPlanner, Instance,
        Selector,
    },
    permutation,
};
use crate::circuit::Value;

/// Assembly to be used in circuit synthesis.
#[derive(Debug)]
pub(in crate::plonk) struct Assembly<F: Field> {
    pub(super) k: u32,
    pub(super) fixed: Vec<Vec<Assigned<F>>>,
    // An explicitly assigned zero occupies its cell just like any other value.
    fixed_assigned: Vec<Vec<bool>>,
    num_advice_columns: usize,
    pub(super) permutation: permutation::keygen::Assembly,
    pub(super) selectors: Vec<Vec<bool>>,
    // A range of available rows for assignment and copies.
    pub(super) usable_rows: Range<usize>,
    // The advice columns that require binary bindings, and their assigned cells.
    binary_bound: Vec<usize>,
    binary_bound_cells: Vec<(usize, usize)>,
}

pub(in crate::plonk) struct Assembled<F: Field> {
    pub(in crate::plonk) cs: ConstraintSystem<F>,
    pub(in crate::plonk) fixed: Vec<Vec<F>>,
    pub(in crate::plonk) permutation: permutation::keygen::Mapping,
    pub(in crate::plonk) usable_rows: Range<usize>,
    pub(in crate::plonk) rows: usize,
    // The assigned cells, as distinct (column index, row) pairs in order, of the
    // advice columns that require binary bindings.
    pub(in crate::plonk) binary_bound_cells: Vec<(usize, usize)>,
}

pub(in crate::plonk) fn assemble<F, ConcreteCircuit>(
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
    pub(in crate::plonk) fn new(k: u32, cs: &ConstraintSystem<F>) -> Result<Self, Error> {
        cs.validate_queries(cs.num_selectors)?;
        let rows = 1usize.checked_shl(k).ok_or(Error::BoundsFailure)?;
        if rows < cs.minimum_rows() {
            return Err(Error::not_enough_rows_available(k));
        }

        Ok(Self {
            k,
            fixed: vec![vec![Assigned::Zero; rows]; cs.num_fixed_columns],
            fixed_assigned: vec![vec![false; rows]; cs.num_fixed_columns],
            num_advice_columns: cs.num_advice_columns,
            permutation: permutation::keygen::Assembly::new(rows, &cs.permutation),
            selectors: vec![vec![false; rows]; cs.num_selectors],
            usable_rows: 0..rows - (cs.blinding_factors() + 1),
            binary_bound: cs.binary_bound_advice.keys().copied().collect(),
            binary_bound_cells: Vec::new(),
        })
    }

    fn write_fixed(
        &mut self,
        column: Column<Fixed>,
        row: usize,
        to: impl FnOnce() -> Value<Assigned<F>>,
    ) -> Result<(), Error> {
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }
        let column = column.index();
        let assigned = self
            .fixed_assigned
            .get_mut(column)
            .ok_or(Error::BoundsFailure)?;
        if assigned[row] {
            return Err(Error::FixedCellAlreadyAssigned { column, row });
        }
        self.fixed[column][row] = to().assign()?;
        assigned[row] = true;
        Ok(())
    }

    fn fill_fixed(
        &mut self,
        column: Column<Fixed>,
        from_row: usize,
        to: Value<Assigned<F>>,
    ) -> Result<(), Error> {
        if !self.usable_rows.contains(&from_row) {
            return Err(Error::not_enough_rows_available(self.k));
        }

        let column = column.index();
        let rows = from_row..self.usable_rows.end;
        let assigned = self
            .fixed_assigned
            .get_mut(column)
            .ok_or(Error::BoundsFailure)?;
        if let Some(row) = rows.clone().find(|&row| assigned[row]) {
            return Err(Error::FixedCellAlreadyAssigned { column, row });
        }
        let filler = to.assign()?;
        self.fixed[column][rows.clone()].fill(filler);
        assigned[rows].fill(true);

        Ok(())
    }
}

impl<F: Field> Assembly<F> {
    pub(in crate::plonk) fn finish(self, cs: ConstraintSystem<F>) -> Assembled<F> {
        let rows = 1usize << self.k;
        let mut fixed = evaluate_columns(self.fixed);
        let (cs, selector_polys, _) = cs.compress_selectors(self.selectors);
        fixed.extend(selector_polys);
        let binary_bound_cells = {
            let mut cells = self.binary_bound_cells;
            cells.sort_unstable();
            cells.dedup();
            cells
        };

        Assembled {
            cs,
            fixed,
            permutation: self.permutation.into_mapping(),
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

        self.selectors
            .get_mut(selector.0)
            .ok_or(Error::InvalidQuery)?[row] = true;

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
        if !self.usable_rows.contains(&row) {
            return Err(Error::not_enough_rows_available(self.k));
        }
        if column.index() >= self.num_advice_columns {
            return Err(Error::InvalidQuery);
        }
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
        self.write_fixed(column, row, || to().into_field())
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

        self.permutation
            .copy(left_column, left_row, right_column, right_row)
    }

    fn fill_from_row(
        &mut self,
        column: Column<Fixed>,
        from_row: usize,
        to: Value<Assigned<F>>,
    ) -> Result<(), Error> {
        self.fill_fixed(column, from_row, to)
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

    #[test]
    fn fixed_assignments_and_padding_cannot_overwrite_each_other() {
        let mut cs = ConstraintSystem::<Fp>::default();
        let f = cs.fixed_column();
        let mut assembly = Assembly::new(4, &cs).unwrap();
        assembly
            .assign_fixed(|| "", f, 2, || Value::known(Fp::ZERO))
            .unwrap();
        let fill = Value::known(Fp::ONE.into());
        assert!(matches!(
            assembly.fill_from_row(f, 1, fill),
            Err(Error::FixedCellAlreadyAssigned { row: 2, .. })
        ));
        // No partial fill before the conflicting row.
        assembly
            .assign_fixed(|| "", f, 1, || Value::known(Fp::ZERO))
            .unwrap();
        assembly.fill_from_row(f, 3, fill).unwrap();
        for row in [2, 3] {
            assert!(matches!(
                assembly.assign_fixed(|| "", f, row, || Value::known(Fp::from(2))),
                Err(Error::FixedCellAlreadyAssigned { .. })
            ));
        }
        assert_eq!(
            &assembly.finish(cs).fixed[0][1..4],
            &[Fp::ZERO, Fp::ZERO, Fp::ONE]
        );
    }

    #[test]
    fn batch_evaluation_preserves_order_and_zero_denominators() {
        let columns = vec![
            vec![
                Assigned::Zero,
                Assigned::Rational(Fp::from(6), Fp::from(2)),
                Assigned::Rational(Fp::from(5), Fp::ZERO),
            ],
            vec![
                Assigned::Trivial(Fp::from(7)),
                Assigned::Rational(Fp::from(9), Fp::from(3)),
            ],
        ];
        assert_eq!(
            evaluate_columns(columns),
            [
                vec![Fp::ZERO, Fp::from(3), Fp::ZERO],
                vec![Fp::from(7), Fp::from(3)]
            ]
        );
    }
}
