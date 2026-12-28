//! Static circuit assembly that does not prepare univariate polynomials: fixed
//! columns, selectors and copy cycles. Native key generation keeps its own assembly.

use std::ops::Range;

use ff::Field;

use super::super::{
    Assigned, Error,
    assigned::evaluate_columns,
    circuit::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Expression, Fixed,
        FloorPlanner, Instance, Selector,
    },
    lookup, permutation,
};
use crate::circuit::Value;

/// Records the fixed cells, selectors and copies of a circuit during synthesis.
#[derive(Debug)]
pub struct Assembly<F: Field> {
    pub(super) k: u32,
    // Each fixed column up to its last assigned row. The rows after that are
    // zero, and a column that is never assigned stays empty: a circuit has
    // many fixed columns of `2^k` rows, and most are assigned on few of them.
    pub(super) fixed: Vec<Vec<Assigned<F>>>,
    pub(super) permutation: permutation::keygen::Assembly,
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
    permutation: permutation::keygen::Mapping,
    /// The values of the fixed columns, with the compressed selectors last.
    pub fixed: Vec<Vec<F>>,
    /// The rows available for assignments and copies.
    pub usable_rows: Range<usize>,
    /// The number of rows.
    pub rows: usize,
    /// The assigned cells, as distinct (column index, row) pairs in order, of the
    /// advice columns that require binary bindings.
    pub binary_bound_cells: Vec<(usize, usize)>,
}

impl<F: Field> Assembled<F> {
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

    /// Returns the next cell in the copy cycle of each cell. A cell is a position in
    /// [`Self::copy_columns`] and a row.
    pub fn copy_cycles(&self) -> &[Vec<(usize, usize)>] {
        &self.permutation.0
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
            permutation: permutation::keygen::Assembly::new(rows, &cs.permutation),
            selectors: vec![vec![false; rows]; cs.num_selectors],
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
        // Free what only merging copies needed before allocating the selector columns.
        let permutation = self.permutation.into_mapping();
        // The rows after the last assigned one are zero. Evaluation reuses
        // the larger allocation of the unevaluated column.
        let extend = |mut column: Vec<F>| {
            column.resize(rows, F::ZERO);
            column.shrink_to_fit();
            column
        };
        // A fraction needs its denominator inverted, which is done for all
        // the columns at once. Fixed columns seldom hold one, and without
        // one each column is its own work: nothing else runs beside the
        // synthesis, so the workers are free to take a column each.
        let fractions = (self.fixed.iter().flatten()).any(|value| value.denominator().is_some());
        let mut fixed: Vec<Vec<F>> = if fractions {
            evaluate_columns(self.fixed)
                .into_iter()
                .map(extend)
                .collect()
        } else {
            use crate::multicore::{IntoParallelIterator, ParallelIterator};
            (self.fixed.into_par_iter())
                .map(|column| {
                    let whole = |value| match value {
                        Assigned::Trivial(value) => value,
                        _ => F::ZERO,
                    };
                    extend(column.into_iter().map(whole).collect())
                })
                .collect()
        };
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
        let value = to().into_field().assign()?;
        if col.len() <= row {
            // A column grows a row at a time, so ask for all its rows at
            // once. The rows that are never assigned are never written.
            if col.capacity() <= row {
                col.reserve_exact(self.usable_rows.end - col.len());
            }
            col.resize(row + 1, Assigned::Zero);
        }
        col[row] = value;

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

        self.permutation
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

        let filler = to.assign()?;
        col.truncate(from_row);
        col.resize(from_row, Assigned::Zero);
        col.resize(self.usable_rows.end, filler);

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
