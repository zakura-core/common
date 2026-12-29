//! Locate the circuit cells used by delegated hashes during key generation.

use std::fmt;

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
        Self::from_configured(k, circuit, cs, config, visit)
    }

    /// [`Self::from_circuit`], for a circuit that is configured already:
    /// `config` is what [`Circuit::configure`] returned for `cs`.
    ///
    /// A caller that reads the configuration to know which cells to look
    /// for has configured the circuit, and hands that over here in place of
    /// configuring it a second time.
    pub fn from_configured<C: Circuit<Fp>>(
        k: u32,
        circuit: &C,
        cs: ConstraintSystem<Fp>,
        config: C::Config,
        visit: impl FnMut(usize, &str, CellAddress),
    ) -> Result<Self, Error> {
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
