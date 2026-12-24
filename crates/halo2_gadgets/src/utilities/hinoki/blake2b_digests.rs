//! Expose native digest words as public inputs for binary proofs in tests and benchmarks.
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance},
};
use pasta_curves::pallas::Base as Fp;

#[derive(Clone)]
pub(super) struct Digests(pub(super) Vec<Fp>);

impl Circuit<Fp> for Digests {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(vec![Fp::from(0); self.0.len()])
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let words = meta.advice_column();
        let public = meta.instance_column();
        meta.enable_equality(words);
        meta.enable_equality(public);
        (words, public)
    }

    fn synthesize(
        &self,
        (words, public): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let cells = layouter.assign_region(
            || "digest words",
            |mut region| {
                self.0
                    .iter()
                    .enumerate()
                    .map(|(i, word)| {
                        Ok(region
                            .assign_advice(|| "word", words, i, || Value::known(*word))?
                            .cell())
                    })
                    .collect::<Result<Vec<_>, Error>>()
            },
        )?;
        for (row, cell) in cells.into_iter().enumerate() {
            layouter.constrain_instance(cell, public, row)?;
        }
        Ok(())
    }
}
