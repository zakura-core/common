//! Exercise the linked Hinoki prover, proof encoding and verifier on a small
//! binary circuit. This executable also gives reviewers a linked artifact to inspect.

use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance},
};
use hinoki::{
    BinaryCircuitBuilder, HinokiKey, HinokiProof, InstanceShape, InstanceValue, OpeningProfile,
};
use pasta_curves::pallas::Base as Fp;

// Halo2 exposes the result at (column 0, row 0). Hinoki's binary circuit
// constrains it to the AND of two witness bits.
struct PublicBit;

impl Circuit<Fp> for PublicBit {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let bit = meta.advice_column();
        let public = meta.instance_column();
        meta.enable_equality(bit);
        meta.enable_equality(public);
        (bit, public)
    }

    fn synthesize(
        &self,
        (bit, public): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "AND result",
            |mut region| {
                region.assign_advice_from_instance(|| "bit", public, 0, bit, 0)?;
                Ok(())
            },
        )
    }
}

fn main() -> Result<(), String> {
    let mut builder = BinaryCircuitBuilder::new();
    let left = builder.input()?;
    let right = builder.input()?;
    let output = builder.and(&left, &right)?;
    builder.bind((0, 0), &[output])?;

    let key = HinokiKey::from_circuit_with_separated_binary(
        4,
        &PublicBit,
        b"hinoki-self-check",
        InstanceShape::new([[InstanceValue::Unsigned(1)]]),
        builder.build()?,
        OpeningProfile {
            ladder: "beep-mask-pallas-compact:6-8~14-10",
            row_log: Some(16),
            recursive_k: 3,
            query_grinding: 18,
            final_log: 0,
            fold_raise: 0,
        },
    )?;
    let one = [Fp::from(1)];
    let bytes = key
        .prove_circuit_with_binary(&PublicBit, &[&one], &[true, true])?
        .to_bytes();
    let proof = HinokiProof::from_bytes(&key, &bytes).ok_or("proof decoding failed")?;
    if !key.verify(&[&one], &proof) || key.verify(&[&[Fp::from(0)]], &proof) {
        return Err("unexpected verification result".into());
    }
    println!("Hinoki self-check passed ({} proof bytes)", bytes.len());
    Ok(())
}
