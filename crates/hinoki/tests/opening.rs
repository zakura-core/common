//! Proves and verifies through the public interface, against the library as
//! other crates build it. The unit tests cannot stand in for this: in a test
//! build the BEEP verifier also batches its weights densely, to compare them
//! with the rows it defers.
#![cfg(feature = "std")]

use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Instance},
};
use hinoki::{BinaryCircuit, HinokiKey, HinokiProof, InstanceShape, InstanceValue, OpeningProfile};
use pasta_curves::Fp;

/// One advice cell equal to one public cell.
struct Copy(Fp);

impl Circuit<Fp> for Copy {
    type Config = (Column<Advice>, Column<Instance>);
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self(Fp::zero())
    }

    fn configure(cs: &mut ConstraintSystem<Fp>) -> Self::Config {
        let config = (cs.advice_column(), cs.instance_column());
        cs.enable_equality(config.0);
        cs.enable_equality(config.1);
        config
    }

    fn synthesize(
        &self,
        (advice, public): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let cell = layouter.assign_region(
            || "copy",
            |mut region| region.assign_advice(|| "value", advice, 0, || Value::known(self.0)),
        )?;
        layouter.constrain_instance(cell.cell(), public, 0)
    }
}

#[test]
fn the_verifier_accepts_an_opening_and_rejects_changed_ones() {
    // Both of BEEP's second fold counts.
    for (ladder, recursive_k) in [
        ("beep-mask-pallas-compact:6-7", 4),
        ("beep-mask-pallas-compact:6-8", 3),
    ] {
        let circuit = Copy(Fp::from(3));
        let column = [Fp::from(3)];
        let instance: &[&[Fp]] = &[&column];
        let profile = OpeningProfile {
            ladder,
            row_log: Some(16),
            recursive_k,
            query_grinding: 0,
            final_log: 0,
            fold_raise: 0,
        };
        let key = HinokiKey::from_circuit_with_separated_binary(
            4,
            &circuit,
            b"opening test",
            InstanceShape::new([[InstanceValue::Field]]),
            BinaryCircuit::default(),
            profile,
        )
        .unwrap();
        let bytes = key
            .prove_circuit_with_binary(&circuit, instance, &[])
            .unwrap()
            .to_bytes();
        let proof = HinokiProof::from_bytes(&key, &bytes).unwrap();
        assert!(key.verify(instance, &proof));
        let other = [Fp::from(4)];
        assert!(!key.verify(&[&other], &proof));
        // The BEEP opening is the end of the proof. Change one bit in each
        // of 64 bytes spread over its last quarter.
        let start = bytes.len() - bytes.len() / 4;
        for position in (start..bytes.len()).step_by((bytes.len() - start).div_ceil(64)) {
            let mut changed = bytes.clone();
            changed[position] ^= 1 << (position % 8);
            let accepted = HinokiProof::from_bytes(&key, &changed)
                .is_some_and(|proof| key.verify(instance, &proof));
            assert!(!accepted, "byte {position}");
        }
    }
}
