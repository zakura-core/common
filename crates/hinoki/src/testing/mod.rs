//! Inspect and check circuit assignments without generating a proof.
mod trace;
use crate::{HinokiKey, HinokiProof, circuit::relation::Witness};
use halo2_proofs::plonk::Circuit;
use pasta_curves::pallas::Base as Fp;
pub use trace::AdviceTrace;

/// Check a circuit with the same compiled relation that the prover uses.
#[derive(Debug)]
pub struct CircuitChecker<'a>(pub &'a HinokiKey);

impl CircuitChecker<'_> {
    /// Check the witness that [`HinokiKey::prove_circuit_with_binary`] would commit to, without
    /// making a proof.
    ///
    /// A mock prover checks the field circuit alone. This checks the compiled relation, so
    /// it also refuses a witness whose cells differ from the binary wires they are bound to.
    /// It takes the prover's own path to the witness, and refuses what makes that path fail.
    /// What a proof adds is the soundness of the argument, which this says nothing about.
    pub fn check_circuit_with_binary<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), String> {
        let selection = &self.0.advice_selection;
        let advice = self.0.circuit_advice(circuit, instance, selection)?;
        let advice = |cell: usize| advice[selection.rank(cell).expect("a selected advice cell")];
        let witness = self
            .0
            .relation
            .witness_from_advice(instance, inputs, advice)?;
        self.0.relation.check_witness(&witness, instance)
    }

    /// [`Self::check_circuit_with_binary`] for a prover who lies in a cell of the field
    /// circuit and then gives the binary circuit whatever inputs agree with it.
    ///
    /// Every input that is bound to a cell takes the bit of that cell, whatever `inputs`
    /// says. The others keep theirs. So a refusal means that a constraint refuses the lie,
    /// and not that two parts of the witness disagree by accident.
    pub fn check_circuit_following_cells<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), String> {
        let selection = &self.0.advice_selection;
        let advice = self.0.circuit_advice(circuit, instance, selection)?;
        let advice = |cell: usize| advice[selection.rank(cell).expect("a selected advice cell")];
        let relation = &self.0.relation;
        let witness = relation.witness_from_advice(instance, inputs, advice)?;
        // The equations do not read the inputs, so most lies end here.
        relation.check_equations(&witness, instance)?;
        let inputs = relation.inputs_from_cells(&witness, inputs)?;
        let witness = relation.witness_from_advice(instance, &inputs, advice)?;
        relation.check_witness(&witness, instance)
    }
}

/// Compare every real proof in the test build with the direct check.
pub(crate) fn cross_check(
    key: &HinokiKey,
    instance: &[&[Fp]],
    witness: Witness,
    prove: impl FnOnce(&HinokiKey, &[&[Fp]], Witness) -> Result<HinokiProof, String>,
) -> Result<HinokiProof, String> {
    let checked = key.relation.check_witness(&witness, instance);
    // A device can also fail for want of memory or randomness.
    let device = crate::lowmem::active();
    let proved = prove(key, instance, witness);
    let agree = checked.is_ok() == proved.is_ok() || (device && proved.is_err());
    assert!(agree, "check: {checked:?}, proof: {:?}", proved.map(|_| ()));
    proved
}
