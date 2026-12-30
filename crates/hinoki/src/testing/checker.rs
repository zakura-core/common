use crate::HinokiKey;
use halo2_proofs::plonk::Circuit;
use pasta_curves::pallas::Base as Fp;

/// Distinguish a rejected witness from a check that could not run.
#[derive(Debug, PartialEq, Eq)]
pub enum CheckError {
    /// The circuit could not assign its advice cells.
    Synthesis(String),
    /// The instance, packed values, lookups, equations or bindings failed a check.
    Rejected(String),
    /// The binary inputs or the selected checking mode do not match the key.
    Configuration(String),
}

/// Evaluate the compiled constraints directly. This does not test proof soundness.
#[derive(Debug)]
pub struct CircuitChecker<'a> {
    key: &'a HinokiKey,
}

enum Inputs {
    Supplied,
    Rebound,
}

impl<'a> CircuitChecker<'a> {
    /// Use the compiled relation from this proving key.
    pub fn new(key: &'a HinokiKey) -> Self {
        Self { key }
    }

    /// Check the exact binary inputs supplied by the caller.
    pub fn check<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), CheckError> {
        self.evaluate(circuit, instance, inputs, Inputs::Supplied)
    }

    /// Recompute bound binary inputs from the assigned cells after a mutation.
    /// Unbound inputs keep their supplied values. Requires a separated binary witness.
    pub fn check_with_rebound_inputs<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<(), CheckError> {
        self.evaluate(circuit, instance, inputs, Inputs::Rebound)
    }

    fn evaluate<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
        mode: Inputs,
    ) -> Result<(), CheckError> {
        let relation = &self.key.relation;
        if inputs.len() != relation.binary.input_count() {
            return Err(CheckError::Configuration(
                "wrong number of binary inputs".into(),
            ));
        }
        if !self.key.accepts_instance(instance) {
            return Err(CheckError::Rejected("invalid public inputs".into()));
        }
        let selection = &self.key.advice_selection;
        let advice = self
            .key
            .circuit_advice(circuit, instance, selection)
            .map_err(CheckError::Synthesis)?;
        let assemble = |bits: &[bool]| {
            relation
                .witness_from_advice(instance, bits, |cell| {
                    Some(advice[selection.rank(cell).expect("a selected advice cell")])
                })
                .map_err(|error| CheckError::Rejected(error.into()))
        };
        let mut witness = assemble(inputs)?;
        if matches!(mode, Inputs::Rebound) {
            // Field equations are independent of the binary inputs. Reject early
            // before evaluating the binary circuit a second time.
            relation
                .check_equations(&witness, instance)
                .map_err(CheckError::Rejected)?;
            let rebound = relation
                .inputs_from_cells(&witness, inputs)
                .map_err(CheckError::Configuration)?;
            witness = assemble(&rebound)?;
        }
        relation
            .check_witness(&witness, instance)
            .map_err(CheckError::Rejected)
    }
}
