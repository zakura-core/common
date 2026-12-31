use crate::{HinokiKey, HinokiProof, circuit::relation::Witness};
use pasta_curves::pallas::Base as Fp;

/// Check the same assembled witness that the real prover receives.
pub(crate) struct CheckedProver;

impl CheckedProver {
    /// Compare every real proof in the test build with the direct check.
    pub(crate) fn prove_attempt(
        key: &HinokiKey,
        instance: &[&[Fp]],
        witness: Witness,
    ) -> Result<Option<HinokiProof>, String> {
        let checked = key.relation.check_witness(&witness, instance);
        // A device can also fail for want of memory or randomness.
        let device = crate::lowmem::active();
        let proved = key.prove_attempt(instance, witness);
        let agree = match &proved {
            Ok(Some(_)) => checked.is_ok(),
            Ok(None) => true,
            Err(_) => checked.is_err() || device,
        };
        assert!(
            agree,
            "check: {checked:?}, proof: {:?}",
            proved.as_ref().map(Option::is_some)
        );
        proved
    }
}
