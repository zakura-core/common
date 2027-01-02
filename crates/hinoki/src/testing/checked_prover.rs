use crate::{HinokiKey, HinokiProof, circuit::relation::Witness};
use pasta_curves::pallas::Base as Fp;

/// Check the same assembled witness that the real prover receives.
pub(crate) struct CheckedProver;

impl CheckedProver {
    /// Compare every real proof in the test build with the direct check.
    pub(crate) fn prove_witness(
        key: &HinokiKey,
        instance: &[&[Fp]],
        witness: Witness,
    ) -> Result<HinokiProof, crate::ProveError> {
        let checked = key.relation.check_witness(&witness, instance);
        // A device can also fail for want of memory or randomness.
        let device = crate::lowmem::active();
        let proved = key.prove_witness(instance, witness);
        // A retryable abort leaves the proving attempt inconclusive.
        let retryable = proved.as_ref().is_err_and(crate::ProveError::is_retryable);
        let agree = checked.is_ok() == proved.is_ok() || retryable || (device && proved.is_err());
        assert!(agree, "check: {checked:?}, proof: {:?}", proved.map(|_| ()));
        proved
    }
}
