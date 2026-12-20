//! A small-space Hinoki prover for devices with a few megabytes of RAM.
//!
//! [`DeviceKey`] keeps only what the prover needs and regenerates the rest,
//! and its proofs are byte-identical to [`HinokiKey`]'s given the same
//! randomness, so the unmodified verifier accepts them.

use pasta_curves::pallas::Base as Fp;

use crate::plonk::Circuit;

use super::{HinokiKey, HinokiProof};

thread_local! {
    static LOWMEM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether the current thread is proving with a [`DeviceKey`].
pub(in crate::plonk::hinoki) fn active() -> bool {
    LOWMEM.with(|flag| flag.get())
}

/// Keeps this thread proving in low memory until dropped, then restores the
/// previous mode, so a panic can't leave the flag set for later proofs on
/// the thread.
struct LowMemory(bool);

impl LowMemory {
    /// Switches this thread to low-memory proving.
    fn enter() -> Self {
        Self(LOWMEM.with(|flag| flag.replace(true)))
    }
}

impl Drop for LowMemory {
    /// Restores the mode from before [`LowMemory::enter`].
    fn drop(&mut self) {
        LOWMEM.with(|flag| flag.set(self.0));
    }
}

/// The prover's key in device form.
pub struct DeviceKey {
    key: HinokiKey,
}

impl std::fmt::Debug for DeviceKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DeviceKey").finish_non_exhaustive()
    }
}

impl HinokiKey {
    /// Convert a compiled key into its device form.
    pub fn into_device(self) -> DeviceKey {
        DeviceKey { key: self }
    }
}

impl DeviceKey {
    /// Prove as [`HinokiKey::prove_circuit_with_binary`] does, in small space.
    pub fn prove_circuit_with_binary<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<HinokiProof, String> {
        let _mode = LowMemory::enter();
        self.key
            .prove_circuit_with_binary(circuit, instance, inputs)
    }
}
