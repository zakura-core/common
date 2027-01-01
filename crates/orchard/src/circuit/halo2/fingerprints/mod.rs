//! Orchard Action prover and verifier fixture drivers.

mod fixtures;
#[cfg(feature = "prover-fixture")]
mod prover;
#[cfg(feature = "verifier-fingerprint")]
mod verifier;
