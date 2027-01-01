//! Capture and export Halo 2 prover and verifier runs for fixtures.
//!
//! Enable the `fingerprints` feature to build both modules.

#[cfg(feature = "unstable-prover-fingerprint")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-prover-fingerprint")))]
pub mod prover;

#[cfg(feature = "unstable-verifier-fingerprint")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-verifier-fingerprint")))]
pub mod verifier;
