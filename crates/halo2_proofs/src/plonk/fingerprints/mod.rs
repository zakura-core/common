//! Capture and export Halo 2 prover and verifier runs for fixtures.
//!
//! Enable `prover-fixture` for the prover or `verifier-fingerprint` for the verifier.

#[cfg(feature = "prover-fixture")]
#[cfg_attr(docsrs, doc(cfg(feature = "prover-fixture")))]
pub mod prover;

#[cfg(feature = "verifier-fingerprint")]
#[cfg_attr(docsrs, doc(cfg(feature = "verifier-fingerprint")))]
pub mod verifier;
