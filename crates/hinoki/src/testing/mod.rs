//! Inspect and check circuit assignments without generating a proof.
mod checked_prover;
mod checker;
mod trace;

pub(crate) use checked_prover::CheckedProver;
pub use checker::{CheckError, CircuitChecker};
pub use trace::AdviceTrace;
