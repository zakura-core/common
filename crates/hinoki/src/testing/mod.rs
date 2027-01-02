//! Helpers for checking circuit assignments and testing the prover.
mod checked_prover;
mod checker;
mod trace;

pub use crate::pcs::with_zero_opening_coin_once;
pub(crate) use checked_prover::CheckedProver;
pub use checker::{CheckError, CircuitChecker};
pub use trace::AdviceTrace;
