//! Proving errors that distinguish retryable public aborts from failures.

use alloc::string::String;
use core::fmt;

/// A public transcript event after which a prover may abandon the attempt and
/// draw fresh randomness.
///
/// Each reason is either a transcript-derived predicate that both the prover
/// and verifier reject, or a prover-side bound that prevents encoding a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum PublicAbort {
    /// A fold challenge or batching scalar of the BEEP opening was zero.
    ZeroCoin,
    /// A multiplication-triple sacrifice challenge was zero.
    ZeroSacrificeChallenge,
    /// A compact proof-of-work nonce exceeded 16 bits.
    NonceOverflow,
    /// Reserved for a future public check on structured mask placement.
    PublicCheck,
}

impl fmt::Display for PublicAbort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroCoin => f.write_str("BEEP opening sampled a zero coin"),
            Self::ZeroSacrificeChallenge => f.write_str("sacrifice challenge was zero"),
            Self::NonceOverflow => f.write_str("compact proof-of-work nonce exceeded 16 bits"),
            Self::PublicCheck => f.write_str("public mask check failed"),
        }
    }
}

/// The outcome of a single proving attempt.
///
/// [`Self::Retryable`] carries a [`PublicAbort`] that may be resolved by
/// retrying with fresh randomness. [`Self::Failed`] indicates a witness,
/// shape, allocation, or runtime error that retrying will not fix.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProveError {
    /// The attempt stopped on a public abort and may be retried.
    Retryable(PublicAbort),
    /// The attempt failed permanently with a diagnostic message.
    Failed(String),
}

impl ProveError {
    /// Returns `true` if the attempt ended in a retryable public abort.
    pub fn is_retryable(&self) -> bool {
        matches!(self, Self::Retryable(_))
    }
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Retryable(abort) => fmt::Display::fmt(abort, f),
            Self::Failed(message) => f.write_str(message),
        }
    }
}

impl core::error::Error for ProveError {}

impl From<String> for ProveError {
    fn from(message: String) -> Self {
        Self::Failed(message)
    }
}

impl From<&str> for ProveError {
    fn from(message: &str) -> Self {
        Self::Failed(String::from(message))
    }
}

impl From<ProveError> for String {
    fn from(error: ProveError) -> Self {
        match error {
            ProveError::Retryable(abort) => alloc::format!("{abort}"),
            ProveError::Failed(message) => message,
        }
    }
}
