//! Bounded retry loop for Hinoki proving attempts that end in a public abort.

use alloc::string::String;
use core::fmt;

use hinoki::PublicAbort;

/// Error returned when a bounded sequence of proving attempts does not finish.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProveRetryError {
    /// Every allowed attempt stopped on a retryable public abort.
    Exhausted {
        /// Total attempts performed (equals `max_attempts`).
        attempts: usize,
        /// The public abort reason from the final attempt (or `None` when `max_attempts == 0`).
        last: Option<PublicAbort>,
    },
    /// An attempt failed with a non-retryable error.
    Failed(String),
}

impl fmt::Display for ProveRetryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exhausted {
                attempts,
                last: Some(reason),
            } => write!(f, "proving aborted {attempts} times (last: {reason})"),
            Self::Exhausted {
                attempts,
                last: None,
            } => write!(f, "proving exhausted after {attempts} attempts"),
            Self::Failed(message) => f.write_str(message),
        }
    }
}

impl core::error::Error for ProveRetryError {}

/// Run `attempt` up to `max_attempts` times, retrying only on
/// [`hinoki::ProveError::Retryable`].
pub fn prove_with_retries<T>(
    max_attempts: usize,
    mut attempt: impl FnMut() -> Result<T, hinoki::ProveError>,
) -> Result<T, ProveRetryError> {
    let mut last = None;
    for _ in 0..max_attempts {
        match attempt() {
            Ok(proof) => return Ok(proof),
            Err(hinoki::ProveError::Retryable(reason)) => last = Some(reason),
            Err(hinoki::ProveError::Failed(message)) => {
                return Err(ProveRetryError::Failed(message));
            }
        }
    }
    Err(ProveRetryError::Exhausted {
        attempts: max_attempts,
        last,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retries_until_an_attempt_succeeds() {
        let mut calls = 0;
        let result = prove_with_retries(4, || {
            calls += 1;
            if calls < 3 {
                Err(hinoki::ProveError::Retryable(PublicAbort::ZeroCoin))
            } else {
                Ok("proof")
            }
        });
        assert_eq!(result, Ok("proof"));
        assert_eq!(calls, 3);
    }

    #[test]
    fn exhausting_the_bound_is_its_own_error() {
        let zero = prove_with_retries::<()>(0, || unreachable!());
        assert_eq!(
            zero,
            Err(ProveRetryError::Exhausted {
                attempts: 0,
                last: None,
            })
        );
        let mut calls = 0;
        let exhausted = prove_with_retries::<()>(2, || {
            calls += 1;
            Err(hinoki::ProveError::Retryable(
                PublicAbort::ZeroSacrificeChallenge,
            ))
        });
        assert_eq!(calls, 2);
        assert_eq!(
            exhausted,
            Err(ProveRetryError::Exhausted {
                attempts: 2,
                last: Some(PublicAbort::ZeroSacrificeChallenge),
            })
        );
    }

    #[test]
    fn a_failure_is_not_retried() {
        let mut calls = 0;
        let result = prove_with_retries::<()>(5, || {
            calls += 1;
            Err(hinoki::ProveError::Failed("unsatisfied".into()))
        });
        assert_eq!(calls, 1);
        assert_eq!(result, Err(ProveRetryError::Failed("unsatisfied".into())));
    }
}
