//! The wallet operations and the authorization and validity proofs of a key switch.

#[cfg(feature = "recovery-circuit")]
pub(super) mod authorization;
pub mod hardware_wallet;
#[cfg(feature = "recovery-circuit")]
pub(super) mod statement;
#[cfg(feature = "recovery-circuit")]
pub(super) mod validity;
