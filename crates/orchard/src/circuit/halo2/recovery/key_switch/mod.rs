//! The wallet operations and authorization proof for registering a signing key.

#[cfg(feature = "recovery-circuit")]
pub(super) mod authorization;
pub mod hardware_wallet;
#[cfg(feature = "recovery-circuit")]
pub(super) mod statement;
#[cfg(feature = "recovery-circuit")]
pub(super) mod tree;
