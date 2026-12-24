//! The wallet operations and authorization proof for registering a signing key.

#[cfg(feature = "recovery-circuit")]
pub(super) mod authorization;
pub mod hardware_wallet;
#[cfg(any(feature = "recovery-circuit", feature = "key-switch-device"))]
pub(super) mod statement;
#[cfg(feature = "recovery-circuit")]
pub(super) mod tree;
