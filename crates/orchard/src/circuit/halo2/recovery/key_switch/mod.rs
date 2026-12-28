//! The wallet operations and the authorization and validity proofs of a key switch.

#[cfg(feature = "recovery-proofs")]
pub(super) mod authorization;
pub mod hardware_wallet;
#[cfg(feature = "recovery-proofs")]
pub(super) mod orchard_recovery;
#[cfg(any(feature = "recovery-proofs", feature = "key-switch-device"))]
pub(super) mod statement;
#[cfg(feature = "recovery-proofs")]
pub(super) mod validity;

// Both key switch proofs must keep the layout used by the pinned keys
// and the hardware wallet's authorization proof.
#[cfg(feature = "recovery-proofs")]
fn keygen_options() -> hinoki::KeygenOptions {
    hinoki::KeygenOptions::default().without_private_advice_inlining()
}
