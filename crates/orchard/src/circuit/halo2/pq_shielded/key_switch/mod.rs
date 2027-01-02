//! The wallet operations and the authorization and validity proofs of a key switch.

#[cfg(feature = "pq-shielded-proofs")]
pub(super) mod authorization;
pub mod hardware_wallet;
#[cfg(feature = "pq-shielded-proofs")]
pub(super) mod orchard;
#[cfg(any(feature = "pq-shielded-proofs", feature = "key-switch-device"))]
pub(super) mod statement;
#[cfg(feature = "hinoki-trace")]
mod trace;
#[cfg(feature = "pq-shielded-proofs")]
pub(super) mod validity;

#[cfg(feature = "hinoki-trace")]
pub use trace::{trace_ks, trace_ks_orchard, trace_ks_validity};

// Both key switch proofs must keep the layout used by the pinned keys
// and the hardware wallet's authorization proof.
#[cfg(feature = "pq-shielded-proofs")]
fn keygen_options() -> hinoki::KeygenOptions {
    hinoki::KeygenOptions::default().without_private_advice_inlining()
}
