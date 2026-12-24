//! Ironwood recovery and key switch proofs.

#[cfg(any(feature = "recovery-circuit", feature = "key-switch-device"))]
mod gadget;
#[cfg(feature = "recovery-circuit")]
mod ironwood_join_split;
pub(super) mod key_switch;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::{
    HardwareAuthorization, Instance as JoinSplitInstance, JoinSplitKey, JoinSplitVerifier,
    JoinSplitWitness, KeySwitchValidityKey, LegacyLeaf, RecoveryAnchor, RecoveryBenchmarkFixture,
    RecoveryPath, RecoveryTree, SpendAuthorization,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::tree::{KeySwitchPath, KeySwitchRoot, KeySwitchTree};
