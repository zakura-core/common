//! Ironwood recovery and key switch proofs.

#[cfg(any(feature = "recovery-circuit", feature = "key-switch-device"))]
mod gadget;
#[cfg(feature = "recovery-circuit")]
mod ironwood_join_split;
pub(super) mod key_switch;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::{
    BonsaiAuthorization, Instance as JoinSplitInstance, JoinSplitKey, JoinSplitVerifier,
    JoinSplitWitness, KeySwitchValidityKey, LegacyLeaf, RecoveryAnchor, RecoveryBenchmarkFixture,
    RecoveryPath, RecoveryTree,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
