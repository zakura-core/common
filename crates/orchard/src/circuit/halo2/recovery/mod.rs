//! Ironwood recovery and key switch proofs.

#[cfg(feature = "recovery-circuit")]
mod gadget;
#[cfg(feature = "recovery-circuit")]
mod ironwood_join_split;
pub(super) mod key_switch;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::{
    Instance as JoinSplitInstance, JoinSplitWitness, KeySwitchValidityKey, LegacyLeaf,
    RecoveryAnchor, RecoveryBenchmarkFixture, RecoveryPath, RecoveryTree,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::tree::{KeySwitchPath, KeySwitchRoot, KeySwitchTree};
