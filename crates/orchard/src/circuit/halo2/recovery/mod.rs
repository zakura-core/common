//! Ironwood recovery and key switch proofs.

#[cfg(feature = "recovery-circuit")]
mod gadget;
#[cfg(feature = "recovery-circuit")]
mod ironwood_join_split;
pub(super) mod key_switch;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::{
    JoinSplitInput, JoinSplitKey, JoinSplitProof, JoinSplitStatement, JoinSplitWitness,
    JoinSplitWitnessError, MissingLeftSibling, RecoveryAnchor, RecoveryBenchmarkFixture,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
