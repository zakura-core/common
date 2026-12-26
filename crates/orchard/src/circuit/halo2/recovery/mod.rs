//! The recovery statements and the key switch proofs.

#[cfg(any(feature = "recovery-circuit", feature = "key-switch-device"))]
mod gadget;
#[cfg(feature = "recovery-circuit")]
mod ironwood_join_split;
pub(super) mod key_switch;
#[cfg(feature = "recovery-circuit")]
mod orchard_recovery;
#[cfg(feature = "recovery-circuit")]
mod sapling_recovery;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::{
    BonsaiAuthorization, Instance as JoinSplitInstance, JoinSplitKey, JoinSplitRecoveryInput,
    JoinSplitRecoveryKey, JoinSplitRecoveryProof, JoinSplitRecoveryStatement,
    JoinSplitRecoveryWitness, JoinSplitRecoveryWitnessError, JoinSplitVerifier, JoinSplitWitness,
    LegacyLeaf, MissingLeftSibling, RecoveryAnchor, RecoveryBenchmarkFixture, RecoveryPath,
    RecoveryTree,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
#[cfg(feature = "recovery-circuit")]
pub use key_switch::validity::KeySwitchValidityKey;
#[cfg(feature = "recovery-circuit")]
pub use orchard_recovery::OrchardRecoveryBenchmarkFixture;
#[cfg(feature = "recovery-circuit")]
pub use sapling_recovery::SaplingRecoveryBenchmarkFixture;
