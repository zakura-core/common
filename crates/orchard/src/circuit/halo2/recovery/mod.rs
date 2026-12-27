//! The recovery statements and the key switch proofs.

#[cfg(any(feature = "recovery-proofs", feature = "key-switch-device"))]
mod gadget;
#[cfg(feature = "recovery-proofs")]
mod ironwood_join_split;
pub(super) mod key_switch;
// The key switch proves Orchard notes with this statement's circuit.
#[cfg(feature = "recovery-proofs")]
#[cfg_attr(not(feature = "closed-pool-verification"), allow(dead_code))]
mod orchard_recovery;
#[cfg(feature = "closed-pool-verification")]
mod sapling_recovery;

#[cfg(feature = "recovery-circuit")]
pub use ironwood_join_split::RecoveryBenchmarkFixture;
#[cfg(feature = "recovery-proofs")]
pub use ironwood_join_split::{
    BonsaiAuthorization, BonsaiJoinSplitKey, BonsaiJoinSplitVerifier,
    Instance as JoinSplitInstance, JoinSplitWitness, LegacyLeaf, MissingLeftSibling,
    RecoveryAnchor, RecoveryPath, RecoveryTree, SpendingKeyJoinSplitInput, SpendingKeyJoinSplitKey,
    SpendingKeyJoinSplitProof, SpendingKeyJoinSplitStatement, SpendingKeyJoinSplitWitness,
    SpendingKeyJoinSplitWitnessError,
};
#[cfg(feature = "recovery-proofs")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
#[cfg(feature = "recovery-proofs")]
pub use key_switch::orchard_recovery::{
    Instance as KeySwitchOrchardInstance, KeySwitchOrchardKey, KeySwitchOrchardWitness,
    OrchardRecoveryPath, OrchardRecoveryTree,
};
#[cfg(feature = "recovery-proofs")]
pub use key_switch::validity::KeySwitchValidityKey;
#[cfg(feature = "recovery-circuit")]
pub use orchard_recovery::OrchardRecoveryBenchmarkFixture;
#[cfg(feature = "recovery-circuit")]
pub use sapling_recovery::SaplingRecoveryBenchmarkFixture;

#[cfg(feature = "closed-pool-verification")]
mod closed;
#[cfg(feature = "closed-pool-verification")]
pub use crate::ClosedPoolStatement;
#[cfg(feature = "closed-pool-recovery")]
pub use closed::ClosedPoolPath;
#[cfg(feature = "closed-pool-verification")]
pub use orchard_recovery::wallet::OrchardRecoveryKey;
#[cfg(feature = "closed-pool-recovery")]
pub use orchard_recovery::wallet::OrchardRecoveryWitness;
#[cfg(feature = "closed-pool-verification")]
pub use sapling_recovery::wallet::SaplingRecoveryKey;
#[cfg(feature = "closed-pool-recovery")]
pub use sapling_recovery::wallet::SaplingRecoveryWitness;
