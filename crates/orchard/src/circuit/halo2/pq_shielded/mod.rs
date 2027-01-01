//! PQ shielded proofs for payments, key switches and withdrawals.

#[cfg(all(feature = "pq-shielded-proofs", feature = "multicore"))]
mod ahead;
#[cfg(any(feature = "pq-shielded-proofs", feature = "key-switch-device"))]
mod gadget;
#[cfg(feature = "pq-shielded-proofs")]
mod ironwood_joinsplit;
pub(super) mod key_switch;
// The key switch proves Orchard notes with this statement's circuit.
#[cfg(all(test, feature = "recovery-fingerprint"))]
mod fingerprint;
#[cfg(feature = "pq-shielded-proofs")]
#[cfg_attr(not(feature = "closed-pool-verification"), allow(dead_code))]
mod orchard_recovery;
#[cfg(feature = "pq-shielded-proofs")]
mod retry;
#[cfg(feature = "closed-pool-verification")]
mod sapling_withdrawal;
#[cfg(all(test, feature = "pq-shielded-proofs"))]
mod stored;
#[cfg(all(test, feature = "pq-shielded-proofs", feature = "test-rigidity"))]
mod testing;

#[cfg(feature = "pq-shielded-proofs")]
pub use hinoki::{ProveError, PublicAbort};
#[cfg(feature = "pq-shielded-proofs")]
pub use retry::{ProveRetryError, prove_with_retries};

#[cfg(feature = "recovery-circuit")]
pub use ironwood_joinsplit::RecoveryBenchmarkFixture;
#[cfg(feature = "pq-shielded-proofs")]
pub use ironwood_joinsplit::{
    BonsaiAuthorization, BonsaiJoinSplitKey, BonsaiJoinSplitVerifier,
    Instance as JoinSplitInstance, JoinSplitWitness, LegacyLeaf, MissingLeftSibling,
    RecoveryAnchor, RecoveryPath, RecoveryTree,
};
#[cfg(feature = "pq-shielded-proofs")]
pub use key_switch::authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
#[cfg(feature = "pq-shielded-proofs")]
pub use key_switch::orchard::{
    Instance as KeySwitchOrchardInstance, KeySwitchOrchardKey, KeySwitchOrchardWitness,
    OrchardRecoveryPath, OrchardRecoveryTree,
};
#[cfg(feature = "pq-shielded-proofs")]
pub use key_switch::validity::KeySwitchValidityKey;
#[cfg(feature = "recovery-circuit")]
pub use orchard_recovery::OrchardRecoveryBenchmarkFixture;
#[cfg(feature = "recovery-circuit")]
pub use sapling_withdrawal::SaplingRecoveryBenchmarkFixture;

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
pub use sapling_withdrawal::wallet::SaplingRecoveryKey;
#[cfg(feature = "closed-pool-recovery")]
pub use sapling_withdrawal::wallet::SaplingRecoveryWitness;

#[cfg(feature = "hinoki-trace")]
pub use ironwood_joinsplit::trace_js;
