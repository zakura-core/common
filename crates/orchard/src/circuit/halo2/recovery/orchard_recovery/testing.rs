//! Deterministic witnesses for the tests and the benchmark.

use alloc::{string::String, vec::Vec};
use core::fmt;

use crate::backend::group::GroupEncoding;
use crate::backend::halo2_proofs::circuit::Value;
use crate::backend::pasta_curves::{Fp, pallas};
use crate::{
    Note, NoteVersion,
    hardware_wallet::{KEY_COMMITMENT_EXTRA_BYTES, OrchardRecoveryNotes},
    keys::{Diversifier, FullViewingKey, Scope, SpendingKey},
    note::{Nullifier, Rho},
    value::{NoteValue, ValueSum},
};
use hinoki::HinokiProof;
use rand::{SeedableRng, rngs::StdRng};

use super::super::{
    gadget::static_tree::{Pool, StaticLeaf, StaticTree},
    ironwood_join_split::{SIGHASH_BYTES, tree::RecoveryAnchor},
};
use super::{
    InputNote, Instance, KEY_BYTES, KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor,
    NOTES, OrchardRecovery, OrchardRecoveryKey, witness::sent,
};

/// The values of the inputs, of which the last has none.
pub(super) const FIXTURE_INPUTS: [u64; NOTES] = [9, 5, 3, 1, 4, 1, 5, 2, 6, 0];

/// A statement and what it takes to prove it.
pub(super) struct Fixture {
    pub(super) fvk: FullViewingKey,
    pub(super) circuit: OrchardRecovery,
    pub(super) instance: Instance,
    pub(super) commitment: KeyCommitment,
}

impl Fixture {
    /// Spends Orchard notes with the given values, under each address scope in turn, from a
    /// tree with another note before them.
    pub(super) fn new(values: [u64; NOTES]) -> Self {
        Self::with_leaves(values, |_| {})
    }

    /// A statement as [`Self::new`] builds it, from a tree whose leaves `change` has changed
    /// after the notes were sent.
    pub(super) fn with_leaves(
        values: [u64; NOTES],
        change: impl FnOnce(&mut [StaticLeaf]),
    ) -> Self {
        let mut rng = StdRng::seed_from_u64(1);
        let fvk = FullViewingKey::from(&SpendingKey::random(&mut rng));
        let scopes: [_; NOTES] =
            core::array::from_fn(|index| [Scope::External, Scope::Internal][index % 2]);
        let mut note = |value, scope| {
            let recipient = fvk.address(Diversifier::from_bytes([1; 11]), scope);
            let rho = Rho::from_nf_old(Nullifier::dummy(&mut rng));
            let value = NoteValue::from_raw(value);
            Note::new(recipient, value, rho, NoteVersion::V2, &mut rng)
        };
        let other = note(1, Scope::External);
        let notes: [Note; NOTES] = core::array::from_fn(|index| note(values[index], scopes[index]));

        let mut leaves = vec![sent(other)];
        leaves.extend(notes.map(sent));
        let epks: [_; NOTES] = core::array::from_fn(|index| leaves[index + 1].epk);
        change(&mut leaves);
        let tree = StaticTree::build(Pool::Orchard, leaves).unwrap();

        let revealed = OrchardRecoveryNotes::new(&fvk, notes).unwrap();
        let extra = KeyCommitmentExtra::from_bytes([3; KEY_COMMITMENT_EXTRA_BYTES]);
        let trapdoor = KeyCommitmentTrapdoor::from_bytes([4; KEY_BYTES]);
        let inputs = core::array::from_fn(|index| InputNote {
            note: Value::known(notes[index]),
            epk: Value::known(pallas::Affine::from_bytes(&epks[index]).unwrap()),
            scope: Value::known(scopes[index]),
            path: tree.path(index as u32 + 1),
        });
        Self {
            circuit: OrchardRecovery::new(&fvk, &extra, &trapdoor, inputs),
            instance: Instance {
                anchor: RecoveryAnchor { root: tree.root() },
                nullifiers: revealed.nullifiers(),
                sighash: [0x5a; SIGHASH_BYTES],
                orchard_balance: ValueSum::from_raw(revealed.value_balance()),
            },
            commitment: KeyCommitment::derive(&fvk, &extra, &trapdoor),
            fvk,
        }
    }

    /// The public columns.
    pub(super) fn columns(&self) -> Vec<Vec<Fp>> {
        self.instance.columns(&self.commitment)
    }

    /// Prove the statement with its own witness for the binary relation.
    pub(super) fn prove(&self, key: &OrchardRecoveryKey) -> Result<HinokiProof, String> {
        let bits = key.witness_bits(&self.circuit)?;
        key.prove_circuit(&self.circuit, &self.columns(), &bits)
    }
}

/// A spend of Orchard notes in a key switch and its compiled key.
pub struct OrchardRecoveryBenchmarkFixture {
    fixture: Fixture,
    key: OrchardRecoveryKey,
}

impl fmt::Debug for OrchardRecoveryBenchmarkFixture {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OrchardRecoveryBenchmarkFixture")
            .finish_non_exhaustive()
    }
}

impl OrchardRecoveryBenchmarkFixture {
    /// Prepare the compiled key and the witness.
    pub fn build() -> Self {
        Self {
            fixture: Fixture::new(FIXTURE_INPUTS),
            key: OrchardRecoveryKey::new().expect("compile OrchardRecovery"),
        }
    }

    /// Arithmetic opening columns and total columns in the commitment grid.
    pub fn opening_columns(&self) -> (usize, usize) {
        self.key.key.opening_columns()
    }

    /// Size of the masked commitment domain in packed words.
    pub fn packed_words(&self) -> usize {
        self.key.key.packed_words()
    }

    /// Synthesize the witness and generate a proof.
    pub fn prove(&self) -> Result<HinokiProof, String> {
        self.fixture.prove(&self.key)
    }

    /// Decode a proof and verify it against the public inputs.
    pub fn decode_and_verify(&self, bytes: &[u8]) -> bool {
        self.key.decode_and_verify(&self.fixture.columns(), bytes)
    }
}
