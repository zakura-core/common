//! Deterministic witnesses for the tests and the benchmark.

use alloc::string::String;
use core::fmt;

use crate::backend::group::GroupEncoding;
use crate::backend::halo2_proofs::circuit::Value;
use crate::backend::pasta_curves::pallas;
use crate::{
    Note, NoteVersion,
    builder::testing::arb_spendable_note,
    keys::{FullViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::{OrchardDomain, OrchardNoteEncryption},
    value::{NoteValue, ValueSum},
};
use hinoki::HinokiProof;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_note_encryption::Domain;

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, Pool, StaticLeaf, StaticTree},
    },
    ironwood_join_split::{SIGHASH_BYTES, tree::RecoveryAnchor},
};
use super::{InputNote, Instance, OrchardRecovery, proof::OrchardRecoveryKey};

pub(super) const FIXTURE_INPUTS: [u64; NOTES] = [9, 5];

/// Send `note` as Orchard does, and return what the static tree keeps of it.
fn send(note: Note) -> StaticLeaf {
    let encryption = OrchardNoteEncryption::new(None, note, [0; 512]);
    let ciphertext = encryption.encrypt_note_plaintext();
    StaticLeaf {
        cmx: ExtractedNoteCommitment::from(note.commitment()).to_bytes(),
        rho: Some(note.rho().to_bytes()),
        epk: OrchardDomain::epk_bytes(encryption.epk()).0,
        ciphertext: ciphertext[..CIPHERTEXT_BYTES].try_into().unwrap(),
    }
}

/// What an input with `note` reveals under `fvk`: the nullifier of the note, or
/// `Extract_P([psi] K^Orchard)` if the note has no value.
pub(super) fn revealed(note: &Note, fvk: &FullViewingKey) -> Nullifier {
    if note.value() != NoteValue::ZERO {
        return note.nullifier(fvk);
    }
    Nullifier::from_bytes(&super::wallet::filler_reveals(note)).unwrap()
}

/// Spend two Orchard notes with the given values, one under each address scope, from a
/// tree with a third note before them.
pub(super) fn fixture(inputs: [u64; NOTES]) -> (OrchardRecovery, Instance) {
    fixture_with_leaves(inputs, |_| {})
}

/// A statement as [`fixture`] builds it, from a tree whose leaves `change` has changed after
/// the notes were sent.
pub(super) fn fixture_with_leaves(
    inputs: [u64; NOTES],
    change: impl FnOnce(&mut [StaticLeaf; NOTES + 1]),
) -> (OrchardRecovery, Instance) {
    let (sk, notes, scopes, other) = funded_notes(inputs);
    let fvk = FullViewingKey::from(&sk);
    // The last leaf has no sibling, and the path of the one before it has a sibling on
    // either side.
    let sent = notes.map(send);
    let mut leaves = [send(other), sent[0], sent[1]];
    change(&mut leaves);
    let tree = StaticTree::build(Pool::Orchard, leaves.to_vec()).unwrap();
    let instance = Instance {
        anchor: RecoveryAnchor { root: tree.root() },
        nullifiers: notes.map(|note| revealed(&note, &fvk)),
        sighash: [0x5a; SIGHASH_BYTES],
        orchard_balance: ValueSum::from_raw(inputs.iter().sum::<u64>() as i64),
    };
    let circuit = OrchardRecovery {
        sk: Value::known(sk),
        inputs: core::array::from_fn(|index| InputNote {
            note: Value::known(notes[index]),
            epk: Value::known(pallas::Affine::from_bytes(&sent[index].epk).unwrap()),
            scope: Value::known(scopes[index]),
            path: tree.path(index as u32 + 1),
        }),
    };
    (circuit, instance)
}

/// A two-input spend from Orchard and its compiled key.
pub struct OrchardRecoveryBenchmarkFixture {
    circuit: OrchardRecovery,
    instance: Instance,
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
        let (circuit, instance) = fixture(FIXTURE_INPUTS);
        let key = OrchardRecoveryKey::from_circuit(&circuit).expect("compile OrchardRecovery");
        Self {
            circuit,
            instance,
            key,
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
        self.key.prove(&self.circuit, &self.instance)
    }

    /// Decode a proof and verify it against the public inputs.
    pub fn decode_and_verify(&self, bytes: &[u8]) -> bool {
        self.key
            .decode_and_verify(&self.instance.to_halo2_instance(), bytes)
    }
}

fn funded_notes(inputs: [u64; NOTES]) -> (SpendingKey, [Note; NOTES], [Scope; NOTES], Note) {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let mut note = |amount, version| -> (SpendingKey, Note) {
        let (sk, note, _, _) = arb_spendable_note(NoteValue::from_raw(amount), version)
            .new_tree(&mut runner)
            .unwrap()
            .current();
        (sk, note)
    };
    let (sk, first) = note(inputs[0], NoteVersion::V2);
    let (_, second) = note(inputs[1], NoteVersion::V2);
    let (_, other) = note(1, NoteVersion::V2);
    let fvk = FullViewingKey::from(&sk);
    let scopes = [Scope::External, Scope::Internal];
    let notes: [Note; NOTES] = core::array::from_fn(|index| {
        let note = [first, second][index];
        Note::from_parts(
            fvk.address(note.recipient().diversifier(), scopes[index]),
            note.value(),
            note.rho(),
            *note.rseed(),
            NoteVersion::V2,
        )
        .unwrap()
    });

    (sk, notes, scopes, other)
}

/// What a wallet passes to recover the notes of [`funded_notes`] with the given values:
/// their spending key, the root of their tree, and each note under its scope with its leaf
/// and its path.
#[cfg(test)]
fn wallet_inputs(
    values: [u64; NOTES],
) -> (
    SpendingKey,
    [u8; 32],
    [(Note, Scope, crate::circuit::ClosedPoolPath); NOTES],
) {
    let (sk, notes, scopes, _) = funded_notes(values);
    let tree = StaticTree::build(Pool::Orchard, notes.map(send).to_vec()).unwrap();
    let inputs = core::array::from_fn(|i| {
        let path = tree.path(i as u32).unwrap();
        (
            notes[i],
            scopes[i],
            crate::circuit::ClosedPoolPath {
                position: path.position,
                siblings: path.siblings,
                epk: path.leaf.epk,
                ciphertext: path.leaf.ciphertext,
            },
        )
    });
    (sk, tree.root(), inputs)
}

#[test]
fn wallet_refuses_notes_it_cannot_recover() {
    use super::super::gadget::static_tree::DEPTH;
    use crate::circuit::OrchardRecoveryWitness;
    let (sk, root, inputs) = wallet_inputs(FIXTURE_INPUTS);
    let prepared = |sk, root, inputs| OrchardRecoveryWitness::new(sk, root, inputs).is_some();
    assert!(prepared(sk, root, inputs));

    // A spending key that the notes were not sent to.
    let stranger = SpendingKey::from_bytes([7; 32]).unwrap();
    assert!(!prepared(stranger, root, inputs));
    // A root that the paths do not lead to.
    let mut other = root;
    other[0] ^= 1;
    assert!(!prepared(sk, other, inputs));

    let [first, second] = inputs;
    // The same note twice.
    assert!(!prepared(sk, root, [first, first]));
    // A note under the other scope of its account.
    let (note, _, path) = first;
    assert!(!prepared(sk, root, [(note, Scope::Internal, path), second]));
    // A position past the last leaf that the tree can hold.
    let (note, scope, mut path) = first;
    path.position = 1 << DEPTH;
    assert!(!prepared(sk, root, [(note, scope, path), second]));
    // A stored note without value. Only the filler that the wallet makes for a single
    // funded note has none.
    let (sk, root, inputs) = wallet_inputs([FIXTURE_INPUTS[0], 0]);
    assert!(!prepared(sk, root, inputs));
}

#[test]
fn wallet_recovers_a_single_funded_note() {
    use crate::circuit::{OrchardRecoveryKey, OrchardRecoveryWitness};
    use rand::{SeedableRng, rngs::StdRng};
    let (sk, root, [input, _]) = wallet_inputs(FIXTURE_INPUTS);
    let mut rng = StdRng::seed_from_u64(1);
    let witness = OrchardRecoveryWitness::single(sk, root, input, &mut rng).unwrap();
    let effects = witness.effects();
    let nullifier = input.0.nullifier(&FullViewingKey::from(&sk)).to_bytes();
    assert_eq!(effects.balance, FIXTURE_INPUTS[0] as i64);
    assert_eq!(effects.nullifiers[0], nullifier);

    let key = OrchardRecoveryKey::compile().unwrap();
    let proof = key.prove(&witness, [7; 32]).unwrap();
    assert!(key.verify(effects, [7; 32], &proof));
    assert!(!key.verify(effects, [8; 32], &proof));
    // The filler adds nothing to the withdrawal, and what it reveals is bound too.
    let mut changed = effects;
    changed.balance += 1;
    assert!(!key.verify(changed, [7; 32], &proof));

    // Another witness for the same note has another filler, so the two transfers do not
    // publish the same value in its place.
    let again = OrchardRecoveryWitness::single(sk, root, input, &mut rng).unwrap();
    assert_eq!(again.effects().nullifiers[0], nullifier);
    assert_ne!(again.effects().nullifiers[1], effects.nullifiers[1]);
    assert!(!key.verify(again.effects(), [7; 32], &proof));

    // The funded note is checked as each of two is.
    let mut other = root;
    other[0] ^= 1;
    assert!(OrchardRecoveryWitness::single(sk, other, input, &mut rng).is_none());
    let (sk, root, [_, empty]) = wallet_inputs([FIXTURE_INPUTS[0], 0]);
    assert!(OrchardRecoveryWitness::single(sk, root, empty, &mut rng).is_none());
}

#[test]
fn wallet_proof_binds_funded_notes_and_transaction() {
    use crate::circuit::{OrchardRecoveryKey, OrchardRecoveryWitness};
    let (sk, root, inputs) = wallet_inputs(FIXTURE_INPUTS);
    let witness = OrchardRecoveryWitness::new(sk, root, inputs).unwrap();
    let effects = witness.effects();
    assert_eq!(effects.balance, 14);
    let key = OrchardRecoveryKey::compile().unwrap();
    let proof = key.prove(&witness, [7; 32]).unwrap();
    assert!(key.verify(effects, [7; 32], &proof));
    assert!(!key.verify(effects, [8; 32], &proof));
    let mut changed = effects;
    changed.root[0] ^= 1;
    assert!(!key.verify(changed, [7; 32], &proof));
    changed = effects;
    changed.nullifiers[1] = effects.nullifiers[0];
    assert!(!key.verify(changed, [7; 32], &proof));
}
