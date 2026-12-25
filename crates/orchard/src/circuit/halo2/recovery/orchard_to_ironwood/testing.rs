//! Deterministic witnesses for the tests and the benchmark.

use alloc::string::String;
use core::fmt;

use crate::backend::ff::PrimeField;
use crate::backend::group::GroupEncoding;
use crate::backend::halo2_proofs::circuit::Value;
use crate::backend::pasta_curves::pallas;
use crate::{
    Note, NoteVersion,
    builder::testing::arb_spendable_note,
    constants::fixed_bases::nullifier_k,
    keys::{FullViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, Nullifier},
    note_encryption::{OrchardDomain, OrchardNoteEncryption},
    spec::{extract_p, mod_r_p},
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
use super::{InputNote, Instance, OrchardToIronwood, proof::OrchardRecoveryKey};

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
    let point = nullifier_k::generator() * mod_r_p(note.psi());
    Nullifier::from_bytes(&extract_p(&point).to_repr()).unwrap()
}

/// Spend two Orchard notes with the given values, one under each address scope, from a
/// tree with a third note before them.
pub(super) fn fixture(inputs: [u64; NOTES]) -> (OrchardToIronwood, Instance) {
    fixture_with_leaves(inputs, |_| {})
}

/// A statement as [`fixture`] builds it, from a tree whose leaves `change` has changed after
/// the notes were sent.
pub(super) fn fixture_with_leaves(
    inputs: [u64; NOTES],
    change: impl FnOnce(&mut [StaticLeaf; NOTES + 1]),
) -> (OrchardToIronwood, Instance) {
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
    let circuit = OrchardToIronwood {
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
    circuit: OrchardToIronwood,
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
        let key = OrchardRecoveryKey::from_circuit(&circuit).expect("compile OrchardToIronwood");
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
