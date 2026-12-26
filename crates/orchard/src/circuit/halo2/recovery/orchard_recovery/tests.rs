//! Checks of the OrchardRecovery circuit and of its proof.

use crate::backend::ff::Field;
#[cfg(feature = "test-rigidity")]
use crate::backend::halo2_gadgets::utilities::hinoki::rigidity;
#[cfg(feature = "test-rigidity")]
use crate::backend::halo2_proofs::dev::VerifyFailure;
use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::circuit::{KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor};
use crate::hardware_wallet::{KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES};
use crate::keys::{FullViewingKey, Scope, SpendingKey};
use crate::note::{ExtractedNoteCommitment, Nullifier};
use crate::note_encryption::testing::fake_compact_action;
use crate::value::{NoteValue, ValueSum};
use crate::{Note, NoteVersion};
use rand::{SeedableRng, rngs::StdRng};

use super::super::{
    gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, StaticLeaf},
    ironwood_join_split::{
        NULLIFIER_ROW, PRIMARY_COLUMN, key_bytes, proof::preimages::known, tree::DIGEST_BYTES,
    },
    key_switch::hardware_wallet::revealed_nullifier,
};
#[cfg(feature = "test-rigidity")]
use super::ZERO_GATE;
use super::{
    FIELDS, NOTES, OrchardRecoveryKey, OrchardRecoveryPath, OrchardRecoveryTree,
    OrchardRecoveryWitness, ROW_LOG,
    binary::CANONICAL_BITS,
    testing::{FIXTURE_INPUTS, Fixture},
};

/// Run the Pallas relation, which does not check any hash of an input or of the keys.
fn mock(fixture: &Fixture) -> MockProver<Fp> {
    MockProver::run(ROW_LOG, &fixture.circuit, fixture.columns()).unwrap()
}

/// Whether the Pallas relation accepts the witness.
fn pallas_accepts(fixture: &Fixture) -> bool {
    mock(fixture).verify().is_ok()
}

/// The values of a fixture whose first inputs have `values` and the others none.
fn values(first: &[u64]) -> [u64; NOTES] {
    core::array::from_fn(|index| first.get(index).copied().unwrap_or(0))
}

/// `note` with a value of zero in place of its own.
fn without_value(note: &Note) -> Note {
    Note::from_parts(
        note.recipient(),
        NoteValue::ZERO,
        note.rho(),
        *note.rseed(),
        NoteVersion::V2,
    )
    .unwrap()
}

/// Whether Hinoki proves the witness, and the proof verifies.
fn proves(key: &OrchardRecoveryKey, fixture: &Fixture) -> bool {
    let proof = fixture.prove(key);
    proof.is_ok_and(|proof| key.decode_and_verify(&fixture.columns(), &proof.to_bytes()))
}

#[test]
fn a_proof_binds_every_public_input() {
    let fixture = Fixture::new(FIXTURE_INPUTS);
    mock(&fixture).assert_satisfied();
    let key = OrchardRecoveryKey::new().unwrap();
    let proof = fixture.prove(&key).unwrap().to_bytes();
    let public = fixture.columns();
    assert!(key.decode_and_verify(&public, &proof));
    assert!(!key.decode_and_verify(&public, &proof[..proof.len() - 1]));

    for (column, rows) in public.iter().enumerate() {
        for row in 0..rows.len() {
            let mut changed = public.clone();
            changed[column][row] += Fp::ONE;
            assert!(
                !key.decode_and_verify(&changed, &proof),
                "column {column}, row {row}"
            );
        }
    }
    let mut repeated = public;
    repeated[PRIMARY_COLUMN][NULLIFIER_ROW + 1] = repeated[PRIMARY_COLUMN][NULLIFIER_ROW];
    assert!(!key.decode_and_verify(&repeated, &proof));
}

// `new` compiles the field circuit early for these bindings. If the
// binary circuit bound others, that work would be done twice.
#[test]
fn the_binary_circuit_binds_the_cells_named_in_advance() {
    let (cells, hashes, _) =
        OrchardRecoveryKey::bound_cells(&super::OrchardRecovery::unknown()).unwrap();
    let mut expected = super::binary::bindings(&cells, &hashes);
    let compiled = super::binary::compile(&cells, &hashes).unwrap();
    let mut bound: alloc::vec::Vec<_> = compiled.bindings().collect();
    expected.sort_unstable();
    bound.sort_unstable();
    assert!(!bound.is_empty());
    assert_eq!(bound, expected);
}

#[test]
fn the_keys_of_the_notes_open_the_commitment() {
    let key = OrchardRecoveryKey::new().unwrap();
    let stranger = FullViewingKey::from(&SpendingKey::from_bytes([7; 32]).unwrap());
    let extra = KeyCommitmentExtra::from_bytes([3; KEY_COMMITMENT_EXTRA_BYTES]);
    let trapdoor = KeyCommitmentTrapdoor::from_bytes([4; KEY_BYTES]);

    // The commitment is another wallet's, first with this wallet's keys as the witness and
    // then with those of the other wallet, which the notes are not under.
    let mut fixture = Fixture::new(FIXTURE_INPUTS);
    fixture.commitment = KeyCommitment::derive(&stranger, &extra, &trapdoor);
    assert!(!proves(&key, &fixture));
    fixture.circuit.keys = Value::known(key_bytes(&stranger));
    assert!(!pallas_accepts(&fixture));
    assert!(!proves(&key, &fixture));

    // The commitment is this wallet's in another key switch.
    let mut fixture = Fixture::new(FIXTURE_INPUTS);
    let other = KeyCommitmentExtra::from_bytes([5; KEY_COMMITMENT_EXTRA_BYTES]);
    fixture.commitment = KeyCommitment::derive(&fixture.fvk, &other, &trapdoor);
    assert!(!proves(&key, &fixture));
}

#[test]
fn the_balance_is_the_total_of_the_inputs() {
    let mut fixture = Fixture::new(FIXTURE_INPUTS);
    let key = OrchardRecoveryKey::new().unwrap();
    let total = FIXTURE_INPUTS.iter().sum::<u64>() as i64;
    for (balance, accepted) in [(total, true), (total + 1, false), (total - 1, false)] {
        fixture.instance.orchard_balance = ValueSum::from_raw(balance);
        assert_eq!(proves(&key, &fixture), accepted, "{balance}");
    }
}

#[test]
fn only_a_zero_value_input_can_omit_membership() {
    let key = OrchardRecoveryKey::new().unwrap();
    for (second, accepted) in [(0, true), (1, false)] {
        let mut fixture = Fixture::new(values(&[9, second]));
        fixture.circuit.inputs[1].path.as_mut().unwrap().position ^= 1 << 1;
        assert_eq!(proves(&key, &fixture), accepted, "{second}");
    }
}

#[test]
fn only_an_input_with_a_value_reveals_its_nullifier() {
    let mut fixture = Fixture::new(values(&[9]));
    assert!(pallas_accepts(&fixture));
    let [first, second] = [0, 1].map(|index| known(fixture.circuit.inputs[index].note).unwrap());
    // What the first note would reveal without its value, and the nullifier of the second.
    let claims = [
        revealed_nullifier(&without_value(&first), &fixture.fvk),
        second.nullifier(&fixture.fvk),
    ];
    for (index, claim) in claims.into_iter().enumerate() {
        let honest = core::mem::replace(&mut fixture.instance.nullifiers[index], claim);
        assert!(!pallas_accepts(&fixture), "input {index}");
        fixture.instance.nullifiers[index] = honest;
    }
}

/// A prover who lies about whether an input has a value, and follows the rules from there,
/// reveals what an input of the other kind would. Only the gate of the bit refuses that.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_bit_of_an_input_without_a_value_follows_its_value() {
    // The inverse of one is one. A lie flips its lowest bit, and a zero inverse sets the
    // bit of the first input. A lie about the bit of the second clears it.
    let mut fixture = Fixture::new(values(&[1]));
    let [first, second] = [0, 1].map(|index| known(fixture.circuit.inputs[index].note).unwrap());
    let claims = [
        revealed_nullifier(&without_value(&first), &fixture.fvk),
        second.nullifier(&fixture.fvk),
    ];
    let lies = ["inverse of a value", "no value"].into_iter().zip(claims);
    for (index, (site, claim)) in lies.enumerate() {
        let honest = core::mem::replace(&mut fixture.instance.nullifiers[index], claim);
        let run = || mock(&fixture);
        let (_, sites) = rigidity::sites(run);
        let mut named = sites.iter().enumerate().filter(|(_, name)| *name == site);
        let (assignment, _) = named.nth(index).unwrap();
        let (prover, lie) = rigidity::lie(assignment, run);
        assert!(lie.is_some());
        let failures = prover.verify().unwrap_err();
        let only_the_gate = failures.iter().all(|failure| {
            matches!(failure, VerifyFailure::ConstraintNotSatisfied { constraint, .. }
                if alloc::format!("{constraint}").contains(ZERO_GATE))
        });
        assert!(only_the_gate, "input {index}: {failures:?}");
        fixture.instance.nullifiers[index] = honest;
    }
}

/// The fixture's own notes are at the lowest positions, so their paths turn right only at the
/// lowest levels.
#[test]
fn a_path_turns_either_way_at_every_level() {
    // The other inputs have no value, so only the first one needs a path to the anchor.
    let mut fixture = Fixture::new(values(&[9]));
    let key = OrchardRecoveryKey::new().unwrap();
    let path = fixture.circuit.inputs[0].path.as_mut().unwrap();
    let levels = path.siblings.len();
    for (sibling, byte) in path.siblings.iter_mut().zip(0u8..) {
        *sibling = Some([byte; DIGEST_BYTES]);
    }
    let every_other = |first: usize| {
        let turns = (first..levels).step_by(2);
        turns.fold(0u32, |position, level| position | 1 << level)
    };
    for position in [every_other(0), every_other(1)] {
        let path = fixture.circuit.inputs[0].path.as_mut().unwrap();
        path.position = position;
        fixture.instance.anchor.root = path.root(Pool::Orchard).unwrap();
        assert!(proves(&key, &fixture), "{position:#x}");

        // The anchor does not allow another turn at the top.
        let path = fixture.circuit.inputs[0].path.as_mut().unwrap();
        path.position ^= 1 << (levels - 1);
        assert!(!proves(&key, &fixture), "{position:#x}");
    }
}

/// The witness has a bit for whether each node of a path has a sibling. It must not let a
/// right child drop out of the hash of its parent.
#[test]
fn a_path_cannot_lie_about_a_sibling() {
    let fixture = Fixture::new(values(&[9]));
    let key = OrchardRecoveryKey::new().unwrap();
    let path = fixture.circuit.inputs[0].path.as_ref().unwrap();
    assert_eq!(path.position, 1);
    assert!(path.siblings[3].is_some() && path.siblings[4].is_none());
    let honest = key.witness_bits(&fixture.circuit).unwrap();
    let levels = FIELDS * CANONICAL_BITS + (CIPHERTEXT_BYTES - 1) * 8 + path.siblings.len();
    let has_sibling = |level| levels + level * (1 + DIGEST_BYTES * 8);
    for (bit, accepted) in [
        // The leaf is a right child, which has a sibling whatever this bit says.
        (has_sibling(0), true),
        // Its parent is a left child with a sibling.
        (has_sibling(1), false),
        // The node over all nine leaves has none, and the bits of the missing sibling have
        // no effect.
        (has_sibling(4), false),
        (has_sibling(4) + 1, true),
    ] {
        let mut bits = honest.clone();
        bits[bit] ^= true;
        let proof = key.prove_circuit(&fixture.circuit, &fixture.columns(), &bits);
        let proved =
            proof.is_ok_and(|proof| key.decode_and_verify(&fixture.columns(), &proof.to_bytes()));
        assert_eq!(proved, accepted, "bit {}", bit - levels);
    }
}

#[test]
fn a_leaf_must_hold_the_commitment_the_rho_and_the_ciphertext_of_its_note() {
    let changes: [fn(&mut [StaticLeaf]); 4] = [
        |leaves| leaves[1].cmx = leaves[2].cmx,
        |leaves| leaves[1].rho = leaves[2].rho,
        |leaves| leaves[1].epk = leaves[2].epk,
        |leaves| leaves[1].ciphertext[0] ^= 1,
    ];
    let key = OrchardRecoveryKey::new().unwrap();
    for (index, change) in changes.into_iter().enumerate() {
        // The path still computes the public anchor from the changed leaf, so only the
        // binary relation can tell that the leaf is not the note's.
        let fixture = Fixture::with_leaves(FIXTURE_INPUTS, change);
        let path = fixture.circuit.inputs[0].path.as_ref().unwrap();
        assert_eq!(path.root(Pool::Orchard), Some(fixture.instance.anchor.root));
        assert!(pallas_accepts(&fixture));
        assert!(!proves(&key, &fixture), "change {index}");
    }
}

#[test]
fn a_commitment_cannot_open_to_another_value_than_its_ciphertext() {
    let sent = Fixture::new(FIXTURE_INPUTS);
    let note = known(sent.circuit.inputs[0].note).unwrap();
    let total = FIXTURE_INPUTS.iter().sum::<u64>();
    let key = OrchardRecoveryKey::new().unwrap();
    // One who can find discrete logarithms could open the commitment of the first leaf to a
    // larger value than its ciphertext holds. The true value shows that nothing else fails.
    for (value, accepted) in [(FIXTURE_INPUTS[0], true), (1_000, false)] {
        let claimed = Note::from_parts(
            note.recipient(),
            NoteValue::from_raw(value),
            note.rho(),
            *note.rseed(),
            NoteVersion::V2,
        )
        .unwrap();
        let mut fixture = Fixture::with_leaves(FIXTURE_INPUTS, |leaves| {
            leaves[1].cmx = ExtractedNoteCommitment::from(claimed.commitment()).to_bytes();
        });
        fixture.circuit.inputs[0].note = Value::known(claimed);
        fixture.instance.nullifiers[0] = claimed.nullifier(&fixture.fvk);
        let balance = total - FIXTURE_INPUTS[0] + value;
        fixture.instance.orchard_balance = ValueSum::from_raw(balance as i64);
        assert!(pallas_accepts(&fixture));

        // Decrypt the true note in the binary relation, and keep the claimed fields that
        // both relations share. The path computes the public anchor for either value.
        let mut bits = key.witness_bits(&fixture.circuit).unwrap();
        let true_bits = key.witness_bits(&sent.circuit).unwrap();
        let shared = FIELDS * CANONICAL_BITS;
        let plaintext = shared..shared + (CIPHERTEXT_BYTES - 1) * 8;
        bits[plaintext.clone()].copy_from_slice(&true_bits[plaintext]);
        let proof = key.prove_circuit(&fixture.circuit, &fixture.columns(), &bits);
        let proved =
            proof.is_ok_and(|proof| key.decode_and_verify(&fixture.columns(), &proof.to_bytes()));
        assert_eq!(proved, accepted, "value {value}");
    }
}

/// A wallet that gets the siblings of its note from a server has the path that the tree gives.
#[test]
fn a_path_from_its_siblings_is_the_one_of_the_tree() {
    let mut rng = StdRng::seed_from_u64(1);
    let fvk = FullViewingKey::from(&SpendingKey::random(&mut rng));
    // The wallet's note is change, and the second of the pool's three.
    let address = fvk.address_at(0u32, Scope::Internal);
    let actions: [_; 3] = core::array::from_fn(|_| {
        let nullifier = Nullifier::dummy(&mut rng);
        fake_compact_action(&mut rng, nullifier, address, NoteValue::from_raw(5), None).0
    });
    let tree = OrchardRecoveryTree::build(&actions).unwrap();
    let siblings = tree.path(1).unwrap().0.siblings;
    let path = OrchardRecoveryPath::new(1, &actions[1], siblings).unwrap();
    assert_eq!(path.root(), tree.anchor());
    let witness = OrchardRecoveryWitness::new(fvk, tree.anchor(), &[path], &mut rng);
    assert_eq!(witness.unwrap().value_balance(), 5);

    // The note is a right child, so it has a sibling on its left, and the tree has no
    // place for a note past its last leaf.
    let mut missing = siblings;
    missing[0] = None;
    assert!(OrchardRecoveryPath::new(1, &actions[1], missing).is_none());
    assert!(OrchardRecoveryPath::new(1 << DEPTH, &actions[1], siblings).is_none());
}

#[test]
fn rejects_the_wrong_scope() {
    let mut fixture = Fixture::new(FIXTURE_INPUTS);
    fixture.circuit.inputs[1].scope = Value::known(Scope::External);
    assert!(!pallas_accepts(&fixture));
}
