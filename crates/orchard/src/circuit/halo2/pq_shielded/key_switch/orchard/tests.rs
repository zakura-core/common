//! Checks of what the key switch adds to the circuit that opens an Orchard note. The tests of
//! the spending key's statement cover the note itself.

use crate::backend::ff::Field;
use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::circuit::{KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor};
use crate::hardware_wallet::{KEY_BYTES, KEY_COMMITMENT_EXTRA_BYTES};
use crate::keys::{FullViewingKey, Scope, SpendingKey};
use crate::note::Nullifier;
use crate::note_encryption::testing::fake_compact_action;
use crate::pq_shielded::stored;
use crate::value::NoteValue;
use rand::{SeedableRng, rngs::StdRng};

use super::super::super::{
    gadget::static_tree::{DEPTH, Pool},
    ironwood_joinsplit::{NULLIFIER_ROW, PRIMARY_COLUMN, key_bytes},
    orchard_recovery::binary,
};
use super::{
    KeySwitchOrchardKey, KeySwitchOrchardWitness, NOTES, OrchardRecoveryPath, OrchardRecoveryTree,
    ROW_LOG,
    proof::WORD_ADDITIONS,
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

/// Whether Hinoki proves the witness, and the proof verifies.
fn proves(key: &KeySwitchOrchardKey, fixture: &Fixture) -> bool {
    let proof = fixture.prove(key);
    proof.is_ok_and(|proof| key.decode_and_verify(&fixture.columns(), &proof.to_bytes()))
}

/// The key is built where the binary circuit builds its own blocks, in a
/// small pool, and every build gives the same key
/// ([`built_in_a_small_pool`]).
#[cfg(feature = "multicore")]
#[test]
fn a_key_whose_circuit_builds_its_own_blocks_is_built() {
    use hinoki::PrebuiltBlocks;

    use super::super::super::ahead::built_in_a_small_pool;

    let key = || KeySwitchOrchardKey::compile_ahead(&PrebuiltBlocks::new(), &[]);
    let digests = built_in_a_small_pool(4, move || key().unwrap().key.key_digest());
    assert!(digests.iter().all(|digest| *digest == digests[0]));
}

/// The list of blocks to build ahead is the list of the blocks that the
/// binary circuit builds, in the order it comes to them, and the key is the
/// same with them built ahead. A list that is not costs time and changes no
/// key. To write it anew, run this with
/// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` set.
#[cfg(feature = "multicore")]
#[test]
fn the_blocks_built_ahead_are_the_blocks_of_the_circuit() {
    use hinoki::PrebuiltBlocks;

    use super::proof::BLOCKS;

    let record = PrebuiltBlocks::recording();
    let alone = KeySwitchOrchardKey::compile_ahead(&record, &[]).unwrap();
    let list = binary::block_list(&record);
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let path = "src/circuit_data/binary_blocks_ironwood_key_switch_orchard";
        std::fs::write(path, &list).expect("write the list of blocks");
    } else {
        assert!(
            list == BLOCKS,
            "the binary circuit builds other blocks than the list names, or in another order: \
             write it anew"
        );
    }
    // Built ahead, each is copied, and none is left to build.
    let ahead = PrebuiltBlocks::recording();
    let key = KeySwitchOrchardKey::compile_ahead(&ahead, &list).unwrap();
    assert_eq!(key.key.key_digest(), alone.key.key_digest());
    assert_eq!(ahead.unused(), 0);
    assert!(ahead.built().is_empty());
}

const PROOF_PATH: &str = "src/circuit_data/circuit_proof_test_case_ironwood_key_switch_orchard.bin";
/// The stored case of the key: its public columns and a proof of them.
const CASE: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_proof_test_case_ironwood_key_switch_orchard.bin"
);

/// The pinned key accepts its stored case. Setting
/// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` proves the case again and writes it.
#[test]
fn the_stored_proof_verifies() {
    let key = KeySwitchOrchardKey::new().unwrap();
    let Some(case) = stored::Case::read(CASE) else {
        let fixture = Fixture::new(FIXTURE_INPUTS);
        let proof = fixture.prove(&key).unwrap().to_bytes();
        let columns = fixture.columns();
        assert!(key.decode_and_verify(&columns, &proof));
        stored::Case::write(PROOF_PATH, &columns, &proof);
        return;
    };
    assert!(key.decode_and_verify(&case.columns, &case.proof));
    let mut changed = case.columns.clone();
    changed[PRIMARY_COLUMN][NULLIFIER_ROW] += Fp::ONE;
    assert!(!key.decode_and_verify(&changed, &case.proof));
}

/// The verifier's run on the stored case, as a Lean fixture, and the key file.
/// `pq_shielded::fingerprints` says where they go.
#[cfg(feature = "recovery-fingerprint")]
#[test]
fn recovery_fingerprint_key_switch_orchard() {
    let key = KeySwitchOrchardKey::new().unwrap();
    let exports = crate::pq_shielded::fingerprints::Exports {
        name: "KeySwitchOrchard",
        stem: "key_switch_orchard",
        pinned: include_bytes!(
            "../../../../../circuit_data/circuit_description_ironwood_key_switch_orchard"
        ),
    };
    let Some(case) = stored::Case::read(CASE) else {
        return;
    };
    exports.accepted(&key.key, &case.columns, &case.proof);
    exports.key_file(&key.key);
}

#[test]
fn a_proof_binds_every_public_input() {
    let fixture = Fixture::new(FIXTURE_INPUTS);
    mock(&fixture).assert_satisfied();
    let key = KeySwitchOrchardKey::new().unwrap();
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
    let (cells, hashes, _) = KeySwitchOrchardKey::bound_cells().unwrap();
    let mut expected = binary::bindings(&cells, &hashes);
    let compiled = binary::compile(&cells, &hashes, WORD_ADDITIONS).unwrap();
    let mut bound: alloc::vec::Vec<_> = compiled.bindings().collect();
    expected.sort_unstable();
    bound.sort_unstable();
    assert!(!bound.is_empty());
    assert_eq!(bound, expected);
}

#[test]
fn the_keys_of_the_notes_open_the_commitment() {
    let key = KeySwitchOrchardKey::new().unwrap();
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

/// A path still computes the public anchor from a changed leaf, so only the binary relation
/// can tell that the leaf is not the note's. It must do so for every input.
#[test]
fn every_input_with_a_value_needs_its_own_leaf() {
    let key = KeySwitchOrchardKey::new().unwrap();
    for index in (0..NOTES).filter(|&index| FIXTURE_INPUTS[index] != 0) {
        let fixture = Fixture::with_leaves(FIXTURE_INPUTS, |leaves| {
            leaves[index + 1].ciphertext[0] ^= 1;
        });
        let path = fixture.circuit.inputs[index].path.as_ref().unwrap();
        assert_eq!(path.root(Pool::Orchard), Some(fixture.instance.anchor.root));
        assert!(pallas_accepts(&fixture));
        assert!(!proves(&key, &fixture), "input {index}");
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
    // A log line with the path does not say which note of the pool is the wallet's.
    assert_eq!(format!("{path:?}"), "OrchardRecoveryPath { .. }");
    let witness = KeySwitchOrchardWitness::new(fvk, tree.anchor(), &[path], &mut rng);
    assert_eq!(witness.unwrap().value_balance(), 5);

    // The note is a right child, so it has a sibling on its left, and the tree has no
    // place for a note past its last leaf.
    let mut missing = siblings;
    missing[0] = None;
    assert!(OrchardRecoveryPath::new(1, &actions[1], missing).is_none());
    assert!(OrchardRecoveryPath::new(1 << DEPTH, &actions[1], siblings).is_none());
}

mod statement_tests;
