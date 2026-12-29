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
use crate::value::NoteValue;
use rand::{SeedableRng, rngs::StdRng};

use super::super::super::{
    gadget::static_tree::{DEPTH, Pool},
    ironwood_joinsplit::{NULLIFIER_ROW, PRIMARY_COLUMN, key_bytes, proof::instance_refs},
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

/// A wallet hears about a note that it cannot spend before it makes a proof.
#[test]
fn a_witness_takes_only_notes_that_the_proof_can_spend() {
    let mut rng = StdRng::seed_from_u64(2);
    let [fvk, stranger] = [(); 2].map(|()| FullViewingKey::from(&SpendingKey::random(&mut rng)));
    let mut action = |owner: &FullViewingKey| {
        let nullifier = Nullifier::dummy(&mut rng);
        let address = owner.address_at(0u32, Scope::External);
        fake_compact_action(&mut rng, nullifier, address, NoteValue::from_raw(5), None).0
    };
    let mut actions: [_; NOTES + 2] = core::array::from_fn(|_| action(&fvk));
    actions[NOTES + 1] = action(&stranger);
    let tree = OrchardRecoveryTree::build(&actions).unwrap();
    let elsewhere = OrchardRecoveryTree::build(&actions[..1]).unwrap();
    let paths: [_; NOTES + 2] = core::array::from_fn(|index| tree.path(index as u32).unwrap());

    let mut rng = StdRng::seed_from_u64(3);
    let mut witness = |anchor, paths: &[OrchardRecoveryPath]| {
        KeySwitchOrchardWitness::new(fvk.clone(), anchor, paths, &mut rng)
            .map(|witness| witness.value_balance())
    };
    assert_eq!(
        witness(tree.anchor(), &paths[..NOTES]),
        Ok(5 * NOTES as i64)
    );
    assert_eq!(witness(tree.anchor(), &[]), Ok(0));
    for (anchor, paths, error) in [
        (
            elsewhere.anchor(),
            &paths[..1],
            "a path does not lead to the anchor",
        ),
        (
            tree.anchor(),
            &paths[NOTES + 1..],
            "a note is not for this viewing key",
        ),
        (
            tree.anchor(),
            &paths[..=NOTES],
            "more notes than one proof spends",
        ),
    ] {
        assert_eq!(witness(anchor, paths), Err(error.into()));
    }
}

/// Something to change in an honest spend, by the index of an input.
#[cfg(feature = "test-rigidity")]
#[derive(Clone, Copy, Debug)]
enum Edit {
    Nothing,
    /// The input says that its address is under the other viewing key of the wallet.
    Scope(usize),
    /// The note was sent with another ephemeral key.
    EphemeralKey(usize),
    /// The input and the next one have each other's places in the tree. Neither has a value
    /// if the flag is set.
    Paths(usize, bool),
    /// One sibling on the path differs.
    Sibling(usize, usize),
    /// A public input is one more than it should be: an anchor limb, what an input reveals,
    /// the balance or a word of the commitment.
    Public(usize, usize),
}

/// The constraints take a spend of any number of notes, and refuse it if one thing in it is
/// false. An input without a value needs no path.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_constraints_take_a_spend_exactly_if_it_is_true() {
    use super::super::super::statements::{agree, arb_closed_value, on_random_claims};
    use crate::backend::{group::CurveAffine, pasta_curves::pallas};
    use proptest::{array::uniform10, prelude::*};

    let key = KeySwitchOrchardKey::new().unwrap();
    let input = || 0..NOTES;
    let edits = [
        Just(Edit::Nothing).boxed(),
        input().prop_map(Edit::Scope).boxed(),
        input().prop_map(Edit::EphemeralKey).boxed(),
        (input(), any::<bool>())
            .prop_map(|(i, empty)| Edit::Paths(i, empty))
            .boxed(),
        (input(), 0..DEPTH)
            .prop_map(|(i, level)| Edit::Sibling(i, level))
            .boxed(),
        // The digest of the transaction is bound by the transcript, and no constraint reads it.
        (prop::sample::select(vec![0, 2, 3]), 0..NOTES + 8)
            .prop_map(|(column, row)| Edit::Public(column, row))
            .boxed(),
    ];
    let spends = edits.map(|edit| (uniform10(arb_closed_value()), edit).boxed());
    on_random_claims(6, spends.into(), |(mut values, edit)| {
        match edit {
            Edit::Scope(i) | Edit::EphemeralKey(i) => values[i] = values[i].max(1),
            // Without a value in the spend, any anchor will do.
            Edit::Public(..) => values[0] = values[0].max(1),
            Edit::Paths(i, true) => (values[i], values[(i + 1) % NOTES]) = (0, 0),
            _ => {}
        }
        let mut fixture = Fixture::new(values);
        let mut columns = fixture.columns();
        let inputs = &mut fixture.circuit.inputs;
        let holds = match edit {
            Edit::Nothing => true,
            Edit::Scope(i) => {
                inputs[i].scope = inputs[i].scope.map(|scope| match scope {
                    Scope::External => Scope::Internal,
                    Scope::Internal => Scope::External,
                });
                false
            }
            Edit::EphemeralKey(i) => {
                inputs[i].epk = Value::known(pallas::Affine::generator());
                false
            }
            Edit::Paths(i, _) => {
                let next = (i + 1) % NOTES;
                let mut path = inputs[i].path.take().unwrap();
                let other = inputs[next].path.as_mut().unwrap();
                core::mem::swap(&mut path, other);
                // The Pallas relation takes the root from the leaf in the path, and the binary
                // relation from the note. They differ unless each note keeps its own leaf.
                core::mem::swap(&mut path.leaf, &mut other.leaf);
                inputs[i].path = Some(path);
                values[i] == 0 && values[next] == 0
            }
            Edit::Sibling(i, level) => {
                let path = inputs[i].path.as_mut().unwrap();
                path.siblings[level].get_or_insert_default()[0] ^= 1;
                values[i] == 0
            }
            Edit::Public(column, row) => {
                let rows = columns[column].len();
                columns[column][row % rows] += Fp::ONE;
                false
            }
        };
        let bits = key.witness_bits(&fixture.circuit).unwrap();
        let columns = instance_refs(&columns);
        let verdict = (key.key).check_circuit_with_binary(&fixture.circuit, &columns, &bits);
        let claim = holds.then_some(()).ok_or_else(|| format!("{edit:?}"));
        agree(&verdict, &claim)
    });
}

/// Lies about what the statement assigns. Those that the constraints accept leave the public
/// inputs as they are, or change the commitment to another one to the same keys, so the
/// honest witness says that they are true.
#[cfg(feature = "test-rigidity")]
#[test]
fn accepts_only_lies_that_leave_the_spend_true() {
    use super::super::super::{
        ironwood_joinsplit::tests::claim::prf_expand,
        statements::{Statement, accepting, preimages, unjudged},
    };
    use super::super::statement::commitment_words;

    let key = KeySwitchOrchardKey::new().unwrap();
    let (_, hashes, _) = KeySwitchOrchardKey::bound_cells().unwrap();
    let fixture = Fixture::new(FIXTURE_INPUTS);
    let honest = fixture.columns();
    let statement = Statement {
        key: &key.key,
        row_log: ROW_LOG,
        circuit: &fixture.circuit,
        instance: honest.clone(),
        inputs: key.witness_bits(&fixture.circuit).unwrap(),
        follow: (),
    };
    let sweep = statement.sweep(16, |site, trace, instance| {
        let calls = preimages(trace, &hashes);
        let opening = calls.last().unwrap();
        let keys = &opening[KEY_BYTES + 1..][..3 * KEY_BYTES];
        assert_eq!(*keys, fixture.fvk.to_bytes(), "{site}");
        let commitment = KeyCommitment::from_bytes(prf_expand(opening));
        let (words, rest) = instance.split_last().unwrap();
        assert_eq!(*words, commitment_words(&commitment), "{site}");
        assert_eq!(*rest, honest[..rest.len()], "{site}");
    });
    // A zero has no inverse, so any will do. The trapdoor and the extra of the commitment
    // are the prover's to choose.
    assert_eq!(accepting(&sweep), ["inverse of a value", "preimage nibble"]);
    // A lie about these leaves the point off the curve. The tests of the gadget refuse each.
    assert_eq!(
        unjudged(&sweep),
        ["SWU choice", "SWU root", "isogeny x", "isogeny y"]
    );
}

/// Anyone can put a note on the chain whose commitment is to another base than the hash of its
/// diversifier. Nobody can spend it, though everything else about it holds.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_base_of_an_address_is_the_hash_of_its_diversifier() {
    use super::super::super::statements::Statement;
    use crate::backend::{ff::PrimeField, halo2_gadgets::utilities::hinoki::rigidity};
    use hinoki::AdviceTrace;

    /// The place of the extracted commitment among the fields of an input.
    const COMMITMENT: usize = 4;

    let key = KeySwitchOrchardKey::new().unwrap();
    let (cells, _, _) = KeySwitchOrchardKey::bound_cells().unwrap();
    let assign = |fixture: &Fixture| {
        let columns = fixture.columns();
        AdviceTrace::from_circuit(ROW_LOG, &fixture.circuit, &instance_refs(&columns)).unwrap()
    };
    let commitment = |trace: &AdviceTrace| {
        let commitment = trace.value(cells[0].fields[COMMITMENT]).unwrap();
        commitment.to_repr()
    };
    let honest = Fixture::new(FIXTURE_INPUTS);
    let (_, sites) = rigidity::sites(|| assign(&honest));
    let base = sites.iter().position(|site| site == "diversified base");
    let base = base.expect("the first input has a base");
    let (trace, _) = rigidity::lie(base, || assign(&honest));
    let false_commitment = commitment(&trace);
    assert_ne!(false_commitment, commitment(&assign(&honest)));

    let sent = Fixture::with_leaves(FIXTURE_INPUTS, |leaves| leaves[1].cmx = false_commitment);
    let statement = Statement {
        key: &key.key,
        row_log: ROW_LOG,
        circuit: &sent.circuit,
        instance: sent.columns(),
        inputs: key.witness_bits(&sent.circuit).unwrap(),
        follow: (),
    };
    let judged = statement.judge(Some(base));
    let (trace, _) = judged.witness.expect("every value is assigned");
    assert_eq!(commitment(&trace), false_commitment);
    assert!(judged.verdict.is_err());
}
