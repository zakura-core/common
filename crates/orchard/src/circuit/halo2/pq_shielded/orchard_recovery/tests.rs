//! Checks of the OrchardRecovery circuit and of its proof.

use crate::backend::ff::Field;
#[cfg(feature = "test-rigidity")]
use crate::backend::halo2_gadgets::utilities::hinoki::rigidity;
#[cfg(feature = "test-rigidity")]
use crate::backend::halo2_proofs::dev::VerifyFailure;
use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver, plonk::Circuit};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::{FullViewingKey, Scope};
use crate::note::ExtractedNoteCommitment;
use crate::value::{NoteValue, ValueSum};
use crate::{Note, NoteVersion};

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, Pool, StaticLeaf},
    },
    ironwood_joinsplit::{
        NULLIFIER_ROW, PRIMARY_COLUMN, proof::preimages::known, row_log, tree::DIGEST_BYTES,
    },
};
#[cfg(feature = "test-rigidity")]
use super::ZERO_GATE;
use super::{
    FIELDS, Instance, OrchardRecovery,
    binary::CANONICAL_BITS,
    proof::OrchardRecoveryKey,
    testing::{FIXTURE_INPUTS, fixture, fixture_with_leaves, revealed},
};

/// Whether the Pallas relation accepts the witness. It does not check any hash of an input.
fn pallas_accepts(circuit: &OrchardRecovery, instance: &Instance) -> bool {
    MockProver::run(row_log(NOTES, NOTES), circuit, instance.to_halo2_instance())
        .unwrap()
        .verify()
        .is_ok()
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
fn proves(key: &OrchardRecoveryKey, circuit: &OrchardRecovery, instance: &Instance) -> bool {
    key.prove(circuit, instance)
        .is_ok_and(|proof| key.decode_and_verify(&instance.to_halo2_instance(), &proof.to_bytes()))
}

#[test]
fn spends_orchard_notes_of_both_scopes() {
    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    MockProver::run(
        row_log(NOTES, NOTES),
        &circuit,
        instance.to_halo2_instance(),
    )
    .unwrap()
    .assert_satisfied();
    // A verifier compiles the key without any witness.
    let key = OrchardRecoveryKey::from_circuit(&circuit.without_witnesses()).unwrap();
    let proof = key.prove(&circuit, &instance).unwrap().to_bytes();
    let public = instance.to_halo2_instance();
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

/// The key is built where the binary circuit builds its own blocks, in a
/// small pool, and every build gives the same key
/// ([`built_in_a_small_pool`]).
#[cfg(feature = "multicore")]
#[test]
fn a_key_whose_circuit_builds_its_own_blocks_is_built() {
    use hinoki::PrebuiltBlocks;

    use super::super::ahead::built_in_a_small_pool;

    let key = || {
        let circuit = fixture(FIXTURE_INPUTS).0.without_witnesses();
        OrchardRecoveryKey::compile_ahead(&PrebuiltBlocks::new(), &[], &circuit)
    };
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

    let (circuit, _) = fixture(FIXTURE_INPUTS);
    let circuit = circuit.without_witnesses();
    let record = PrebuiltBlocks::recording();
    let alone = OrchardRecoveryKey::compile_ahead(&record, &[], &circuit).unwrap();
    let list = super::binary::block_list(&record);
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let path = "src/circuit_data/binary_blocks_orchard_recovery";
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
    let key = OrchardRecoveryKey::compile_ahead(&ahead, &list, &circuit).unwrap();
    assert_eq!(key.key.key_digest(), alone.key.key_digest());
    assert_eq!(ahead.unused(), 0);
    assert!(ahead.built().is_empty());
}

// `from_circuit` compiles the field circuit early for these bindings. If the
// binary circuit bound others, that work would be done twice.
#[test]
fn the_binary_circuit_binds_the_cells_named_in_advance() {
    let (circuit, _) = fixture(FIXTURE_INPUTS);
    let (cells, hashes, _) = OrchardRecoveryKey::bound_cells(&circuit.without_witnesses()).unwrap();
    let mut expected = super::binary::bindings(&cells, &hashes);
    let compiled = super::binary::compile(&cells, &hashes, usize::MAX).unwrap();
    let mut bound: alloc::vec::Vec<_> = compiled.bindings().collect();
    expected.sort_unstable();
    bound.sort_unstable();
    assert!(!bound.is_empty());
    assert_eq!(bound, expected);
}

#[test]
fn the_balance_is_the_total_of_the_inputs() {
    let (circuit, mut instance) = fixture(FIXTURE_INPUTS);
    let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
    let total = FIXTURE_INPUTS.iter().sum::<u64>() as i64;
    for (balance, accepted) in [(total, true), (total + 1, false), (total - 1, false)] {
        instance.orchard_balance = ValueSum::from_raw(balance);
        assert_eq!(proves(&key, &circuit, &instance), accepted, "{balance}");
    }
}

#[test]
fn only_a_zero_value_input_can_omit_membership() {
    for (values, accepted) in [([9, 0], true), ([9, 1], false)] {
        let (mut circuit, instance) = fixture(values);
        let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
        // The leaf has no sibling, so only the turn above it can change.
        circuit.inputs[1].path.as_mut().unwrap().position ^= 1 << 1;
        assert_eq!(proves(&key, &circuit, &instance), accepted, "{values:?}");
    }
}

#[test]
fn only_an_input_with_a_value_reveals_its_nullifier() {
    let (circuit, mut instance) = fixture([9, 0]);
    assert!(pallas_accepts(&circuit, &instance));
    let fvk = FullViewingKey::from(known(circuit.sk.as_ref()).unwrap());
    let [first, second] = circuit.inputs.each_ref().map(|input| known(input.note));
    let (first, second) = (first.unwrap(), second.unwrap());
    // What the first note would reveal without its value, and the nullifier of the second.
    let claims = [
        revealed(&without_value(&first), &fvk),
        second.nullifier(&fvk),
    ];
    for (index, claim) in claims.into_iter().enumerate() {
        let honest = core::mem::replace(&mut instance.nullifiers[index], claim);
        assert!(!pallas_accepts(&circuit, &instance), "input {index}");
        instance.nullifiers[index] = honest;
    }
}

/// A prover who lies about whether an input has a value, and follows the rules from there,
/// reveals what an input of the other kind would. Only the gate of the bit refuses that.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_bit_of_an_input_without_a_value_follows_its_value() {
    // The inverse of one is one. A lie flips its lowest bit, and a zero inverse sets the
    // bit of the first input. A lie about the bit of the second clears it.
    let (circuit, mut instance) = fixture([1, 0]);
    let fvk = FullViewingKey::from(known(circuit.sk.as_ref()).unwrap());
    let [first, second] = circuit.inputs.each_ref().map(|input| known(input.note));
    let claims = [
        revealed(&without_value(&first.unwrap()), &fvk),
        second.unwrap().nullifier(&fvk),
    ];
    let lies = ["inverse of a value", "no value"].into_iter().zip(claims);
    for (index, (site, claim)) in lies.enumerate() {
        let honest = core::mem::replace(&mut instance.nullifiers[index], claim);
        let run = || {
            MockProver::run(
                row_log(NOTES, NOTES),
                &circuit,
                instance.to_halo2_instance(),
            )
        };
        let (_, sites) = rigidity::sites(run);
        let mut named = sites.iter().enumerate().filter(|(_, name)| *name == site);
        let (assignment, _) = named.nth(index).unwrap();
        let (prover, lie) = rigidity::lie(assignment, run);
        assert!(lie.is_some());
        let failures = prover.unwrap().verify().unwrap_err();
        let only_the_gate = failures.iter().all(|failure| {
            matches!(failure, VerifyFailure::ConstraintNotSatisfied { constraint, .. }
                if alloc::format!("{constraint}").contains(ZERO_GATE))
        });
        assert!(only_the_gate, "input {index}: {failures:?}");
        instance.nullifiers[index] = honest;
    }
}

/// The fixture's own notes are at positions 1 and 2, so their paths turn right only at the
/// two lowest levels.
#[test]
fn a_path_turns_either_way_at_every_level() {
    // The second input has no value, so only the first one needs a path to the anchor.
    let (mut circuit, mut instance) = fixture([9, 0]);
    let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
    let path = circuit.inputs[0].path.as_mut().unwrap();
    let levels = path.siblings.len();
    for (sibling, byte) in path.siblings.iter_mut().zip(0u8..) {
        *sibling = Some([byte; DIGEST_BYTES]);
    }
    let every_other = |first: usize| {
        let turns = (first..levels).step_by(2);
        turns.fold(0u32, |position, level| position | 1 << level)
    };
    for position in [every_other(0), every_other(1)] {
        let path = circuit.inputs[0].path.as_mut().unwrap();
        path.position = position;
        instance.anchor.root = path.root(Pool::Orchard).unwrap();
        assert!(proves(&key, &circuit, &instance), "{position:#x}");

        // The anchor does not allow another turn at the top.
        circuit.inputs[0].path.as_mut().unwrap().position ^= 1 << (levels - 1);
        assert!(!proves(&key, &circuit, &instance), "{position:#x}");
    }
}

/// The witness has a bit for whether each node of a path has a sibling. It must not let a
/// right child drop out of the hash of its parent.
#[test]
fn a_path_cannot_lie_about_a_sibling() {
    let (circuit, instance) = fixture([9, 0]);
    let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
    let path = circuit.inputs[0].path.as_ref().unwrap();
    assert_eq!(path.position, 1);
    assert!(path.siblings[1].is_some() && path.siblings[2].is_none());
    let honest = key.witness_bits(&circuit).unwrap();
    let levels = FIELDS * CANONICAL_BITS + (CIPHERTEXT_BYTES - 1) * 8 + path.siblings.len();
    let has_sibling = |level| levels + level * (1 + DIGEST_BYTES * 8);
    for (bit, accepted) in [
        // The leaf is a right child, which has a sibling whatever this bit says.
        (has_sibling(0), true),
        // Its parent is a left child with a sibling.
        (has_sibling(1), false),
        // The node above has none, and the bits of the missing sibling have no effect.
        (has_sibling(2), false),
        (has_sibling(2) + 1, true),
    ] {
        let mut bits = honest.clone();
        bits[bit] ^= true;
        let proof = key.prove_with_bits(&circuit, &instance, &bits);
        let proved = proof.is_ok_and(|proof| {
            key.decode_and_verify(&instance.to_halo2_instance(), &proof.to_bytes())
        });
        assert_eq!(proved, accepted, "bit {}", bit - levels);
    }
}

#[test]
fn a_leaf_must_hold_the_commitment_the_rho_and_the_ciphertext_of_its_note() {
    let changes: [fn(&mut _); 4] = [
        |[_, leaf, other]: &mut [StaticLeaf; NOTES + 1]| {
            leaf.cmx = other.cmx;
        },
        |[_, leaf, other]| leaf.rho = other.rho,
        |[_, leaf, other]| leaf.epk = other.epk,
        |[_, leaf, _]| leaf.ciphertext[0] ^= 1,
    ];
    for (index, change) in changes.into_iter().enumerate() {
        // The path still computes the public anchor from the changed leaf, so only the
        // binary relation can tell that the leaf is not the note's.
        let (circuit, instance) = fixture_with_leaves(FIXTURE_INPUTS, change);
        let path = circuit.inputs[0].path.as_ref().unwrap();
        assert_eq!(path.root(Pool::Orchard), Some(instance.anchor.root));
        assert!(pallas_accepts(&circuit, &instance));
        let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
        assert!(!proves(&key, &circuit, &instance), "change {index}");
    }
}

#[test]
fn a_commitment_cannot_open_to_another_value_than_its_ciphertext() {
    let (sent, _) = fixture(FIXTURE_INPUTS);
    let note = known(sent.inputs[0].note).unwrap();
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
        let (mut circuit, mut instance) = fixture_with_leaves(FIXTURE_INPUTS, |leaves| {
            leaves[1].cmx = ExtractedNoteCommitment::from(claimed.commitment()).to_bytes();
        });
        circuit.inputs[0].note = Value::known(claimed);
        let fvk = FullViewingKey::from(known(circuit.sk.as_ref()).unwrap());
        instance.nullifiers[0] = claimed.nullifier(&fvk);
        instance.orchard_balance = ValueSum::from_raw((value + FIXTURE_INPUTS[1]) as i64);
        assert!(pallas_accepts(&circuit, &instance));

        // Decrypt the true note in the binary relation, and keep the claimed fields that
        // both relations share. The path computes the public anchor for either value.
        let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
        let mut bits = key.witness_bits(&circuit).unwrap();
        let true_bits = key.witness_bits(&sent).unwrap();
        let shared = FIELDS * CANONICAL_BITS;
        let plaintext = shared..shared + (CIPHERTEXT_BYTES - 1) * 8;
        bits[plaintext.clone()].copy_from_slice(&true_bits[plaintext]);
        let proof = key.prove_with_bits(&circuit, &instance, &bits);
        let proved = proof.is_ok_and(|proof| {
            key.decode_and_verify(&instance.to_halo2_instance(), &proof.to_bytes())
        });
        assert_eq!(proved, accepted, "value {value}");
    }
}

#[test]
fn rejects_the_wrong_scope() {
    let (mut circuit, instance) = fixture(FIXTURE_INPUTS);
    circuit.inputs[1].scope = Value::known(Scope::External);
    assert!(!pallas_accepts(&circuit, &instance));
}
