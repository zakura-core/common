//! Checks of the OrchardToIronwood circuit and of its proof.

use crate::backend::ff::Field;
use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver, plonk::Circuit};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::keys::{FullViewingKey, Scope};
use crate::note::{ExtractedNoteCommitment, Nullifier, RandomSeed, Rho};
use crate::value::{NoteValue, ValueSum};
use crate::{Note, NoteVersion};

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, Pool, StaticLeaf},
    },
    ironwood_join_split::{
        NULLIFIER_ROW, OutputNote, PRIMARY_COLUMN, proof::preimages::known, row_log,
        tree::DIGEST_BYTES,
    },
};
use super::{
    FIELDS, Instance, OrchardToIronwood,
    binary::CANONICAL_BITS,
    output_rho,
    proof::OrchardRecoveryKey,
    testing::{FIXTURE_INPUTS, FIXTURE_OUTPUTS, fixture, fixture_with_leaves},
};

/// Whether the Pallas relation accepts the witness. It does not check any hash of an input.
fn pallas_accepts(circuit: &OrchardToIronwood, instance: &Instance) -> bool {
    MockProver::run(row_log(NOTES, NOTES), circuit, instance.to_halo2_instance())
        .unwrap()
        .verify()
        .is_ok()
}

/// Whether Hinoki proves the witness, and the proof verifies.
fn proves(key: &OrchardRecoveryKey, circuit: &OrchardToIronwood, instance: &Instance) -> bool {
    key.prove(circuit, instance)
        .is_ok_and(|proof| key.decode_and_verify(&instance.to_halo2_instance(), &proof.to_bytes()))
}

#[test]
fn recovers_orchard_notes_of_both_scopes() {
    let (circuit, instance) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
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

#[test]
fn each_balance_is_the_total_of_its_pool() {
    let (circuit, mut instance) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
    let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
    for outputs in [[7, 7], [14, 0], [0, 0]] {
        let (circuit, instance) = fixture(FIXTURE_INPUTS, outputs);
        assert!(proves(&key, &circuit, &instance), "{outputs:?}");
    }
    // The last pair is wrong in both pools, but its net is the true one.
    for balances in [(15, -13), (13, -13), (14, -14), (14, -12), (15, -14)] {
        instance.orchard_balance = ValueSum::from_raw(balances.0);
        instance.ironwood_balance = ValueSum::from_raw(balances.1);
        assert!(!proves(&key, &circuit, &instance), "{balances:?}");
    }
}

#[test]
fn only_a_zero_value_input_can_omit_membership() {
    for (values, accepted) in [([9, 0], true), ([9, 1], false)] {
        let (mut circuit, instance) = fixture(values, FIXTURE_OUTPUTS);
        let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
        // The leaf has no sibling, so only the turn above it can change.
        circuit.inputs[1].path.as_mut().unwrap().position ^= 1 << 1;
        assert_eq!(proves(&key, &circuit, &instance), accepted, "{values:?}");
    }
}

/// The fixture's own notes are at positions 1 and 2, so their paths turn right only at the
/// two lowest levels.
#[test]
fn a_path_turns_either_way_at_every_level() {
    // The second input has no value, so only the first one needs a path to the anchor.
    let (mut circuit, mut instance) = fixture([9, 0], FIXTURE_OUTPUTS);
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
    let (circuit, instance) = fixture([9, 0], FIXTURE_OUTPUTS);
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
fn a_leaf_must_hold_the_commitment_and_ciphertext_of_its_note() {
    let changes: [fn(&mut _); 3] = [
        |[_, leaf, other]: &mut [StaticLeaf; NOTES + 1]| {
            leaf.cmx = other.cmx;
        },
        |[_, leaf, other]| leaf.epk = other.epk,
        |[_, leaf, _]| leaf.ciphertext[0] ^= 1,
    ];
    for (index, change) in changes.into_iter().enumerate() {
        // The path still computes the public anchor from the changed leaf, so only the
        // binary relation can tell that the leaf is not the note's.
        let (circuit, instance) = fixture_with_leaves(FIXTURE_INPUTS, FIXTURE_OUTPUTS, change);
        let path = circuit.inputs[0].path.as_ref().unwrap();
        assert_eq!(path.root(Pool::Orchard), Some(instance.anchor.root));
        assert!(pallas_accepts(&circuit, &instance));
        let key = OrchardRecoveryKey::from_circuit(&circuit).unwrap();
        assert!(!proves(&key, &circuit, &instance), "change {index}");
    }
}

#[test]
fn a_commitment_cannot_open_to_another_value_than_its_ciphertext() {
    let (sent, _) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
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
        let (mut circuit, mut instance) =
            fixture_with_leaves(FIXTURE_INPUTS, FIXTURE_OUTPUTS, |leaves| {
                leaves[1].cmx = ExtractedNoteCommitment::from(claimed.commitment()).to_bytes();
            });
        circuit.inputs[0].note = Value::known(claimed);
        let fvk = FullViewingKey::from(known(circuit.sk.as_ref()).unwrap());
        instance.nullifiers[0] = claimed.nullifier(&fvk);
        instance.orchard_balance = ValueSum::from_raw((value + FIXTURE_INPUTS[1]) as i64);
        set_output(&mut circuit, &mut instance, |nullifier| {
            output_rho(nullifier).unwrap()
        });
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
    let (mut circuit, instance) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
    circuit.inputs[1].scope = Value::known(Scope::External);
    assert!(!pallas_accepts(&circuit, &instance));
}

/// Replace the first output by one whose `rho` comes from the first nullifier by `rho`.
fn set_output(
    circuit: &mut OrchardToIronwood,
    instance: &mut Instance,
    rho: impl FnOnce(&Nullifier) -> Rho,
) {
    let rho = rho(&instance.nullifiers[0]);
    let output = &circuit.outputs[0];
    let rseed = *known(output.rseed.as_ref()).unwrap().as_bytes();
    let note = Note::from_parts(
        known(circuit.inputs[0].note).unwrap().recipient(),
        known(output.value).unwrap(),
        rho,
        RandomSeed::from_bytes(rseed, &rho).unwrap(),
        NoteVersion::V3,
    )
    .unwrap();
    circuit.outputs[0] = OutputNote::known(&note);
    instance.commitments[0] = note.commitment().into();
}

#[test]
fn rejects_an_output_whose_rho_is_the_orchard_nullifier() {
    let (mut circuit, mut instance) = fixture(FIXTURE_INPUTS, FIXTURE_OUTPUTS);
    set_output(&mut circuit, &mut instance, |nullifier| {
        output_rho(nullifier).unwrap()
    });
    assert!(pallas_accepts(&circuit, &instance));
    set_output(&mut circuit, &mut instance, |&nullifier| {
        Rho::from_nf_old(nullifier)
    });
    assert!(!pallas_accepts(&circuit, &instance));
}
