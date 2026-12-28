//! Checks of the SaplingRecovery circuit and of its proof.

use std::sync::OnceLock;

use jubjub::Fr;
use sapling::keys::{ExpandedSpendingKey, FullViewingKey, NullifierDerivingKey, SaplingIvk};
use zip32::ChildIndex;

use crate::backend::ff::{Field, PrimeField};
#[cfg(feature = "test-rigidity")]
use crate::backend::halo2_gadgets::utilities::hinoki::{blake2b::DIGEST_WORDS, rigidity};
use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver, plonk::Circuit};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::hardware_wallet::KEY_BYTES;
use crate::value::ValueSum;

use super::super::{
    gadget::{
        NOTES,
        static_tree::{CIPHERTEXT_BYTES, StaticLeaf},
    },
    ironwood_joinsplit::{
        proof::{instance_refs, preimages::known},
        row_log,
    },
};
use super::{
    Instance, SaplingRecovery,
    native::SpendAuthority,
    proof::{KEY_DIGEST, SaplingRecoveryKey},
    testing::{
        FIXTURE_INPUTS, FIXTURE_LIMIT, child_keys, fixture, fixture_with, parent, recipient, sent,
        spending_key_keys,
    },
};

/// Whether the Pallas relation accepts the witness. The hashes of the key derivation and
/// of an input, the selections and the comparisons are in the binary relation, which this
/// does not check.
fn pallas_accepts(circuit: &SaplingRecovery, instance: &Instance) -> bool {
    MockProver::run(row_log(NOTES, NOTES), circuit, instance.to_halo2_instance())
        .unwrap()
        .verify()
        .is_ok()
}

// `from_circuit` compiles the field circuit early for these bindings. If the
// binary circuit bound others, that work would be done twice.
#[test]
fn the_binary_circuit_binds_the_cells_named_in_advance() {
    let (circuit, _) = fixture(FIXTURE_INPUTS);
    let (cells, hashes, _) = SaplingRecoveryKey::bound_cells(&circuit).unwrap();
    let mut expected = super::binary::bindings(&cells, &hashes);
    let compiled = super::binary::compile(&cells, &hashes).unwrap();
    let mut bound: alloc::vec::Vec<_> = compiled.bindings().collect();
    expected.sort_unstable();
    bound.sort_unstable();
    assert!(!bound.is_empty());
    assert_eq!(bound, expected);
}

/// A witness does not change the key. Set `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` to
/// write a new digest.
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
        SaplingRecoveryKey::compile_ahead(&PrebuiltBlocks::new(), &[], &circuit)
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

    let circuit = fixture(FIXTURE_INPUTS).0.without_witnesses();
    let record = PrebuiltBlocks::recording();
    let digest = SaplingRecoveryKey::compile_ahead(&record, &[], &circuit)
        .unwrap()
        .key
        .key_digest();
    let list = super::binary::block_list(&record);
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let path = "src/circuit_data/binary_blocks_sapling_recovery";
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
    let key = SaplingRecoveryKey::compile_ahead(&ahead, &list, &circuit).unwrap();
    assert_eq!(key.key.key_digest(), digest);
    assert_eq!(ahead.unused(), 0);
    assert!(ahead.built().is_empty());
}

#[test]
fn key_matches_the_pinned_digest() {
    let (circuit, _) = fixture(FIXTURE_INPUTS);
    let digest = recovery_key().key.key_digest();
    let witnessed_digest = SaplingRecoveryKey::from_circuit(&circuit)
        .unwrap()
        .key
        .key_digest();
    assert_eq!(witnessed_digest, digest);
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let path = "src/circuit_data/circuit_description_ironwood_sapling_recovery";
        std::fs::write(path, digest).expect("write the key digest");
        return;
    }
    assert_eq!(digest, KEY_DIGEST);
}

fn recovery_key() -> &'static SaplingRecoveryKey {
    static KEY: OnceLock<SaplingRecoveryKey> = OnceLock::new();
    KEY.get_or_init(|| {
        let circuit = fixture(FIXTURE_INPUTS).0.without_witnesses();
        SaplingRecoveryKey::from_circuit(&circuit).unwrap()
    })
}

/// Whether Hinoki proves the witness, and the proof verifies.
fn proves(circuit: &SaplingRecovery, instance: &Instance) -> bool {
    let key = recovery_key();
    key.prove(circuit, instance)
        .is_ok_and(|proof| key.decode_and_verify(&instance.to_halo2_instance(), &proof.to_bytes()))
}

/// Whether Hinoki proves the witness under `key` with `bits` as the witness of the binary
/// relation, and the proof verifies.
fn proves_with_bits(
    key: &SaplingRecoveryKey,
    circuit: &SaplingRecovery,
    instance: &Instance,
    bits: &[bool],
) -> bool {
    let public = instance.to_halo2_instance();
    let columns = instance_refs(&public);
    key.key
        .prove_circuit_with_binary(circuit, &columns, bits)
        .is_ok_and(|proof| key.key.verify(&columns, &proof))
}

/// Whether the Pallas relation refuses another value for the `nth` assignment named
/// `site`, in the order that `rigidity` counts.
#[cfg(feature = "test-rigidity")]
fn pallas_refuses_a_lie(site: &str, nth: usize) -> bool {
    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    let run = || {
        MockProver::run(
            row_log(NOTES, NOTES),
            &circuit,
            instance.to_halo2_instance(),
        )
        .unwrap()
    };
    let (_, sites) = rigidity::sites(run);
    let named = sites.iter().enumerate().filter(|(_, name)| *name == site);
    let (assignment, _) = named.clone().nth(nth).expect("the site is assigned");
    let (prover, lie) = rigidity::lie(assignment, run);
    assert!(lie.is_some());
    prover.verify().is_err()
}

#[test]
fn the_model_derives_what_sapling_derives() {
    let child = parent().derive_child(ChildIndex::hardened(5));
    let keys = child_keys();
    let ak = keys.authority.ak();
    let fvk = child.to_diversifiable_full_viewing_key();
    assert_eq!(ak.to_bytes(), fvk.fvk().vk.ak.to_bytes());

    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    for (index, sent) in sent(&keys, FIXTURE_INPUTS).iter().enumerate() {
        let (input, opened) = known(circuit.inputs[index].as_ref()).unwrap();
        assert_eq!(opened.cm.get_u().to_repr(), sent.note.cmu().to_bytes());
        let nullifier = sent.note.nf(
            &NullifierDerivingKey(sent.nk),
            u64::from(input.path.position),
        );
        assert_eq!(opened.nullifier, nullifier.0);
        assert_eq!(instance.nullifiers[index], nullifier.0);
    }

    let sk = [3; KEY_BYTES];
    let ask = SpendAuthority::SpendingKey(sk).ask().1;
    let expected = ExpandedSpendingKey::from_spending_key(&sk).ask.to_bytes();
    assert_eq!(ask.to_repr(), expected);
}

#[test]
fn recovers_sapling_notes_under_a_zip_32_child() {
    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    MockProver::run(
        row_log(NOTES, NOTES),
        &circuit,
        instance.to_halo2_instance(),
    )
    .unwrap()
    .assert_satisfied();
    let key = recovery_key();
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
}

#[test]
fn the_verifier_refuses_one_note_in_both_slots() {
    // The relation holds for one note in both slots, so a proof of it verifies. The
    // comparison of the public nullifiers is all that refuses it.
    let (circuit, instance) = fixture_with(
        child_keys(),
        FIXTURE_INPUTS,
        |_| {},
        |[first, second]| *second = first.clone(),
    );
    assert_eq!(instance.nullifiers[0], instance.nullifiers[1]);
    let key = recovery_key();
    let public = instance.to_halo2_instance();
    let columns = instance_refs(&public);
    let limit = instance.pre_quantum_spend_limit;
    let bits = key.witness_bits(&circuit, limit).unwrap();
    let proof = key
        .key
        .prove_circuit_with_binary(&circuit, &columns, &bits)
        .unwrap();
    assert!(key.key.verify(&columns, &proof));

    assert!(key.prove(&circuit, &instance).is_err());
    assert!(!key.decode_and_verify(&public, &proof.to_bytes()));
}

#[test]
fn recovers_sapling_notes_under_a_spending_key() {
    let (circuit, instance) = fixture_with(spending_key_keys(), FIXTURE_INPUTS, |_| {}, |_| {});
    let key = recovery_key();
    assert!(proves(&circuit, &instance));

    // A spending key adds nothing of a parent's to the hash: with a parent's `ask` of
    // one in the witness, after the two selectors and the spending key, the key is the
    // same.
    let mut bits = key.witness_bits(&circuit, FIXTURE_LIMIT).unwrap();
    bits[2 + KEY_BYTES * 8] = true;
    assert!(proves_with_bits(key, &circuit, &instance, &bits));
}

#[cfg(feature = "test-rigidity")]
#[test]
fn a_scalar_is_the_reduction_of_its_hash() {
    // The binary relation takes its scalars from the words that follow each hash. The
    // first are those of `ask`, after the eight words of its hash.
    assert!(pallas_refuses_a_lie("bound word", DIGEST_WORDS));
}

#[cfg(feature = "test-rigidity")]
#[test]
fn the_conditions_of_the_binary_relation_have_to_hold() {
    // The binary relation binds one cell to the conjunction of its conditions.
    assert!(pallas_refuses_a_lie("hold", 0));
}

/// The total of the inputs of the fixture.
const TOTAL: u64 = FIXTURE_INPUTS[0] + FIXTURE_INPUTS[1];

#[test]
fn a_key_without_its_derivation_is_held_to_the_limit() {
    // The holder of an exported key has the child's `ask`, and not its parent's key.
    let mut keys = child_keys();
    keys.authority = SpendAuthority::Underived(keys.authority.ask().1);
    let (circuit, mut instance) = fixture_with(keys, FIXTURE_INPUTS, |_| {}, |_| {});
    let key = recovery_key();
    let largest = i64::MAX as u64;
    for (limit, accepted) in [
        (TOTAL, true),
        (TOTAL - 1, false),
        (0, false),
        (largest, true),
        (largest + 1, false),
    ] {
        instance.pre_quantum_spend_limit = limit;
        // The Pallas relation passes the limit on and does not compare it.
        assert!(pallas_accepts(&circuit, &instance));
        assert_eq!(proves(&circuit, &instance), accepted, "{limit}");
    }

    // One zatoshi over the limit, the prover cannot claim that the key was derived, with
    // the first bit of the witness, nor a limit other than the public one.
    instance.pre_quantum_spend_limit = TOTAL - 1;
    let mut derived = key.witness_bits(&circuit, TOTAL - 1).unwrap();
    derived[0] = false;
    let other_limit = key.witness_bits(&circuit, TOTAL).unwrap();
    for bits in [derived, other_limit] {
        assert!(!proves_with_bits(key, &circuit, &instance, &bits));
    }
}

#[test]
fn a_derived_key_takes_more_than_the_limit_and_its_proof_binds_it() {
    let (circuit, mut instance) = fixture(FIXTURE_INPUTS);
    let key = recovery_key();
    instance.pre_quantum_spend_limit = 0;
    let proof = key.prove(&circuit, &instance).unwrap().to_bytes();
    assert!(key.decode_and_verify(&instance.to_halo2_instance(), &proof));
    // The statement holds under each of these limits too, but the proof was made under zero.
    for limit in [1, TOTAL - 1, TOTAL, i64::MAX as u64] {
        instance.pre_quantum_spend_limit = limit;
        assert!(!key.decode_and_verify(&instance.to_halo2_instance(), &proof));
    }
}

#[test]
fn a_spend_authorizing_key_of_zero_has_no_proof() {
    // The `ak` of a zero `ask` is the identity. Send the notes to addresses of the viewing
    // keys with that `ak`, so that nothing else is wrong with the statement.
    let mut keys = child_keys();
    keys.authority = SpendAuthority::Underived(Fr::ZERO);
    let ak = keys.authority.ak();
    let (honest, _) = fixture(FIXTURE_INPUTS);
    for ((address, _), input) in keys.recipients.iter_mut().zip(&honest.inputs) {
        let (input, _) = known(input.as_ref()).unwrap();
        let ivk = SaplingIvk(input.open(&ak).unwrap().ivk);
        *address = ivk.to_payment_address(*address.diversifier()).unwrap();
    }
    let (circuit, mut instance) = fixture_with(keys, FIXTURE_INPUTS, |_| {}, |_| {});
    instance.pre_quantum_spend_limit = TOTAL;
    assert!(!pallas_accepts(&circuit, &instance));
    assert!(!proves(&circuit, &instance));
}

#[test]
fn a_note_of_another_key_has_no_proof() {
    // The notes are sent to a child, and its sibling tries to recover them.
    let mut keys = child_keys();
    let SpendAuthority::Zip32 { index, .. } = &mut keys.authority else {
        unreachable!()
    };
    *index += 1;
    let (circuit, instance) = fixture_with(keys, FIXTURE_INPUTS, |_| {}, |_| {});
    assert!(pallas_accepts(&circuit, &instance));
    assert!(!proves(&circuit, &instance));
}

#[test]
fn the_balance_is_the_total_of_the_inputs() {
    let (circuit, mut instance) = fixture(FIXTURE_INPUTS);
    let total = FIXTURE_INPUTS.iter().sum::<u64>() as i64;
    for (balance, accepted) in [(total, true), (total + 1, false), (total - 1, false)] {
        instance.sapling_balance = ValueSum::from_raw(balance);
        assert_eq!(proves(&circuit, &instance), accepted, "{balance}");
    }
}

#[test]
fn only_a_zero_value_input_can_omit_membership() {
    for (values, accepted) in [([9, 0], true), ([9, 1], false)] {
        let (circuit, instance) = fixture_with(
            child_keys(),
            values,
            |_| {},
            |inputs| inputs[1].path.siblings[1].as_mut().unwrap()[0] ^= 1,
        );
        assert_eq!(proves(&circuit, &instance), accepted, "{values:?}");
    }
}

#[test]
fn an_input_without_a_value_has_no_sapling_nullifier() {
    // The second note has no value. It is sent to the prover's `ak` with the `nk` of
    // another key, and its path does not reach the anchor.
    let mut keys = child_keys();
    let mut expsk = parent().derive_child(ChildIndex::hardened(5)).expsk;
    expsk.nsk = ExpandedSpendingKey::from_spending_key(&[3; KEY_BYTES]).nsk;
    keys.recipients[1] = recipient(&FullViewingKey::from_expanded_spending_key(&expsk).vk);
    let values = [FIXTURE_INPUTS[0], 0];
    let [_, note] = sent(&keys, values);
    let (mut circuit, mut instance) = fixture_with(
        keys,
        values,
        |_| {},
        |inputs| inputs[1].path.siblings[1].as_mut().unwrap()[0] ^= 1,
    );
    assert!(proves(&circuit, &instance));

    // Under `PRF^nfSapling`, its nullifier would be the one that Sapling gives the note
    // under the other key. The prover claims that one.
    let (input, mut opened) = known(circuit.inputs[1].as_ref()).unwrap().clone();
    let position = u64::from(input.path.position);
    let sapling = note.note.nf(&NullifierDerivingKey(note.nk), position).0;
    assert_ne!(opened.nullifier, sapling);
    opened.nullifier = sapling;
    instance.nullifiers[1] = sapling;
    circuit.inputs[1] = Value::known((input, opened));
    assert!(pallas_accepts(&circuit, &instance));
    assert!(!proves(&circuit, &instance));
}

#[test]
fn a_leaf_must_hold_the_commitment_and_ciphertext_of_its_note() {
    let changes: [fn(&mut _); 3] = [
        |[_, leaf, other]: &mut [StaticLeaf; NOTES + 1]| leaf.cmx = other.cmx,
        |[_, leaf, other]| leaf.epk = other.epk,
        |[_, leaf, _]| leaf.ciphertext[CIPHERTEXT_BYTES - 1] ^= 1,
    ];
    for (index, change) in changes.into_iter().enumerate() {
        // The path still computes the public anchor from the changed leaf, so only the
        // binary relation can tell that the leaf is not the note's.
        let (circuit, instance) = fixture_with(child_keys(), FIXTURE_INPUTS, change, |_| {});
        assert!(pallas_accepts(&circuit, &instance));
        assert!(!proves(&circuit, &instance), "change {index}");
    }
}

#[test]
fn a_commitment_cannot_open_to_another_value_than_its_ciphertext() {
    // One who can find discrete logarithms could open the commitment of the first leaf to
    // a larger value than its ciphertext holds.
    let value = 1_000;
    let claimed = sent(&child_keys(), [value, FIXTURE_INPUTS[1]]);
    let (circuit, instance) = fixture_with(
        child_keys(),
        FIXTURE_INPUTS,
        |leaves| leaves[1].cmx = claimed[0].leaf.cmx,
        |inputs| inputs[0].value = value,
    );
    assert!(pallas_accepts(&circuit, &instance));
    assert!(!proves(&circuit, &instance));
}

#[test]
fn a_note_commitment_randomness_field_must_be_a_scalar() {
    // The first note is from before ZIP 212, so its plaintext holds `rcm` itself. Another
    // integer of the same residue gives the same commitment.
    let (honest, _) = fixture(FIXTURE_INPUTS);
    let rcm = known(honest.inputs[0].as_ref()).unwrap().0.rseed;
    let order = (-Fr::ONE).to_repr();
    let mut field = [0; KEY_BYTES];
    let mut carry = 1;
    for (byte, (rcm, order)) in field.iter_mut().zip(rcm.iter().zip(order)) {
        let sum = u16::from(*rcm) + u16::from(order) + carry;
        (*byte, carry) = (sum as u8, sum >> 8);
    }
    assert_eq!(carry, 0);
    let wide = [field, [0; KEY_BYTES]].concat().try_into().unwrap();
    assert_eq!(Fr::from_bytes_wide(&wide).to_repr(), rcm);

    // The field is the end of the plaintext, under a stream cipher.
    let (mut circuit, instance) = fixture_with(
        child_keys(),
        FIXTURE_INPUTS,
        |leaves| {
            let ciphertext = &mut leaves[1].ciphertext[CIPHERTEXT_BYTES - KEY_BYTES..];
            for (byte, (old, new)) in ciphertext.iter_mut().zip(rcm.iter().zip(field)) {
                *byte ^= old ^ new;
            }
        },
        |_| {},
    );
    let (mut input, mut opened) = known(circuit.inputs[0].as_ref()).unwrap().clone();
    input.rseed = field;
    opened.rcm_integer[..KEY_BYTES].copy_from_slice(&field);
    circuit.inputs[0] = Value::known((input, opened));
    assert!(pallas_accepts(&circuit, &instance));
    assert!(!proves(&circuit, &instance));
}

/// Whose keys a withdrawal is under.
#[cfg(feature = "test-rigidity")]
#[derive(Clone, Copy, Debug)]
enum Holder {
    Child,
    SpendingKey,
    /// Only `ask` is known, so the limit applies.
    Exported,
}

/// The constraints take a withdrawal of any two notes exactly if its key is derived or it
/// stays under the limit, and refuse it if one of its public inputs is false.
#[cfg(feature = "test-rigidity")]
#[test]
fn the_constraints_take_a_withdrawal_exactly_if_it_is_true() {
    use super::super::statements::{agree, arb_closed_value, on_random_claims};
    use proptest::{array::uniform2, prelude::*};

    let key = recovery_key();
    let holders = [Holder::Child, Holder::SpendingKey, Holder::Exported];
    // How much the limit is above the total, and a public input that is one too many.
    let limits = || prop_oneof![Just(0), Just(-1), -1000..1000i64];
    let row = || (prop::sample::select(vec![0, 2]), 0..16usize).prop_map(Some);
    let withdrawals = holders.into_iter().flat_map(|holder| {
        let values = || uniform2(arb_closed_value());
        [
            (values(), Just(holder), limits(), Just(None)).boxed(),
            (values(), Just(holder), Just(0), row()).boxed(),
        ]
    });
    on_random_claims(
        5,
        withdrawals.collect(),
        |(mut values, holder, above, edit)| {
            if edit.is_some() {
                // Without a value in the withdrawal, any anchor will do.
                values[0] = values[0].max(1);
            }
            let keys = match holder {
                Holder::Child => child_keys(),
                Holder::SpendingKey => spending_key_keys(),
                Holder::Exported => {
                    let mut keys = child_keys();
                    keys.authority = SpendAuthority::Underived(keys.authority.ask().1);
                    keys
                }
            };
            let (circuit, mut instance) = fixture_with(keys, values, |_| {}, |_| {});
            let total = values[0] + values[1];
            let limit = total.saturating_add_signed(above);
            instance.pre_quantum_spend_limit = limit;
            let mut columns = instance.to_halo2_instance();
            if let Some((column, row)) = edit {
                // The last public input of the first column is the limit.
                let rows = columns[column].len() - usize::from(column == 0);
                columns[column][row % rows] += Fp::ONE;
            }
            let holds = edit.is_none() && (!matches!(holder, Holder::Exported) || total <= limit);
            let bits = key.witness_bits(&circuit, limit).unwrap();
            let verdict =
                (key.key).check_circuit_with_binary(&circuit, &instance_refs(&columns), &bits);
            let claim = holds
                .then_some(())
                .ok_or_else(|| "a false withdrawal".into());
            agree(&verdict, &claim)
        },
    );
}

/// Lies about what the statement assigns. The hashes of the keys and of each leaf are in the
/// binary relation, so this checks both relations.
#[cfg(feature = "test-rigidity")]
#[test]
fn accepts_no_lie_about_an_assigned_value() {
    use super::super::statements::{Statement, accepting, unjudged};

    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    let key = recovery_key();
    let statement = Statement {
        key: &key.key,
        row_log: row_log(NOTES, NOTES),
        circuit: &circuit,
        instance: instance.to_halo2_instance(),
        inputs: key
            .witness_bits(&circuit, instance.pre_quantum_spend_limit)
            .unwrap(),
        follow: (),
    };
    let sweep = statement.sweep(16, |_, _, _| {});
    assert_eq!(accepting(&sweep), [""; 0]);
    assert_eq!(unjudged(&sweep), [""; 0]);
}
