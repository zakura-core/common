//! Pinned key digest and Hinoki spending-key payment proof.

use alloc::{vec, vec::Vec};
use std::{fs, println, time::Instant};

use crate::backend::ff::{Field, PrimeField};
use crate::backend::halo2_proofs::{dev::MockProver, plonk::Circuit};
use crate::constants::L_VALUE;

use super::super::testing::sized_fixture;
use super::super::{
    BALANCE_COLUMN, BALANCE_ROW, FIELD_BYTES, Fp, Instance, IronwoodJoinSplit, NULLIFIER_ROW,
    PRIMARY_COLUMN, ROOT_ROW, SIGHASH_COLUMN, commitment_row,
    proof::{PROFILE, RecoveryKey},
    row_log,
};
use super::{NOTES, five_note_recovery_key, join_split_fixture};
use crate::pq_shielded::stored;

// The standard profile fits both paths and masking in 2^23 bits.
const RECOVERY_PACKED_WORDS: usize = (1 << 23) / u128::BITS as usize;
const DESCRIPTION_PATH: &str = "src/circuit_data/circuit_description_ironwood_recovery";
const FIVE_NOTE_DESCRIPTION_PATH: &str = "src/circuit_data/circuit_description_ironwood_recovery_5";
const PROOF_PATH: &str = "src/circuit_data/circuit_proof_test_case_ironwood_recovery.bin";
const FIVE_NOTE_PROOF_PATH: &str =
    "src/circuit_data/circuit_proof_test_case_ironwood_recovery_5.bin";
/// The stored case of the five-note key: its public columns and a proof of them.
pub(super) const FIVE_NOTE_CASE: &[u8] =
    include_bytes!("../../../../../circuit_data/circuit_proof_test_case_ironwood_recovery_5.bin");

/// Decode the public columns of the pinned case and check them against the circuit fixture.
pub(super) fn stored_proof(instance: &Instance<NOTES>) -> (Vec<Vec<Fp>>, &'static [u8]) {
    let anchor = instance.anchor.root;
    let instances = instance.to_halo2_instance();
    let case =
        include_bytes!("../../../../../circuit_data/circuit_proof_test_case_ironwood_recovery.bin");
    let (stored_anchor, case) = case.split_at(anchor.len());
    assert_eq!(stored_anchor, anchor);

    let public_len = instances.iter().map(Vec::len).sum::<usize>() * FIELD_BYTES;
    let (public, encoded_proof) = case.split_at(public_len);
    let (encodings, _) = public.as_chunks::<FIELD_BYTES>();
    let mut fields = encodings
        .iter()
        .map(|bytes| Fp::from_repr_vartime(*bytes).expect("canonical public input"));
    let canonical: Vec<Vec<Fp>> = instances
        .iter()
        .map(|column| fields.by_ref().take(column.len()).collect())
        .collect();
    assert_eq!(canonical, instances, "pinned public inputs changed");
    (canonical, encoded_proof)
}

/// The pinned five-note key accepts its stored case. Setting
/// `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` proves the case again and writes it.
#[test]
fn stored_five_note_join_split_proof_verifies() {
    let key = five_note_recovery_key();
    let Some(case) = stored::Case::read(FIVE_NOTE_CASE) else {
        let (circuit, instance) = sized_fixture::<5>();
        let circuit = circuit.with_blake2b::<true>();
        let proof = key.prove(&circuit, &instance).unwrap();
        let columns = instance.to_halo2_instance();
        assert!(key.verify_instances(&columns, &proof));
        stored::Case::write(FIVE_NOTE_PROOF_PATH, &columns, &proof.to_bytes());
        return;
    };
    let proof = key
        .decode_proof(&case.columns, &case.proof)
        .expect("the stored proof decodes");
    assert_eq!(proof.to_bytes(), case.proof);
    assert!(key.verify_instances(&case.columns, &proof));
    let mut changed = case.columns.clone();
    changed[PRIMARY_COLUMN][ROOT_ROW] += Fp::ONE;
    assert!(!key.verify_instances(&changed, &proof));
}

#[test]
fn stored_join_split_proof_verifies() {
    let (circuit, instance) = join_split_fixture();
    let circuit = circuit.with_blake2b::<true>();
    let instances = instance.to_halo2_instance();
    let anchor = instance.anchor.root;
    let fixture = MockProver::run(row_log(NOTES, NOTES), &circuit, instances.clone()).unwrap();
    if std::env::var_os("ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF").is_some() {
        let key = RecoveryKey::compile_for_test(&circuit, PROFILE).unwrap();
        fixture.assert_satisfied();
        let start = Instant::now();
        let proof = key.prove(&circuit, &instance).unwrap();
        println!("join_split proving_ms={}", start.elapsed().as_millis());
        drop(fixture);
        let start = Instant::now();
        assert!(key.verify_instances(&instances, &proof));
        println!("join_split verification_ms={}", start.elapsed().as_millis());

        fs::write(DESCRIPTION_PATH, key.key_digest()).expect("write the key digest");
        let five = IronwoodJoinSplit::<5, true>::unknown();
        let five = RecoveryKey::compile_for_test(&five, PROFILE).unwrap();
        fs::write(FIVE_NOTE_DESCRIPTION_PATH, five.key_digest()).expect("write the key digest");
        let bytes = proof.to_bytes();
        let mut case = anchor.to_vec();
        for field in instances.iter().flatten() {
            case.extend_from_slice(field.to_repr().as_ref());
        }
        case.extend_from_slice(&bytes);
        fs::write(PROOF_PATH, case).expect("write the proof fixture");
        println!(
            "spending-key JoinSplit proof_bytes={} packed_words={}",
            bytes.len(),
            key.packed_words()
        );
        return;
    }
    drop(fixture);
    let key = RecoveryKey::from_circuit(&circuit).unwrap();
    assert_eq!(key.packed_words(), RECOVERY_PACKED_WORDS);
    assert_eq!(
        key.key_digest().as_slice(),
        include_bytes!("../../../../../circuit_data/circuit_description_ironwood_recovery"),
        "pinned key changed",
    );
    // A verifier compiles the same key without any witness.
    let verifier_key = RecoveryKey::from_circuit(&circuit.without_witnesses()).unwrap();
    assert_eq!(verifier_key.key_digest(), key.key_digest());
    let (canonical, encoded_proof) = stored_proof(&instance);
    let proof = key.decode_proof(&canonical, encoded_proof).unwrap();
    assert_eq!(proof.to_bytes(), encoded_proof);
    assert!(key.verify_instances(&canonical, &proof));
    assert!(verifier_key.verify_compact(&canonical, &proof));
    let mut wrong_anchor = instance;
    *wrong_anchor.anchor.root.last_mut().unwrap() ^= 1;
    assert!(!key.verify(&wrong_anchor, &proof));
    assert!(
        key.decode_proof(&canonical, &encoded_proof[..encoded_proof.len() - 1])
            .is_none()
    );
    let mut padded = encoded_proof.to_vec();
    padded.push(0);
    assert!(key.decode_proof(&canonical, &padded).is_none());

    for (column, row) in (ROOT_ROW..NULLIFIER_ROW)
        .map(|row| (PRIMARY_COLUMN, row))
        .chain([
            (PRIMARY_COLUMN, NULLIFIER_ROW),
            (PRIMARY_COLUMN, NULLIFIER_ROW + 1),
            (PRIMARY_COLUMN, commitment_row(NOTES)),
            (PRIMARY_COLUMN, commitment_row(NOTES) + 1),
            (SIGHASH_COLUMN, 0),
            (SIGHASH_COLUMN, 1),
            (BALANCE_COLUMN, BALANCE_ROW),
        ])
    {
        let mut changed = canonical.clone();
        changed[column][row] += Fp::ONE;
        assert!(
            !key.verify_instances(&changed, &proof),
            "column {column}, row {row}"
        );
    }

    let mut missing_sighash = canonical.clone();
    missing_sighash[SIGHASH_COLUMN].clear();
    let mut short_primary = canonical.clone();
    short_primary[PRIMARY_COLUMN].truncate(NULLIFIER_ROW + 1);
    let mut missing_balance = canonical.clone();
    missing_balance[BALANCE_COLUMN].clear();
    let mut split_balance = canonical.clone();
    split_balance[BALANCE_COLUMN] = vec![Fp::ZERO, Fp::ONE];
    let mut oversized_sighash = canonical.clone();
    oversized_sighash[SIGHASH_COLUMN][0] = Fp::from_u128(u128::MAX) + Fp::ONE;
    for malformed in [
        vec![],
        short_primary,
        missing_sighash,
        missing_balance,
        split_balance,
        oversized_sighash,
    ] {
        assert!(key.decode_proof(&malformed, encoded_proof).is_none());
        assert!(!key.verify_instances(&malformed, &proof));
    }

    for balance in [
        Fp::from(i64::MAX as u64),
        Fp::ZERO,
        -Fp::from(i64::MIN.unsigned_abs()),
    ] {
        let mut instances = canonical.clone();
        instances[BALANCE_COLUMN][BALANCE_ROW] = balance;
        assert!(key.accepts_instance(&instances));
    }

    let oversized_balance = Fp::from_u128(1u128 << L_VALUE);
    for balance in [
        Fp::from(i64::MIN.unsigned_abs()),
        -Fp::from(i64::MIN.unsigned_abs() + 1),
        oversized_balance,
        -oversized_balance,
    ] {
        let mut malformed = canonical.clone();
        malformed[BALANCE_COLUMN][BALANCE_ROW] = balance;
        assert!(!key.accepts_instance(&malformed));
        assert!(key.decode_proof(&malformed, encoded_proof).is_none());
        assert!(!key.verify_instances(&malformed, &proof));
    }
}
