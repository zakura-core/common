//! Tests of groups of transparent inputs in typed v7 transactions: the signing mode of
//! each input, the rules on groups that a transaction decides by itself, and the digest
//! that authorizes a group.

// The tests use `std` even when the crate is built without it.
extern crate std;

use alloc::vec;
use alloc::vec::Vec;

use ::transparent::{
    address::Script,
    bundle::TxIn,
    sighash::{SighashType, SignableInput as TransparentSignableInput},
};
use zcash_protocol::consensus::{BlockHeight, BranchId};

use super::transaction::{
    GROUPED, Verifying, all_signature_digests, decode_edited, position, vector_data,
    verifying_vector,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxIdDigester,
    sighash::{SighashError, SignableInput, V7SignatureHashes, signature_hash},
    v7::{
        BundleRuleError, BundleType, Envelope, GroupingInput, TransparentGroupError,
        TransparentSigningMode, TransparentSigningModes, transparent_input_groups,
    },
};

use TransparentSigningMode::{Group, Individual};

/// The signing modes of the grouped vector: its first and last inputs form a group.
const GROUPED_MODES: [TransparentSigningMode; 3] =
    [Group { first: 0 }, Individual, Group { first: 0 }];
/// The positions of the group of the grouped vector.
const GROUPED_POSITIONS: [usize; 2] = [0, 2];
/// A sequence number that no input of the grouped vector has.
const OTHER_SEQUENCE: u32 = 0x1234_5678;

/// A `scriptSig` with a single `OP_1`.
fn non_empty_script_sig() -> Script {
    Script(zcash_script::script::Code(vec![0x51]))
}

/// Replaces the signing modes of `tx`.
fn set_modes(tx: &mut TransactionData<Authorized>, modes: &[TransparentSigningMode]) {
    tx.v7.as_mut().unwrap().transparent_signing_modes = modes.iter().copied().collect();
}

/// Replaces the `scriptSig` and sequence number of the input of `tx` at `position`.
fn set_input(
    tx: &mut TransactionData<Authorized>,
    position: usize,
    script_sig: Script,
    sequence: u32,
) {
    let vin = &mut tx.transparent_bundle.as_mut().unwrap().vin;
    vin[position] = TxIn::from_parts(vin[position].prevout().clone(), script_sig, sequence);
}

/// Returns the bundle rule that `error` reports.
fn bundle_rule(error: std::io::Error) -> BundleRuleError {
    *error
        .get_ref()
        .and_then(|inner| inner.downcast_ref::<BundleRuleError>())
        .unwrap_or_else(|| panic!("rejected for a reason that is not a bundle rule: {error}"))
}

#[test]
fn signing_mode_encodings_round_trip() {
    let cases: [(TransparentSigningMode, &[u8]); 3] = [
        (Individual, &[1, 0]),
        (Group { first: 0 }, &[3, 1, 0, 0]),
        // The position is little-endian.
        (Group { first: 0x1234 }, &[3, 1, 0x34, 0x12]),
    ];
    for (mode, encoding) in cases {
        let mut written = Vec::new();
        mode.write(&mut written).unwrap();
        assert_eq!(written, encoding, "{mode:?}");
        let mut rest = encoding;
        assert_eq!(TransparentSigningMode::read(&mut rest).unwrap(), mode);
        assert!(rest.is_empty(), "{mode:?} is read to its end");
    }
}

/// The `sighashInfo` fields that are not the encoding of a signing mode.
const MALFORMED_SIGHASH_INFOS: [(&str, &[u8]); 7] = [
    ("no sighash variant", &[0]),
    ("an unknown sighash variant", &[1, 2]),
    ("variant 0 with associated data", &[2, 0, 0]),
    ("variant 1 without a position", &[1, 1]),
    ("variant 1 with a one-byte position", &[2, 1, 0]),
    ("variant 1 with a three-byte position", &[4, 1, 0, 0, 0]),
    ("an unknown variant with a two-byte position", &[3, 2, 0, 0]),
];

#[test]
fn signing_mode_rejects_every_other_sighash_info() {
    for (name, encoding) in MALFORMED_SIGHASH_INFOS {
        let error = TransparentSigningMode::read(encoding).expect_err(name);
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData, "{name}");
    }
    // A field cut short of the length it states.
    assert!(TransparentSigningMode::read(&[3, 1, 0][..]).is_err());
}

#[test]
fn typed_decoding_rejects_a_transparent_input_with_a_malformed_sighash_info() {
    for (name, encoding) in MALFORMED_SIGHASH_INFOS {
        // The first input's four-byte sighashInfo starts the authorizing data.
        let error = decode_edited(GROUPED, |_, _, auths| {
            let i = position(auths, BundleType::TRANSPARENT);
            auths[i].data.splice(..4, encoding.iter().copied());
        })
        .expect_err(name);
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData, "{name}");
    }
}

#[test]
fn a_transaction_with_a_group_round_trips() {
    let tv = &super::vectors::TEST_VECTORS[GROUPED];
    let bytes = hex::decode(tv.tx.as_bytes()).unwrap();
    let tx = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap();

    let modes = &tx.v7_fields().unwrap().transparent_signing_modes;
    assert!(!modes.is_all_individual());
    for (position, mode) in GROUPED_MODES.into_iter().enumerate() {
        assert_eq!(modes.get(position), mode, "input {position}");
    }
    let groups = tx.transparent_input_groups().unwrap();
    assert_eq!(groups.len(), 1);
    assert_eq!(groups[0].first(), GROUPED_POSITIONS[0]);
    assert_eq!(groups[0].positions(), GROUPED_POSITIONS);

    let mut written = Vec::new();
    tx.write(&mut written).unwrap();
    assert_eq!(
        written, bytes,
        "the transaction is written back byte for byte"
    );
}

/// A transaction whose inputs all sign individually has one representation, however its
/// modes are collected.
#[test]
fn all_individual_modes_have_one_representation() {
    let collected: TransparentSigningModes = [Individual; 3].into_iter().collect();
    assert_eq!(collected, TransparentSigningModes::default());
    assert!(collected.is_all_individual());
}

fn input(
    signing_mode: TransparentSigningMode,
    sequence: u32,
    script_sig_is_empty: bool,
) -> GroupingInput {
    GroupingInput {
        signing_mode,
        sequence,
        script_sig_is_empty,
    }
}

#[test]
fn groups_are_derived_in_the_order_of_their_first_inputs() {
    // Two interleaved groups, and an input that signs individually between them.
    let inputs = [
        input(Group { first: 0 }, 7, false),
        input(Group { first: 1 }, 8, false),
        input(Individual, 9, false),
        input(Group { first: 1 }, 8, true),
        input(Group { first: 0 }, 7, true),
        input(Group { first: 0 }, 7, true),
    ];
    let groups = transparent_input_groups(&inputs).unwrap();
    let positions: Vec<_> = groups.iter().map(|group| group.positions()).collect();
    assert_eq!(positions, [&[0, 4, 5][..], &[1, 3][..]]);
    assert_eq!(groups[1].first(), 1);

    assert_eq!(transparent_input_groups(&[]), Ok(vec![]));
    assert_eq!(
        transparent_input_groups(&[input(Individual, 0, false); 3]),
        Ok(vec![])
    );
}

#[test]
fn each_group_rule_violation_has_its_own_error() {
    let first = input(Group { first: 0 }, 7, false);
    let covered = input(Group { first: 0 }, 7, true);
    let individual = input(Individual, 7, false);
    let cases: Vec<(&str, Vec<GroupingInput>, TransparentGroupError)> = vec![
        (
            "an input names a later input",
            vec![first, input(Group { first: 2 }, 7, true), covered],
            TransparentGroupError::FirstInputIsLater {
                position: 1,
                first: 2,
            },
        ),
        (
            "an input names a position past the last input",
            vec![input(Group { first: 5 }, 7, false)],
            TransparentGroupError::FirstInputIsLater {
                position: 0,
                first: 5,
            },
        ),
        (
            "an input names an input that signs individually",
            vec![individual, covered],
            TransparentGroupError::NotAFirstInput {
                position: 1,
                first: 0,
            },
        ),
        (
            "an input names an input that is covered by another group",
            vec![first, covered, input(Group { first: 1 }, 7, true)],
            TransparentGroupError::NotAFirstInput {
                position: 2,
                first: 1,
            },
        ),
        (
            "nothing names a first input",
            vec![first, individual],
            TransparentGroupError::SingleInputGroup { first: 0 },
        ),
        (
            "a covered input has a scriptSig",
            vec![first, input(Group { first: 0 }, 7, false)],
            TransparentGroupError::CoveredInputHasScriptSig { position: 1 },
        ),
        (
            "a covered input has another sequence number",
            vec![first, covered, input(Group { first: 0 }, 8, true)],
            TransparentGroupError::SequenceMismatch {
                position: 2,
                first: 0,
            },
        ),
    ];
    for (name, inputs, error) in cases {
        assert_eq!(transparent_input_groups(&inputs), Err(error), "{name}");
    }
}

#[test]
fn a_group_input_past_the_two_byte_position_range_is_rejected() {
    let past_range = usize::from(u16::MAX) + 1;
    let mut inputs = vec![input(Group { first: 0 }, 7, true); past_range + 1];
    inputs[0].script_sig_is_empty = false;
    // Every position that fits in two bytes is in the group, which is one more than its
    // two-byte count can state.
    assert_eq!(
        transparent_input_groups(&inputs[..past_range]),
        Err(TransparentGroupError::TooManyInputs { first: 0 })
    );
    inputs[1].signing_mode = Individual;
    assert_eq!(
        transparent_input_groups(&inputs),
        Err(TransparentGroupError::PositionOutOfRange {
            position: past_range
        })
    );
    assert_eq!(
        transparent_input_groups(&inputs[..past_range]).map(|groups| groups[0].positions().len()),
        Ok(usize::from(u16::MAX))
    );
}

/// Freezing checks the group rules, so no [`Transaction`] breaks them.
#[test]
fn freezing_rejects_each_group_rule_violation() {
    type Edit = fn(&mut TransactionData<Authorized>);
    fn first_sequence(tx: &TransactionData<Authorized>) -> u32 {
        tx.transparent_bundle().unwrap().vin[0].sequence()
    }
    let cases: [(&str, Edit, TransparentGroupError); 5] = [
        (
            "an input names a later input",
            |tx| set_modes(tx, &[Group { first: 0 }, Group { first: 2 }, Individual]),
            TransparentGroupError::FirstInputIsLater {
                position: 1,
                first: 2,
            },
        ),
        (
            "an input names an input that signs individually",
            |tx| set_modes(tx, &[Individual, Individual, Group { first: 0 }]),
            TransparentGroupError::NotAFirstInput {
                position: 2,
                first: 0,
            },
        ),
        (
            "nothing names a first input",
            |tx| set_modes(tx, &[Group { first: 0 }, Individual, Individual]),
            TransparentGroupError::SingleInputGroup { first: 0 },
        ),
        (
            "a covered input has a scriptSig",
            |tx| set_input(tx, 2, non_empty_script_sig(), first_sequence(tx)),
            TransparentGroupError::CoveredInputHasScriptSig { position: 2 },
        ),
        (
            "a covered input has another sequence number",
            |tx| set_input(tx, 2, Script::default(), OTHER_SEQUENCE),
            TransparentGroupError::SequenceMismatch {
                position: 2,
                first: 0,
            },
        ),
    ];
    for (name, edit, error) in cases {
        let mut tx = vector_data(GROUPED);
        edit(&mut tx);
        assert_eq!(tx.transparent_input_groups(), Err(error), "{name}");
        assert_eq!(
            bundle_rule(tx.freeze().expect_err(name)),
            BundleRuleError::TransparentGroup(error),
            "{name}"
        );
    }
}

#[test]
fn decoding_rejects_a_group_rule_violation() {
    // The last input's sighashInfo and its empty scriptSig end the authorizing data. It
    // names the second input, which signs individually.
    let error = decode_edited(GROUPED, |_, _, auths| {
        let i = position(auths, BundleType::TRANSPARENT);
        let at = auths[i].data.len() - 3;
        auths[i].data[at] = 1;
    })
    .expect_err("an input names an input that signs individually");
    assert_eq!(
        bundle_rule(error),
        BundleRuleError::TransparentGroup(TransparentGroupError::NotAFirstInput {
            position: 2,
            first: 1,
        })
    );
}

/// A signing mode for an input the transaction does not have is rejected wherever the
/// transaction is assembled, whatever its authorization.
#[test]
fn a_signing_mode_needs_its_input() {
    let tx = vector_data(GROUPED);
    let mut fields = tx.v7_fields().unwrap().clone();
    fields.transparent_signing_modes = [
        Group { first: 0 },
        Individual,
        Group { first: 0 },
        Group { first: 0 },
    ]
    .into_iter()
    .collect();
    assert_eq!(
        TransactionData::<Authorized>::from_parts_v7(
            tx.consensus_branch_id(),
            tx.lock_time(),
            tx.expiry_height(),
            tx.transparent_bundle().cloned(),
            None,
            None,
            None,
            fields,
        )
        .err(),
        Some(BundleRuleError::SigningModeWithoutInput)
    );
}

/// The transaction identifier commits to effects only, and the authorizing data
/// commitment to each input's signing mode and `scriptSig`.
#[test]
fn signing_modes_change_the_authorizing_digest_but_not_the_txid() {
    let grouped = vector_data(GROUPED).freeze().unwrap();

    // The same inputs, each signing individually.
    let mut individual = vector_data(GROUPED);
    set_modes(&mut individual, &[Individual; 3]);
    let individual = individual.freeze().unwrap();
    assert_eq!(individual.txid(), grouped.txid());
    assert_ne!(individual.auth_commitment(), grouped.auth_commitment());

    // And with a scriptSig on the input that the group covered.
    let mut signed = vector_data(GROUPED);
    set_modes(&mut signed, &[Individual; 3]);
    let sequence = signed.transparent_bundle().unwrap().vin[2].sequence();
    set_input(&mut signed, 2, non_empty_script_sig(), sequence);
    let signed = signed.freeze().unwrap();
    assert_eq!(signed.txid(), grouped.txid());
    assert_ne!(signed.auth_commitment(), grouped.auth_commitment());
    assert_ne!(signed.auth_commitment(), individual.auth_commitment());
}

/// The envelope digests hash each `sighashInfo` as encoded, and the typed digests hash
/// the encoding of each input's signing mode. They agree for a transaction with a group.
#[test]
fn envelope_and_typed_digests_agree_for_a_transaction_with_a_group() {
    let tv = &super::vectors::TEST_VECTORS[GROUPED];
    let bytes = hex::decode(tv.tx.as_bytes()).unwrap();
    let envelope = Envelope::read(&bytes[..]).unwrap();
    let tx = Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap();
    assert!(
        !tx.v7_fields()
            .unwrap()
            .transparent_signing_modes
            .is_all_individual()
    );
    assert_eq!(envelope.txid(|_| None).unwrap(), tx.txid());
    assert_eq!(
        envelope.auth_digest(|_| None).unwrap(),
        tx.auth_commitment()
    );
    assert_eq!(hex::encode(tx.auth_commitment().as_bytes()), tv.auth_digest);

    // The envelope digest follows the modes too.
    let mut individual = vector_data(GROUPED);
    set_modes(&mut individual, &[Individual; 3]);
    let individual = individual.freeze().unwrap();
    let mut written = Vec::new();
    individual.write(&mut written).unwrap();
    assert_eq!(
        Envelope::read(&written[..])
            .unwrap()
            .auth_digest(|_| None)
            .unwrap(),
        individual.auth_commitment()
    );
}

/// Every variant 0 digest of the transparent inputs of `tx`, as if each signed
/// individually.
fn individual_digests(
    tx: &TransactionData<Verifying>,
    prepared: &V7SignatureHashes<'_, Verifying>,
) -> Vec<[u8; 32]> {
    let bundle = tx.transparent_bundle().unwrap();
    let spent = &bundle.authorization;
    (0..bundle.vin.len())
        .map(|index| {
            let input = TransparentSignableInput::from_parts(
                bundle,
                SighashType::ALL,
                index,
                &spent.script_pubkeys[index],
                &spent.script_pubkeys[index],
                spent.amounts[index],
            )
            .unwrap();
            *prepared
                .signature_hash(&SignableInput::Transparent(input))
                .unwrap()
                .as_ref()
        })
        .collect()
}

#[test]
fn group_digest_matches_the_vector_and_differs_from_other_digests() {
    let tv = &super::vectors::TEST_VECTORS[GROUPED];
    let (_, tx) = verifying_vector(tv);
    #[cfg(all(feature = "std", feature = "circuits"))]
    let before = crate::transaction::sighash_v7::PREFIXES_COMPUTED.get();
    let prepared = V7SignatureHashes::new(&tx).unwrap();
    let group_digest = |positions: &[usize]| {
        prepared
            .transparent_group_signature_hash(SighashType::ALL, positions)
            .map(|digest| *digest.as_ref())
    };

    let digest = group_digest(&GROUPED_POSITIONS).unwrap();
    let expected = tv.sighashes.iter().find(|(label, _)| *label == "g 0,2");
    assert_eq!(Some(hex::encode(digest).as_str()), expected.map(|s| s.1));

    // The sighash variant is hashed first, so no variant 0 digest equals a group digest.
    let individual = individual_digests(&tx, &prepared);
    assert_eq!(individual.len(), 3);
    assert!(!individual.contains(&digest));
    assert_eq!(
        Some(hex::encode(individual[1]).as_str()),
        tv.sighashes
            .iter()
            .find(|(label, _)| *label == "t 1")
            .map(|s| s.1),
        "the input outside the group signs its variant 0 digest"
    );

    // The digest commits to the list of positions.
    let others = [
        group_digest(&[0, 1]).unwrap(),
        group_digest(&[1, 2]).unwrap(),
        group_digest(&[0, 1, 2]).unwrap(),
    ];
    for (i, other) in others.iter().enumerate() {
        assert_ne!(*other, digest);
        assert!(!others[..i].contains(other));
        assert!(!individual.contains(other));
    }

    #[cfg(all(feature = "std", feature = "circuits"))]
    assert_eq!(
        crate::transaction::sighash_v7::PREFIXES_COMPUTED.get() - before,
        1,
        "the group and variant 0 digests share the transaction-wide digests"
    );

    // The one-off entry point computes the same digest.
    let txid_parts = tx.digest(TxIdDigester);
    let signer = SignableInput::V7TransparentGroup {
        hash_type: SighashType::ALL,
        positions: &GROUPED_POSITIONS,
    };
    assert_eq!(
        signature_hash(&tx, &signer, &txid_parts).unwrap().as_ref(),
        &digest
    );
    assert!(
        all_signature_digests(&tx, &txid_parts).contains(&("g 0,2".into(), digest)),
        "the vector generator labels the group digest by its positions"
    );
}

/// The list of positions is canonical: callers that find the inputs of a group in
/// another order must sort them, since any other list is an error.
#[test]
fn group_digest_rejects_invalid_requests() {
    let (_, tx) = verifying_vector(&super::vectors::TEST_VECTORS[GROUPED]);
    let prepared = V7SignatureHashes::new(&tx).unwrap();
    let error = |hash_type, positions: &[usize]| {
        prepared
            .transparent_group_signature_hash(hash_type, positions)
            .err()
    };
    let invalid = Some(SighashError::InvalidGroupPositions);

    assert_eq!(
        error(SighashType::ALL, &[2, 0]),
        invalid,
        "decreasing positions"
    );
    assert_eq!(
        error(SighashType::ALL, &[0, 0]),
        invalid,
        "a repeated position"
    );
    assert_eq!(
        error(SighashType::ALL, &[0, 2, 1]),
        invalid,
        "unsorted positions"
    );
    assert_eq!(error(SighashType::ALL, &[0]), invalid, "a single position");
    assert_eq!(error(SighashType::ALL, &[]), invalid, "no positions");
    assert_eq!(
        error(SighashType::ALL, &[0, 3]),
        Some(SighashError::IndexOutOfRange),
        "a position past the last input"
    );
    for hash_type in [
        SighashType::NONE,
        SighashType::SINGLE,
        SighashType::ALL_ANYONECANPAY,
    ] {
        assert_eq!(
            error(hash_type, &GROUPED_POSITIONS),
            Some(SighashError::UnsupportedHashType(hash_type.encode()))
        );
    }
}

#[test]
fn group_digests_exist_only_in_v7_transactions() {
    let tx = TransactionData::<Authorized>::from_parts_v6(
        BranchId::Nu7_1,
        0,
        BlockHeight::from_u32(0),
        None,
        None,
        None,
        None,
    );
    let txid_parts = tx.digest(TxIdDigester);
    let tx = TransactionData::<Verifying>::from_parts_v6(
        tx.consensus_branch_id(),
        0,
        tx.expiry_height(),
        None,
        None,
        None,
        None,
    );
    let signer = SignableInput::V7TransparentGroup {
        hash_type: SighashType::ALL,
        positions: &GROUPED_POSITIONS,
    };
    assert_eq!(
        signature_hash(&tx, &signer, &txid_parts).err(),
        Some(SighashError::SignerVersionMismatch)
    );
}
