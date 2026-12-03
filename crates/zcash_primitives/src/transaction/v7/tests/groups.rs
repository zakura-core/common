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
    GROUPED, INTERLEAVED_GROUPS, SpentOutputs, Verifying, all_signature_digests, decode_edited,
    position, read_accepting_groups, vector_data, verifying_vector, with_spent_outputs,
};
use crate::transaction::{
    Authorized, Transaction, TransactionData, TxIdDigester,
    sighash::{SighashError, SignableInput, V7SignatureHashes, signature_hash},
    v7::{
        BundleRuleError, BundleType, Envelope, GroupedAuthorization, GroupingInput,
        TransparentGroupError, TransparentSigningMode, TransparentSigningModes,
        transparent_input_groups,
    },
};

use crate::transaction::v7::testing::group_transparent_inputs;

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
    let tx = read_accepting_groups(&bytes).unwrap();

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
            "a first input has no scriptSig",
            vec![input(Group { first: 0 }, 7, true), covered],
            TransparentGroupError::FirstInputHasNoScriptSig { first: 0 },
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
    let cases: [(&str, Edit, TransparentGroupError); 6] = [
        (
            "a first input has no scriptSig",
            |tx| set_input(tx, 0, Script::default(), first_sequence(tx)),
            TransparentGroupError::FirstInputHasNoScriptSig { first: 0 },
        ),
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

/// The first input's four-byte sighashInfo starts the authorizing data, followed by its
/// `scriptSig`: a one-byte length and that many bytes. Decoding rejects the group when
/// that `scriptSig` is replaced by an empty one.
#[test]
fn decoding_rejects_a_group_whose_first_input_has_no_script_sig() {
    const SIGHASH_INFO_LEN: usize = 4;
    let error = decode_edited(GROUPED, |_, _, auths| {
        let i = position(auths, BundleType::TRANSPARENT);
        let script_sig_len = usize::from(auths[i].data[SIGHASH_INFO_LEN]);
        assert!(
            script_sig_len > 0,
            "the vector's first input has a scriptSig"
        );
        auths[i]
            .data
            .splice(SIGHASH_INFO_LEN..=SIGHASH_INFO_LEN + script_sig_len, [0]);
    })
    .expect_err("a first input without a scriptSig");
    assert_eq!(
        bundle_rule(error),
        BundleRuleError::TransparentGroup(TransparentGroupError::FirstInputHasNoScriptSig {
            first: 0
        })
    );
}

/// A signing mode for an input the transaction does not have is rejected wherever the
/// transaction is assembled, whatever its authorization, and when its groups are derived
/// from data that was changed since.
#[test]
fn a_signing_mode_needs_its_input() {
    let no_such_input = TransparentGroupError::NoSuchInput { position: 3 };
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
            fields.clone(),
        )
        .err(),
        Some(BundleRuleError::TransparentGroup(no_such_input))
    );

    // Data whose bundle was replaced after it was checked, and not frozen since.
    let mut unchecked = vector_data(GROUPED);
    unchecked.v7 = Some(fields);
    assert_eq!(unchecked.transparent_input_groups(), Err(no_such_input));
    let without_bundle = unchecked.map_bundles(|_| None, |b| b, |b| b);
    assert_eq!(
        without_bundle.transparent_input_groups(),
        Err(no_such_input)
    );
    assert_eq!(
        bundle_rule(
            without_bundle
                .freeze()
                .expect_err("a mode without its input")
        ),
        BundleRuleError::TransparentGroup(no_such_input)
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
    let tx = read_accepting_groups(&bytes).unwrap();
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

/// The grouped vector with every input given the sequence number of the first, and its
/// inputs grouped as `modes` say: an input that a group covers loses its `scriptSig`.
/// The transactions this returns for different modes differ in authorizing data only, so
/// they share a transaction identifier and their digests differ only by what each
/// digest adds to it.
fn regrouped(modes: &[TransparentSigningMode]) -> TransactionData<Verifying> {
    let tv = &super::vectors::TEST_VECTORS[GROUPED];
    let (_, vector) = verifying_vector(tv);
    let spent = vector
        .transparent_bundle()
        .unwrap()
        .authorization
        .clone_outputs();

    let mut tx = vector_data(GROUPED);
    let sequence = tx.transparent_bundle().unwrap().vin[0].sequence();
    for (position, mode) in modes.iter().enumerate() {
        let script_sig = match mode {
            Group { first } if usize::from(*first) != position => Script::default(),
            _ => non_empty_script_sig(),
        };
        set_input(&mut tx, position, script_sig, sequence);
    }
    set_modes(&mut tx, modes);
    let tx = tx
        .freeze()
        .expect("the modes form groups that satisfy the rules");
    with_spent_outputs(&tx, spent)
}

/// The variant 0 digest of the transparent input of `tx` at `index`.
fn individual_digest(
    tx: &TransactionData<Verifying>,
    prepared: &V7SignatureHashes<'_, Verifying>,
    index: usize,
) -> Result<[u8; 32], SighashError> {
    let bundle = tx.transparent_bundle().unwrap();
    let spent = &bundle.authorization;
    let input = TransparentSignableInput::from_parts(
        bundle,
        SighashType::ALL,
        index,
        &spent.script_pubkeys[index],
        &spent.script_pubkeys[index],
        spent.amounts[index],
    )
    .unwrap();
    prepared
        .signature_hash(&SignableInput::Transparent(input))
        .map(|digest| *digest.as_ref())
}

/// The digest of the group of `tx` at `positions`.
fn group_digest(tx: &TransactionData<Verifying>, positions: &[usize]) -> [u8; 32] {
    *V7SignatureHashes::new(tx)
        .unwrap()
        .transparent_group_signature_hash(SighashType::ALL, positions)
        .unwrap()
        .as_ref()
}

#[test]
fn group_digest_matches_the_vector_and_shares_the_transaction_wide_digests() {
    let tv = &super::vectors::TEST_VECTORS[GROUPED];
    let (_, tx) = verifying_vector(tv);
    #[cfg(all(feature = "std", feature = "circuits", feature = "transparent-inputs"))]
    let before = crate::transaction::sighash_v7::PREFIXES_COMPUTED.get();
    let prepared = V7SignatureHashes::new(&tx).unwrap();
    let expected = |label: &str| tv.sighashes.iter().find(|s| s.0 == label).map(|s| s.1);

    let digest = *prepared
        .transparent_group_signature_hash(SighashType::ALL, &GROUPED_POSITIONS)
        .unwrap()
        .as_ref();
    assert_eq!(Some(hex::encode(digest).as_str()), expected("g 0,2"));
    assert_eq!(
        Some(hex::encode(individual_digest(&tx, &prepared, 1).unwrap()).as_str()),
        expected("t 1"),
        "the input outside the group signs its variant 0 digest"
    );
    #[cfg(all(feature = "std", feature = "circuits", feature = "transparent-inputs"))]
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

/// Transactions that differ only in how their inputs are grouped have the same
/// identifier, and every digest among them is distinct: a group digest differs from each
/// variant 0 digest, since the sighash variant is hashed first, and from the digest of
/// every other list of positions.
#[test]
fn group_digests_differ_by_positions_and_from_variant_0_digests() {
    let individual = regrouped(&[Individual; 3]);
    let prepared = V7SignatureHashes::new(&individual).unwrap();
    let mut digests: Vec<[u8; 32]> = (0..3)
        .map(|index| individual_digest(&individual, &prepared, index).unwrap())
        .collect();

    let groupings: [(&[TransparentSigningMode], &[usize]); 4] = [
        (
            &[Group { first: 0 }, Individual, Group { first: 0 }],
            &[0, 2],
        ),
        (
            &[Group { first: 0 }, Group { first: 0 }, Individual],
            &[0, 1],
        ),
        (
            &[Individual, Group { first: 1 }, Group { first: 1 }],
            &[1, 2],
        ),
        (&[Group { first: 0 }; 3], &[0, 1, 2]),
    ];
    let txid = individual.digest(TxIdDigester);
    for (modes, positions) in groupings {
        let tx = regrouped(modes);
        assert_eq!(
            crate::transaction::txid::to_txid(tx.version(), tx.consensus_branch_id(), &txid),
            crate::transaction::txid::to_txid(
                tx.version(),
                tx.consensus_branch_id(),
                &tx.digest(TxIdDigester)
            ),
            "the grouping {positions:?} does not change the transaction identifier"
        );
        digests.push(group_digest(&tx, positions));
    }
    for (i, digest) in digests.iter().enumerate() {
        assert!(!digests[..i].contains(digest), "digest {i} repeats another");
    }
}

/// A verifier that checks every input on its own, as before groups existed, gets an
/// error for an input in a group, so it rejects the transaction instead of accepting an
/// input that nothing it checked authorizes.
#[test]
fn an_input_in_a_group_has_no_digest_of_its_own() {
    let (_, tx) = verifying_vector(&super::vectors::TEST_VECTORS[GROUPED]);
    let prepared = V7SignatureHashes::new(&tx).unwrap();
    for position in GROUPED_POSITIONS {
        assert_eq!(
            individual_digest(&tx, &prepared, position),
            Err(SighashError::InputInGroup),
            "input {position}"
        );
    }
    assert!(individual_digest(&tx, &prepared, 1).is_ok());

    // The one-off entry point refuses it too.
    let bundle = tx.transparent_bundle().unwrap();
    let spent = &bundle.authorization;
    let input = TransparentSignableInput::from_parts(
        bundle,
        SighashType::ALL,
        0,
        &spent.script_pubkeys[0],
        &spent.script_pubkeys[0],
        spent.amounts[0],
    )
    .unwrap();
    assert_eq!(
        signature_hash(
            &tx,
            &SignableInput::Transparent(input),
            &tx.digest(TxIdDigester)
        )
        .err(),
        Some(SighashError::InputInGroup)
    );
}

/// A group digest exists only for exactly the inputs of a group that the transaction
/// declares.
#[test]
fn group_digest_rejects_positions_that_are_not_a_declared_group() {
    let undeclared = Some(SighashError::UndeclaredGroup);
    let error = |tx: &TransactionData<Verifying>, positions: &[usize]| {
        V7SignatureHashes::new(tx)
            .unwrap()
            .transparent_group_signature_hash(SighashType::ALL, positions)
            .err()
    };

    // Inputs 0 and 2 form a group, and input 1 signs individually.
    let (_, tx) = verifying_vector(&super::vectors::TEST_VECTORS[GROUPED]);
    assert_eq!(error(&tx, &[0, 1, 2]), undeclared, "a superset of a group");
    assert_eq!(
        error(&tx, &[0, 1]),
        undeclared,
        "an input that signs individually in place of a covered input"
    );
    assert_eq!(
        error(&tx, &[1, 2]),
        undeclared,
        "a first position that starts no group"
    );

    // All three inputs form one group.
    let tx = regrouped(&[Group { first: 0 }; 3]);
    assert_eq!(error(&tx, &[0, 2]), undeclared, "a subset of a group");
    assert_eq!(
        error(&tx, &[1, 2]),
        undeclared,
        "a subset of a group without its first input"
    );
    assert_eq!(error(&tx, &[0, 1, 2]), None);

    // No input is in a group.
    let tx = regrouped(&[Individual; 3]);
    assert_eq!(
        error(&tx, &[0, 2]),
        undeclared,
        "inputs that sign individually"
    );

    // Two groups in one transaction: positions that mix them are no group.
    let (_, tx) = verifying_vector(&super::vectors::TEST_VECTORS[INTERLEAVED_GROUPS]);
    assert_eq!(error(&tx, &[1, 3, 5]), None);
    assert_eq!(error(&tx, &[2, 4]), None);
    assert_eq!(
        error(&tx, &[1, 2]),
        undeclared,
        "the first inputs of two groups"
    );
    assert_eq!(
        error(&tx, &[1, 4]),
        undeclared,
        "a first input with an input of another group"
    );
    assert_eq!(
        error(&tx, &[2, 3, 4]),
        undeclared,
        "a group with a stranger"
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
        error(SighashType::ALL, &[0, 2, 2]),
        invalid,
        "a repeated position after the group"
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

/// The number of inputs of the many-input transaction: enough for positions whose
/// two-byte encoding has a non-zero high byte.
const MANY_INPUTS: usize = 600;
/// The groups of the many-input transaction. The first has positions on both sides of
/// 255. The second starts at 258 (`02 01` as two little-endian bytes) and covers 513
/// (`01 02`) and 599 (`57 02`), so both bytes of a first position and of a covered
/// position matter, and swapping them changes the value.
const MANY_INPUTS_GROUPS: [&[usize]; 2] = [&[7, 255, 256, 299], &[258, 513, 599]];
/// The sequence number of every input of the many-input transaction.
const MANY_INPUTS_SEQUENCE: u32 = 0xffff_fffe;
/// The previous transaction that every input of the many-input transaction spends from.
const MANY_INPUTS_PREVIOUS_TXID: [u8; 32] = [0xab; 32];
/// The value of the many-input transaction's output, and of each output it spends.
const MANY_INPUTS_VALUE: u64 = 1_000;
/// The expiry height of the many-input transaction.
const MANY_INPUTS_EXPIRY_HEIGHT: u32 = 3_000_040;

/// The group of the many-input transaction that the input at `position` is in, if any.
fn many_inputs_group(position: usize) -> Option<&'static [usize]> {
    MANY_INPUTS_GROUPS
        .into_iter()
        .find(|group| group.contains(&position))
}

/// A transaction with [`MANY_INPUTS`] transparent inputs that form
/// [`MANY_INPUTS_GROUPS`], and the value and script public key of the output that each
/// input spends.
fn many_input_tx() -> (Transaction, SpentOutputs) {
    use ::transparent::bundle::{Authorized as TransparentAuthorized, Bundle, OutPoint, TxOut};
    use zcash_protocol::value::{ZatBalance, Zatoshis};

    let vin = (0..MANY_INPUTS)
        .map(|position| {
            let covered = many_inputs_group(position).is_some_and(|group| group[0] != position);
            TxIn::from_parts(
                OutPoint::new(MANY_INPUTS_PREVIOUS_TXID, u32::try_from(position).unwrap()),
                match covered {
                    true => Script::default(),
                    false => non_empty_script_sig(),
                },
                MANY_INPUTS_SEQUENCE,
            )
        })
        .collect();
    let modes = (0..MANY_INPUTS).map(|position| match many_inputs_group(position) {
        Some(group) => Group {
            first: u16::try_from(group[0]).unwrap(),
        },
        None => Individual,
    });
    let value = Zatoshis::const_from_u64(MANY_INPUTS_VALUE);
    let mut fields = vector_data(GROUPED).v7_fields().unwrap().clone();
    fields.transparent_signing_modes = modes.collect();
    fields.value_deltas.transparent = ZatBalance::zero();
    fields.value_deltas.fee = ZatBalance::zero();
    let tx = TransactionData::<Authorized>::from_parts_v7(
        BranchId::Nu7_1,
        0,
        BlockHeight::from_u32(MANY_INPUTS_EXPIRY_HEIGHT),
        Some(Bundle {
            vin,
            vout: vec![TxOut::new(value, non_empty_script_sig())],
            authorization: TransparentAuthorized,
        }),
        None,
        None,
        None,
        fields,
    )
    .unwrap()
    .freeze()
    .unwrap();
    let spent = SpentOutputs {
        reads: Default::default(),
        amounts: vec![value; MANY_INPUTS],
        // Each output has its own script, which only its position tells apart.
        script_pubkeys: (0..MANY_INPUTS)
            .map(|position| {
                let [low, high] = u16::try_from(position).unwrap().to_le_bytes();
                Script(zcash_script::script::Code(vec![low, high]))
            })
            .collect(),
    };
    (tx, spent)
}

/// A BLAKE2b-256 hash with a 16-byte personalization, as every ZIP 248 digest is.
fn blake2b_256(personalization: &[u8; 16], data: &[u8]) -> [u8; 32] {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(personalization)
        .hash(data)
        .as_bytes()
        .try_into()
        .expect("the hash length is 32 bytes")
}

/// A personalization that ends with the consensus branch ID, as those of the transaction
/// identifier and the authorizing data commitment do.
fn branch_personalization(prefix: &[u8; 12]) -> [u8; 16] {
    let mut personalization = [0; 16];
    personalization[..12].copy_from_slice(prefix);
    personalization[12..].copy_from_slice(&u32::from(BranchId::Nu7_1).to_le_bytes());
    personalization
}

/// Recomputes the identifier, the authorizing data commitment and both group digests of
/// a transaction whose positions need both of their two bytes, by a straight-line reading
/// of ZIP 248 and of the definition of sighash variant 1. From the library it takes only
/// the 20 bytes of the common fields that start the encoding, and the constants above.
#[test]
fn many_input_digests_match_a_straight_line_computation() {
    let (tx, spent) = many_input_tx();
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();

    // The transaction and its groups survive encoding, and both digest paths agree.
    let decoded = read_accepting_groups(&bytes).unwrap();
    assert_eq!(decoded.v7_fields(), tx.v7_fields());
    let groups = decoded.transparent_input_groups().unwrap();
    assert_eq!(
        groups.iter().map(|g| g.positions()).collect::<Vec<_>>(),
        MANY_INPUTS_GROUPS
    );
    assert_eq!(
        Envelope::read(&bytes[..])
            .unwrap()
            .auth_digest(|_| None)
            .unwrap(),
        tx.auth_commitment()
    );

    let script_sig = non_empty_script_sig().0.0;
    let position_bytes = |position: usize| u16::try_from(position).unwrap().to_le_bytes();

    // T.3.0: the transparent effects, from each input's previous output and sequence
    // number and from the single output.
    let mut prevouts = Vec::new();
    let mut sequences = Vec::new();
    for position in 0..MANY_INPUTS {
        prevouts.extend(MANY_INPUTS_PREVIOUS_TXID);
        prevouts.extend(u32::try_from(position).unwrap().to_le_bytes());
        sequences.extend(MANY_INPUTS_SEQUENCE.to_le_bytes());
    }
    let mut outputs = MANY_INPUTS_VALUE.to_le_bytes().to_vec();
    outputs.push(u8::try_from(script_sig.len()).unwrap());
    outputs.extend(&script_sig);
    let transparent_effects = blake2b_256(
        b"ZTxIdTranspaHash",
        &[
            blake2b_256(b"ZTxIdPrevoutHash", &prevouts),
            blake2b_256(b"ZTxIdSequencHash", &sequences),
            blake2b_256(b"ZTxIdOutputsHash", &outputs),
        ]
        .concat(),
    );
    // The transaction identifier: the common fields, no value pool deltas since the
    // inputs spend exactly what the output pays, and the transparent bundle (type 0,
    // variant 0) as the only effecting bundle.
    let txid = blake2b_256(
        &branch_personalization(b"ZcashTxHash_"),
        &[
            blake2b_256(b"ZTxIdHeadersHash", &bytes[..20]),
            blake2b_256(b"ZTxIdVPDeltaHash", &[]),
            blake2b_256(
                b"ZTxIdEffBnd_Hash",
                &[&[0x00, 0x00][..], &transparent_effects].concat(),
            ),
        ]
        .concat(),
    );
    assert_eq!(tx.txid().as_ref(), &txid);

    // A.1.0: each input's sighashInfo field and scriptSig.
    let mut transparent_auth = Vec::new();
    for position in 0..MANY_INPUTS {
        match many_inputs_group(position) {
            // sizeSighashInfo 3, sighashVariant 1, then the first input's position.
            Some(group) => {
                transparent_auth.extend([0x03, 0x01]);
                transparent_auth.extend(position_bytes(group[0]));
                match group[0] == position {
                    true => {
                        transparent_auth.push(u8::try_from(script_sig.len()).unwrap());
                        transparent_auth.extend(&script_sig);
                    }
                    false => transparent_auth.push(0x00),
                }
            }
            // sizeSighashInfo 1, sighashVariant 0.
            None => {
                transparent_auth.extend([0x01, 0x00]);
                transparent_auth.push(u8::try_from(script_sig.len()).unwrap());
                transparent_auth.extend(&script_sig);
            }
        }
    }
    let auth_commitment = blake2b_256(
        &branch_personalization(b"ZTxAuthHash_"),
        &blake2b_256(
            b"ZTxAuthBnd__Hash",
            &[
                &[0x00, 0x00][..],
                &blake2b_256(b"ZTxAuthTransHash", &transparent_auth),
            ]
            .concat(),
        ),
    );
    assert_eq!(tx.auth_commitment().as_bytes(), &auth_commitment);

    // The group message: sighash variant 1, the identifier, the two spent-output
    // digests, the transparent bundle's type and variant, the number of positions, and
    // each position.
    let mut amounts = Vec::new();
    let mut script_pubkeys = Vec::new();
    for position in 0..MANY_INPUTS {
        amounts.extend(MANY_INPUTS_VALUE.to_le_bytes());
        // Each spent script is its position's two bytes, after its one-byte length.
        script_pubkeys.push(0x02);
        script_pubkeys.extend(position_bytes(position));
    }
    let verifying = with_spent_outputs(&tx, spent);
    for group in MANY_INPUTS_GROUPS {
        let mut message = vec![0x01];
        message.extend(txid);
        message.extend(blake2b_256(b"ZTxTrAmountsHash", &amounts));
        message.extend(blake2b_256(b"ZTxTrScriptsHash", &script_pubkeys));
        message.extend([0x00, 0x00]);
        message.extend(position_bytes(group.len()));
        for position in group {
            message.extend(position_bytes(*position));
        }
        assert_eq!(
            group_digest(&verifying, group),
            blake2b_256(b"ZcashSigHash_v7_", &message),
            "the group {group:?}"
        );
    }
}

/// Decoding enforces the two-byte limits of the group message: on the position of an
/// input in a group, and on the number of inputs of a group.
#[test]
fn decoding_rejects_groups_past_the_two_byte_limits() {
    use ::transparent::bundle::{Authorized as TransparentAuthorized, Bundle, OutPoint, TxOut};
    use zcash_protocol::value::Zatoshis;

    let past_range = usize::from(u16::MAX) + 1;
    // Encodes a transaction with `inputs` transparent inputs, all in one group that the
    // first input starts, except those at `individual`. It is not frozen, which would
    // reject it, so that decoding is what meets it.
    let encode = |inputs: usize, individual: &[usize]| {
        let vin = (0..inputs)
            .map(|position| {
                TxIn::from_parts(
                    OutPoint::new([0xcd; 32], u32::try_from(position).unwrap()),
                    match position == 0 || individual.contains(&position) {
                        true => non_empty_script_sig(),
                        false => Script::default(),
                    },
                    0,
                )
            })
            .collect();
        let mut fields = vector_data(GROUPED).v7_fields().unwrap().clone();
        fields.transparent_signing_modes = (0..inputs)
            .map(|position| match individual.contains(&position) {
                true => Individual,
                false => Group { first: 0 },
            })
            .collect();
        let tx = TransactionData::<Authorized>::from_parts_v7(
            BranchId::Nu7_1,
            0,
            BlockHeight::from_u32(3_000_040),
            Some(Bundle {
                vin,
                vout: vec![TxOut::new(
                    Zatoshis::const_from_u64(1_000),
                    non_empty_script_sig(),
                )],
                authorization: TransparentAuthorized,
            }),
            None,
            None,
            None,
            fields,
        )
        .unwrap();
        let mut bytes = Vec::new();
        crate::transaction::v7::transaction::write(&tx, &mut bytes).unwrap();
        bytes
    };
    let decode = |bytes: Vec<u8>| {
        TransactionData::read_with_grouped_authorization(
            &bytes[..],
            BranchId::Nu7_1,
            GroupedAuthorization::Accepted,
        )
    };

    // Every position that fits in two bytes is in the group: one more input than its
    // two-byte count can state.
    assert_eq!(
        bundle_rule(decode(encode(past_range, &[])).expect_err("a group that is too large")),
        BundleRuleError::TransparentGroup(TransparentGroupError::TooManyInputs { first: 0 })
    );
    // The largest group decodes.
    let largest = decode(encode(past_range, &[1])).unwrap();
    assert_eq!(
        largest.transparent_input_groups().unwrap()[0]
            .positions()
            .len(),
        usize::from(u16::MAX)
    );
    // An input in a group at the first position that does not fit in two bytes.
    assert_eq!(
        bundle_rule(
            decode(encode(past_range + 1, &[1])).expect_err("a position that is too large")
        ),
        BundleRuleError::TransparentGroup(TransparentGroupError::PositionOutOfRange {
            position: past_range
        })
    );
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

/// The opcode `OP_1`, alone a script that anyone can spend: it asks for no signature.
const OP_1: u8 = 0x51;

/// The smallest transaction with a group: two inputs, of which the first authorizes
/// both, and one output.
fn minimal_grouped_tx() -> Transaction {
    grouped_tx(
        vec![(MANY_INPUTS_SEQUENCE, vec![OP_1]); 2],
        &[Group { first: 0 }; 2],
    )
}

/// A transaction with one input for each `(sequence number, scriptSig)` of `inputs` and
/// one output, whose inputs have `modes`.
fn grouped_tx(inputs: Vec<(u32, Vec<u8>)>, modes: &[TransparentSigningMode]) -> Transaction {
    let mut tx = ungrouped_data(inputs);
    for (position, mode) in modes.iter().enumerate() {
        if matches!(mode, Group { first } if usize::from(*first) != position) {
            let sequence = tx.transparent_bundle().unwrap().vin[position].sequence();
            set_input(&mut tx, position, Script::default(), sequence);
        }
    }
    set_modes(&mut tx, modes);
    tx.freeze().unwrap()
}

/// Transaction data with one input for each `(sequence number, scriptSig)` of `inputs`
/// and one output, whose inputs all sign individually.
fn ungrouped_data(inputs: Vec<(u32, Vec<u8>)>) -> TransactionData<Authorized> {
    use ::transparent::bundle::{Authorized as TransparentAuthorized, Bundle, OutPoint, TxOut};
    use zcash_protocol::value::Zatoshis;

    let vin = inputs
        .into_iter()
        .zip(0..)
        .map(|((sequence, script_sig), n)| {
            TxIn::from_parts(
                OutPoint::new(MANY_INPUTS_PREVIOUS_TXID, n),
                Script(zcash_script::script::Code(script_sig)),
                sequence,
            )
        })
        .collect();
    TransactionData::<Authorized>::from_parts_v7(
        BranchId::Nu7_1,
        0,
        BlockHeight::from_u32(MANY_INPUTS_EXPIRY_HEIGHT),
        Some(Bundle {
            vin,
            vout: vec![TxOut::new(
                Zatoshis::const_from_u64(MANY_INPUTS_VALUE),
                non_empty_script_sig(),
            )],
            authorization: TransparentAuthorized,
        }),
        None,
        None,
        None,
        crate::transaction::v7::V7Fields::default(),
    )
    .unwrap()
}

fn encoded(tx: &Transaction) -> Vec<u8> {
    let mut bytes = Vec::new();
    tx.write(&mut bytes).unwrap();
    bytes
}

/// Asserts that the decoders that take no choice reject `bytes` because a transparent
/// input is in a group, and that asking to reject does the same.
fn assert_default_decoding_rejects_groups(bytes: &[u8], name: &str) {
    let rejected = BundleRuleError::GroupedAuthorizationRejected;
    assert_eq!(
        bundle_rule(Transaction::read(bytes, BranchId::Nu7_1).expect_err(name)),
        rejected,
        "{name}"
    );
    assert_eq!(
        bundle_rule(TransactionData::read(bytes, BranchId::Nu7_1).expect_err(name)),
        rejected,
        "{name}"
    );
    assert_eq!(
        bundle_rule(
            Transaction::read_with_grouped_authorization(
                bytes,
                BranchId::Nu7_1,
                GroupedAuthorization::Rejected
            )
            .expect_err(name)
        ),
        rejected,
        "{name}"
    );
}

/// A caller that does not ask for groups never decodes one, so a verifier that knows
/// nothing about them behaves as it did before they existed.
#[test]
fn default_decoding_rejects_transactions_with_groups() {
    for index in [GROUPED, INTERLEAVED_GROUPS] {
        let tv = &super::vectors::TEST_VECTORS[index];
        assert_default_decoding_rejects_groups(&hex::decode(tv.tx.as_bytes()).unwrap(), tv.bundles);
    }
    assert_default_decoding_rejects_groups(
        &encoded(&minimal_grouped_tx()),
        "the minimal transaction with a group",
    );
    assert_default_decoding_rejects_groups(
        &encoded(&many_input_tx().0),
        "a transaction with groups past position 255",
    );

    // The same inputs, each signing individually, decode by default.
    let individual = grouped_tx(
        vec![(MANY_INPUTS_SEQUENCE, vec![OP_1]); 2],
        &[Individual; 2],
    );
    let decoded = Transaction::read(&encoded(&individual)[..], BranchId::Nu7_1).unwrap();
    assert_eq!(decoded.txid(), minimal_grouped_tx().txid());
}

/// A block with `transactions` after a v7 coinbase transaction, encoded, and the network
/// whose consensus branch at the coinbase's height is the transactions'.
fn encoded_block(
    transactions: &[&Transaction],
) -> (Vec<u8>, zcash_protocol::local_consensus::LocalNetwork) {
    use crate::block::{BlockHash, BlockHeaderData};
    use zcash_protocol::{encoding::CompactSize, local_consensus::LocalNetwork};

    let at_genesis = Some(BlockHeight::from_u32(1));
    let network = LocalNetwork {
        overwinter: at_genesis,
        sapling: at_genesis,
        blossom: at_genesis,
        heartwood: at_genesis,
        canopy: at_genesis,
        nu5: at_genesis,
        nu6: at_genesis,
        nu6_1: at_genesis,
        nu6_2: at_genesis,
        nu6_3: at_genesis,
        nu7: at_genesis,
        nu7_1: at_genesis,
    };
    let coinbase = super::vectors::TEST_VECTORS
        .iter()
        .map(|tv| hex::decode(tv.tx.as_bytes()).unwrap())
        .find(|tx| read_accepting_groups(tx).unwrap().is_coinbase())
        .expect("the vectors include a coinbase transaction");
    // Block decoding checks nothing of the header but its encoding.
    let header = BlockHeaderData {
        version: 4,
        prev_block: BlockHash([0; 32]),
        merkle_root: [0; 32],
        final_sapling_root: [0; 32],
        time: 0,
        bits: 0,
        nonce: [0; 32],
        solution: Vec::new(),
    }
    .freeze()
    .unwrap();

    let mut block = Vec::new();
    header.write(&mut block).unwrap();
    CompactSize::write(&mut block, 1 + transactions.len()).unwrap();
    block.extend_from_slice(&coinbase);
    for tx in transactions {
        tx.write(&mut block).unwrap();
    }
    (block, network)
}

/// Block decoding reads its transactions with the decoder that takes no choice, so a
/// block with a transaction that has a group is rejected, for that reason, and the same
/// block is decoded when the inputs of that transaction each sign individually.
#[test]
fn block_decoding_rejects_a_transaction_with_a_group() {
    use crate::block::Block;

    let inputs = vec![(MANY_INPUTS_SEQUENCE, vec![OP_1]); 2];
    let individual = grouped_tx(inputs.clone(), &[Individual; 2]);
    let grouped = grouped_tx(inputs, &[Group { first: 0 }; 2]);
    assert!(!grouped.transparent_input_groups().unwrap().is_empty());

    let (block, network) = encoded_block(&[&individual]);
    let decoded = Block::read(&block[..], &network).unwrap();
    assert_eq!(decoded.vtx().len(), 2);
    assert_eq!(decoded.vtx().last().txid(), individual.txid());

    let (block, network) = encoded_block(&[&grouped]);
    assert_eq!(
        bundle_rule(Block::read(&block[..], &network).expect_err("a block with a group")),
        BundleRuleError::GroupedAuthorizationRejected,
    );
    // A group anywhere among the block's transactions is enough.
    let (block, network) = encoded_block(&[&individual, &grouped]);
    assert_eq!(
        bundle_rule(Block::read(&block[..], &network).expect_err("a block with a group")),
        BundleRuleError::GroupedAuthorizationRejected,
    );
}

#[test]
fn decoding_that_accepts_groups_round_trips_them() {
    let vectors = [GROUPED, INTERLEAVED_GROUPS]
        .map(|index| hex::decode(super::vectors::TEST_VECTORS[index].tx.as_bytes()).unwrap());
    for bytes in vectors.into_iter().chain([encoded(&minimal_grouped_tx())]) {
        let tx = read_accepting_groups(&bytes).unwrap();
        assert!(!tx.transparent_input_groups().unwrap().is_empty());
        assert_eq!(encoded(&tx), bytes);
        let data = TransactionData::read_with_grouped_authorization(
            &bytes[..],
            BranchId::Nu7_1,
            GroupedAuthorization::Accepted,
        )
        .unwrap();
        assert_eq!(data.v7_fields(), tx.v7_fields());
    }
}

/// A signature checker that counts the signature checks a script asks for, and fails
/// them all.
struct CountingChecker {
    checks: core::cell::Cell<usize>,
}

impl zcash_script::interpreter::SignatureChecker for CountingChecker {
    fn check_sig(
        &self,
        _script_sig: &zcash_script::signature::Decoded,
        _vch_pub_key: &[u8],
        _script_code: &zcash_script::script::Code,
    ) -> bool {
        self.checks.set(self.checks.get() + 1);
        false
    }

    fn check_lock_time(&self, _lock_time: i64) -> bool {
        false
    }
}

/// Why decoding must reject groups by default. The refusal of a single input's digest
/// stops only a verifier that asks for one, and a script without a signature check never
/// asks: every input of this group spends an output that anyone can spend, so a verifier
/// that runs each input's script on its own accepts them all without requesting a digest.
#[test]
fn the_digest_refusal_does_not_reach_scripts_without_a_signature_check() {
    let tx = minimal_grouped_tx();
    let anyone_can_spend = vec![OP_1];
    let checker = CountingChecker {
        checks: Default::default(),
    };
    for txin in &tx.transparent_bundle().unwrap().vin {
        let script = zcash_script::script::Raw::from_raw_parts(
            txin.script_sig().0.0.clone(),
            anyone_can_spend.clone(),
        );
        assert_eq!(
            script
                .eval(zcash_script::interpreter::Flags::empty(), &checker)
                .ok(),
            Some(true),
            "each input's script succeeds on its own"
        );
    }
    assert_eq!(checker.checks.get(), 0, "no script asked for a digest");

    // Had a script asked, the digest would have been refused.
    let spent = SpentOutputs {
        reads: Default::default(),
        amounts: vec![zcash_protocol::value::Zatoshis::const_from_u64(MANY_INPUTS_VALUE); 2],
        script_pubkeys: vec![Script(zcash_script::script::Code(anyone_can_spend)); 2],
    };
    let verifying = with_spent_outputs(&tx, spent);
    let prepared = V7SignatureHashes::new(&verifying).unwrap();
    for position in 0..2 {
        assert_eq!(
            individual_digest(&verifying, &prepared, position),
            Err(SighashError::InputInGroup)
        );
    }

    // What protects such a verifier is that it never decodes the transaction.
    assert_default_decoding_rejects_groups(&encoded(&tx), "the minimal transaction with a group");
}

/// The most inputs of an arbitrary transaction with groups.
const MAX_ARB_INPUTS: usize = 12;
/// The largest group label of an arbitrary transaction with groups; see
/// [`group_transparent_inputs`].
const MAX_ARB_LABEL: u8 = 3;
/// The label that the two inputs chosen to form a group are given.
const FORCED_LABEL: u8 = 1;

proptest::prop_compose! {
    /// An arbitrary transaction with at least one group of transparent inputs, and the
    /// transaction with the same effects whose inputs all sign individually, each with
    /// the `scriptSig` it had before the groups were formed.
    fn arb_grouped_and_individual()(
        inputs in proptest::collection::vec(
            (proptest::prelude::any::<u32>(), proptest::collection::vec(proptest::prelude::any::<u8>(), 1..20)),
            2..=MAX_ARB_INPUTS,
        ),
        mut labels in proptest::collection::vec(0..=MAX_ARB_LABEL, MAX_ARB_INPUTS),
        one in proptest::prelude::any::<proptest::sample::Index>(),
        other in proptest::prelude::any::<proptest::sample::Index>(),
    ) -> (Transaction, Transaction) {
        // Two distinct inputs share a label, so that there is always a group.
        let one = one.index(inputs.len());
        let other = (one + 1 + other.index(inputs.len() - 1)) % inputs.len();
        labels[one] = FORCED_LABEL;
        labels[other] = FORCED_LABEL;

        let mut grouped = ungrouped_data(inputs.clone());
        group_transparent_inputs(&mut grouped, &labels);
        let grouped = grouped.freeze().unwrap();

        // Forming groups changes sequence numbers, which are effects, so the individual
        // transaction keeps them, and takes back only the scriptSigs.
        let sequences = grouped.transparent_bundle().unwrap().vin.iter().map(|txin| txin.sequence());
        let individual = ungrouped_data(
            sequences.zip(inputs).map(|(sequence, (_, script_sig))| (sequence, script_sig)).collect(),
        )
        .freeze()
        .unwrap();
        (grouped, individual)
    }
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(64))]

    /// A transaction with groups round-trips through the decoder that accepts them, its
    /// typed digests equal those computed from its bytes alone, and its identifier is
    /// that of the same transaction with every input signing individually.
    #[test]
    fn transactions_with_groups_round_trip((grouped, individual) in arb_grouped_and_individual()) {
        use proptest::prelude::*;

        prop_assert!(!grouped.transparent_input_groups().unwrap().is_empty());
        let bytes = encoded(&grouped);
        let decoded = read_accepting_groups(&bytes).unwrap();
        prop_assert_eq!(decoded.v7_fields(), grouped.v7_fields());
        prop_assert_eq!(decoded.transparent_bundle(), grouped.transparent_bundle());
        prop_assert_eq!(decoded.txid(), grouped.txid());
        prop_assert_eq!(decoded.auth_commitment(), grouped.auth_commitment());
        prop_assert_eq!(&encoded(&decoded), &bytes);
        prop_assert_eq!(
            decoded.transparent_input_groups().unwrap(),
            grouped.transparent_input_groups().unwrap()
        );

        let envelope = Envelope::read(&bytes[..]).unwrap();
        prop_assert_eq!(envelope.txid(|_| None).unwrap(), grouped.txid());
        prop_assert_eq!(envelope.auth_digest(|_| None).unwrap(), grouped.auth_commitment());

        prop_assert_eq!(
            bundle_rule(Transaction::read(&bytes[..], BranchId::Nu7_1).unwrap_err()),
            BundleRuleError::GroupedAuthorizationRejected
        );

        prop_assert_eq!(individual.txid(), grouped.txid());
        prop_assert_ne!(individual.auth_commitment(), grouped.auth_commitment());
        prop_assert!(Transaction::read(&encoded(&individual)[..], BranchId::Nu7_1).is_ok());
    }
}

/// The arbitrary transactions with groups include those the property is meant to cover:
/// several groups, groups that interleave, and groups that do not start at the first
/// input.
#[test]
fn arbitrary_transactions_with_groups_cover_the_interesting_shapes() {
    use proptest::{
        strategy::{Strategy, ValueTree},
        test_runner::TestRunner,
    };

    /// The number of transactions sampled, enough for each shape to appear.
    const SAMPLES: usize = 64;
    let mut runner = TestRunner::deterministic();
    let (mut several, mut interleaved, mut later_first) = (false, false, false);
    for _ in 0..SAMPLES {
        let (grouped, _) = arb_grouped_and_individual()
            .new_tree(&mut runner)
            .unwrap()
            .current();
        let groups = grouped.transparent_input_groups().unwrap();
        assert!(!groups.is_empty(), "every sample has a group");
        several |= groups.len() > 1;
        later_first |= groups.iter().any(|group| group.first() != 0);
        // The groups are in the order of their first inputs.
        interleaved |= groups
            .windows(2)
            .any(|pair| pair[1].first() < *pair[0].positions().last().expect("a group has inputs"));
    }
    assert!(several, "a sample has several groups");
    assert!(interleaved, "a sample has interleaved groups");
    assert!(
        later_first,
        "a sample has a group that starts after the first input"
    );
}
