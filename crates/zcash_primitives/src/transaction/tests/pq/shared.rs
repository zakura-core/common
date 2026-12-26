// Shared authorization of post-quantum inputs (sighash variant 1): from NU9, the script
// and signatures of the first PQ input authorize every PQ input of a v7 transaction, each
// later input carrying an empty script. These tests build signed shared spends by hand
// and check them through `prepare_pq_inputs`, `PreparedPqInputs::verify` and
// `check_v7_transaction_rules`.

use alloc::vec::Vec;

use blake2b_simd::Params;
use sha2::{Digest, Sha256};

use super::{
    CONTEXT, Fixture, PARAMETERS, authorized, install_input, install_input_at, pq_digest, program,
    pushed, set_pq_input, slots, spend_null_fail, threshold_program, v7_transaction,
};
use crate::transaction::{
    Transaction,
    pq::PqInputError,
    sighash::V7SignatureHashes,
    tests::TestTransparentAuth,
    v7::{BundleId, Envelope, PqSighashVariant, PqTxOut, SharedPqError, TransactionRuleError},
};
use transparent::{
    address::Script,
    bundle::{OutPoint, TxIn, TxOut},
    pq::{
        bonsai::{self as crypto, SigningKey},
        output::PqOutput,
    },
};
use zcash_protocol::{
    consensus::BranchId,
    encoding::CompactSize,
    value::{ZatBalance, Zatoshis},
};
use zcash_script::{pq as pq_script, script::Code};

fn key(seed: u8) -> SigningKey {
    SigningKey::from_seed(crypto::KeyMode::Regular, &[seed; crypto::SEED_BYTES])
}

/// The fixture of [`v7_transaction`] in the NU9 branch, with its `inputs` PQ inputs, each
/// spending a 100-zatoshi coin committing to `body`, sharing one authorization. Every
/// input's script is still empty.
fn shared(body: &Code, inputs: u32) -> Fixture {
    let mut tx = v7_transaction(body, inputs);
    tx.branch = BranchId::Nu9.into();
    set_variant(&mut tx, PqSighashVariant::Shared);
    tx
}

fn set_variant(tx: &mut Fixture, variant: PqSighashVariant) {
    tx.pq = tx
        .pq
        .take()
        .map(|parts| parts.with_sighash_variant(variant));
}

/// Gives the first input the arguments `arguments` makes from the shared digest, then the
/// pushed body.
fn authorize(tx: &mut Fixture, body: &Code, arguments: impl FnOnce(&[u8; 32]) -> Vec<u8>) {
    let digest = pq_digest(tx, 0);
    install_input(tx, &[arguments(&digest), pushed(&body.0)].concat());
}

/// One signature by `key` over the shared digest, then the body.
fn sign_single(tx: &mut Fixture, key: &SigningKey, body: &Code) {
    authorize(tx, body, |digest| {
        pushed(&key.sign(digest, CONTEXT).unwrap())
    });
}

fn signature(key: &SigningKey, digest: &[u8; 32]) -> Vec<u8> {
    key.sign(digest, CONTEXT).unwrap()
}

/// Prepares the fixture and verifies every PQ input, the last first, checking that every
/// input gets the same verdict, and returns it.
fn verify_all(tx: &Fixture) -> Result<(), PqInputError> {
    verify_all_on(tx, &[], &tx.spent)
}

fn verify_all_on(tx: &Fixture, legacy: &[TxOut], pq: &[PqTxOut]) -> Result<(), PqInputError> {
    let prepared = tx.prepare_pq_inputs(legacy, &tx.paired_with_prevouts(pq))?;
    let count = tx.pq_parts().unwrap().inputs().len();
    let verdicts: Vec<_> = (0..count)
        .rev()
        .map(|index| prepared.verify(index))
        .collect();
    assert!(
        verdicts.windows(2).all(|pair| pair[0] == pair[1]),
        "the inputs got different verdicts: {verdicts:?}"
    );
    assert_eq!(prepared.verify(count), Err(PqInputError::MissingInput));
    // Verifying the whole transaction at once gives the same verdict, named on the first
    // input, from a fresh preparation that has computed nothing yet.
    let whole = tx
        .prepare_pq_inputs(legacy, &tx.paired_with_prevouts(pq))?
        .verify_all();
    assert_eq!(whole, verdicts[0].clone().map_err(|error| (0, error)));
    verdicts[0].clone()
}

/// What a non-empty signature that does not verify does to a single-key spend.
fn null_fail() -> PqInputError {
    PqInputError::Output(spend_null_fail().unwrap_err())
}

fn shared_error(error: SharedPqError) -> PqInputError {
    PqInputError::SharedAuthorization(error)
}

fn rule_error(error: SharedPqError) -> TransactionRuleError {
    TransactionRuleError::SharedPqAuthorization(error)
}

/// One `TransparentInputAuth` record: a `sighashInfo` of `sighash_info`, then the
/// length-prefixed script.
fn record(sighash_info: &[u8], script: &[u8]) -> Vec<u8> {
    let mut record = sighash_info.to_vec();
    CompactSize::write(&mut record, script.len()).unwrap();
    record.extend_from_slice(script);
    record
}

/// The fixture on the wire, with its transparent authorizing data replaced by `records`,
/// read back. Without legacy inputs that data is exactly the PQ inputs' records.
fn read_with_records(tx: &Fixture, records: &[Vec<u8>]) -> corez::io::Result<Transaction> {
    let mut wire = Vec::new();
    authorized(tx).write(&mut wire).unwrap();
    let (header, deltas, effects, mut auths) = Envelope::read(&wire[..]).unwrap().into_parts();
    auths
        .iter_mut()
        .find(|bundle| bundle.bundle == BundleId::TRANSPARENT)
        .unwrap()
        .data = records.concat();
    let mut edited = Vec::new();
    Envelope::new(header, deltas, effects, auths)
        .unwrap()
        .write(&mut edited)
        .unwrap();
    Transaction::read(&edited[..], BranchId::Nu9)
}

/// The payload of `bundle` in the fixture's wire encoding: its effecting data, or its
/// authorizing data.
fn payload(tx: &Fixture, authorizing: bool) -> Vec<u8> {
    let mut wire = Vec::new();
    authorized(tx).write(&mut wire).unwrap();
    let envelope = Envelope::read(&wire[..]).unwrap();
    let bundle = if authorizing {
        envelope.auth_bundle(crate::transaction::v7::BundleType::TRANSPARENT)
    } else {
        envelope.effect_bundle(crate::transaction::v7::BundleType::TRANSPARENT)
    };
    bundle.unwrap().data.clone()
}

#[test]
fn shared_sighash_info_preserves_the_wire_bytes_and_requires_a_pq_input() {
    use crate::transaction::v7::sighash_info::SighashInfo;

    let shared = SighashInfo::read(&[1, 1][..]).unwrap();
    assert_eq!(shared, SighashInfo::Shared);
    assert_eq!(shared.field_encoding(), &[1, 1]);
    assert_eq!(shared.pq_variant().unwrap(), PqSighashVariant::Shared);
    assert!(shared.require_v0().is_err());

    // Unknown variants and associated data still contribute their exact bytes
    // to the authorizing digest, even though typed inputs reject them.
    for bytes in [&[1, 2][..], &[2, 1, 0], &[2, 0, 1]] {
        let other = SighashInfo::read(bytes).unwrap();
        assert_eq!(other.field_encoding(), bytes);
        assert!(other.pq_variant().is_err());
        assert!(other.require_v0().is_err());
    }
}

#[test]
fn shared_spends_verify_from_two_inputs_through_large_consolidations() {
    let key = key(3);
    let body = program(&key.public_key());
    for count in [2, 512, 513, 7_250] {
        let mut tx = shared(&body, u32::try_from(count).unwrap());
        sign_single(&mut tx, &key, &body);
        assert_eq!(tx.check_v7_transaction_rules(), Ok(()), "{count} inputs");
        let prepared = tx
            .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .unwrap();
        let expected = pq_digest(&tx, 0);
        let parsed = authorized(&tx);
        assert_eq!(
            parsed.check_v7_transaction_rules(),
            Ok(()),
            "{count} inputs"
        );
        drop(parsed);
        drop(tx);
        assert_eq!(prepared.input_digest(count - 1), Some(expected));
        assert_eq!(prepared.input_digest(count), None);
        assert_eq!(prepared.verify(count), Err(PqInputError::MissingInput));
        assert_eq!(prepared.verify(count - 1), Ok(()));
        assert_eq!(prepared.verify_all(), Ok(()));
    }
}

#[test]
fn a_single_input_cannot_share() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 1);
    sign_single(&mut tx, &key, &body);
    let error = SharedPqError::InputCount(1);
    assert_eq!(tx.check_v7_transaction_rules(), Err(rule_error(error)));
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );
}

#[test]
fn individual_spends_also_allow_large_input_lists() {
    let anyone = Code(vec![0x51]);
    let mut tx = v7_transaction(&anyone, 513);
    tx.branch = BranchId::Nu9.into();
    for index in 0..513 {
        install_input_at(&mut tx, index, &pushed(&anyone.0));
    }
    assert_eq!(verify_all(&tx), Ok(()));
}

/// Verifying the whole transaction checks each individually authorized input and names
/// the first that fails.
#[test]
fn verifying_every_individual_input_names_the_first_that_fails() {
    let anyone = Code(vec![0x51]);
    let mut tx = v7_transaction(&anyone, 3);
    for index in [0, 2] {
        install_input_at(&mut tx, index, &pushed(&anyone.0));
    }
    let prepared = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
        .unwrap();
    let failure = prepared.verify(1).unwrap_err();
    assert_eq!(prepared.verify_all(), Err((1, failure)));

    install_input_at(&mut tx, 1, &pushed(&anyone.0));
    let prepared = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
        .unwrap();
    assert_eq!(prepared.verify_all(), Ok(()));
}

/// The PQ input count is a `compactSize`: one byte up to 252, three bytes from 253.
#[test]
fn shared_spends_round_trip_at_both_input_count_widths() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut effects = Vec::new();
    for count in [252, 253] {
        let mut tx = shared(&body, count);
        sign_single(&mut tx, &key, &body);
        let written = authorized(&tx);
        let mut wire = Vec::new();
        written.write(&mut wire).unwrap();
        let parsed = Transaction::read(&wire[..], BranchId::Nu9).unwrap();
        let parts = parsed.pq_parts().unwrap();
        assert_eq!(parts.sighash_variant(), PqSighashVariant::Shared);
        assert_eq!(parts.inputs().len(), usize::try_from(count).unwrap());
        assert_eq!(parsed.txid(), written.txid());
        let mut rewritten = Vec::new();
        parsed.write(&mut rewritten).unwrap();
        assert_eq!(rewritten, wire);
        assert_eq!(parsed.check_v7_transaction_rules(), Ok(()));
        let prepared = parsed
            .prepare_pq_inputs(&[], &parsed.paired_with_prevouts(&tx.spent))
            .unwrap();
        assert_eq!(prepared.verify(usize::try_from(count).unwrap() - 1), Ok(()));
        effects.push(payload(&tx, false).len());
    }
    // One more input's 40 bytes, and two more bytes of count.
    assert_eq!(effects[1] - effects[0], 40 + 2);
}

/// Adds to `tx` one legacy input spending a coin of `value` zatoshis with script OP_TRUE,
/// balancing the fee, and returns that coin.
fn add_legacy_input(tx: &mut Fixture, value: u64) -> [TxOut; 1] {
    let legacy = [TxOut::new(
        Zatoshis::const_from_u64(value),
        Script(Code(vec![0x51])),
    )];
    let bundle = tx.transparent_bundle.as_mut().unwrap();
    bundle.vin = vec![TxIn::from_parts(
        OutPoint::new([1; 32], 0),
        Script::default(),
        0,
    )];
    bundle.authorization = TestTransparentAuth {
        input_amounts: vec![legacy[0].value()],
        input_scriptpubkeys: vec![legacy[0].script_pubkey().clone()],
    };
    let released = i64::try_from(value).unwrap() + 200 - 90;
    let fields = tx.v7.as_mut().unwrap();
    fields.value_deltas.transparent = ZatBalance::const_from_i64(released);
    fields.value_deltas.fee = ZatBalance::const_from_i64(-released);
    legacy
}

#[test]
fn shared_spends_have_no_legacy_inputs() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    sign_single(&mut tx, &key, &body);
    let legacy = add_legacy_input(&mut tx, 50);
    let error = SharedPqError::LegacyInputs;
    assert_eq!(tx.check_v7_transaction_rules(), Err(rule_error(error)));
    assert_eq!(
        tx.prepare_pq_inputs(&legacy, &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );
}

/// The shared digest leaves out the legacy inputs' coins, so a transaction with a legacy
/// input has none, whatever that coin is worth, and its PQ inputs get no digest at all
/// rather than the individual one.
#[test]
fn no_shared_digest_exists_with_a_legacy_input() {
    let body = Code(vec![0x51]);
    let valid = shared(&body, 2);
    let hashes =
        V7SignatureHashes::new(&valid.tx, &valid.tx.paired_with_prevouts(&valid.spent)).unwrap();
    assert_eq!(
        *hashes.shared_pq_signature_hash().unwrap().as_ref(),
        pq_digest(&valid, 0)
    );
    for value in [50, 51] {
        let mut tx = shared(&body, 2);
        add_legacy_input(&mut tx, value);
        let hashes =
            V7SignatureHashes::new(&tx.tx, &tx.tx.paired_with_prevouts(&tx.spent)).unwrap();
        let none = Some(crate::transaction::sighash::SighashError::NotSharedPqAuthorization);
        assert_eq!(hashes.shared_pq_signature_hash().err(), none);
        assert_eq!(hashes.pq_signature_hash(0).err(), none);
        assert_eq!(hashes.pq_signature_hash(1).err(), none);
    }
}

#[test]
fn shared_spends_have_one_sequence_one_lock_and_distinct_coins() {
    let key = key(3);
    let body = program(&key.public_key());

    let mut tx = shared(&body, 3);
    set_pq_input(&mut tx, 2, OutPoint::new([7; 32], 2), Script::default(), 5);
    sign_single(&mut tx, &key, &body);
    let error = SharedPqError::SequenceMismatch(2);
    assert_eq!(tx.check_v7_transaction_rules(), Err(rule_error(error)));
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );

    // A coin locked to another commitment, of the same value.
    let mut tx = shared(&body, 3);
    sign_single(&mut tx, &key, &body);
    tx.spent[1] = PqTxOut::new(tx.spent[1].value(), PARAMETERS, [9; 32]);
    assert_eq!(tx.check_v7_transaction_rules(), Ok(()));
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(SharedPqError::CoinMismatch(1)))
    );

    // Coin values may differ.
    let mut tx = shared(&body, 3);
    tx.spent[2] = PqTxOut::new(
        Zatoshis::const_from_u64(250),
        PARAMETERS,
        *tx.spent[0].commitment(),
    );
    let fields = tx.v7.as_mut().unwrap();
    fields.value_deltas.transparent = ZatBalance::const_from_i64(450 - 90);
    fields.value_deltas.fee = ZatBalance::const_from_i64(-(450 - 90));
    sign_single(&mut tx, &key, &body);
    assert_eq!(verify_all(&tx), Ok(()));

    // Two inputs spending one coin.
    let mut tx = shared(&body, 3);
    set_pq_input(&mut tx, 2, OutPoint::new([7; 32], 0), Script::default(), 0);
    assert_eq!(
        tx.check_v7_transaction_rules(),
        Err(TransactionRuleError::DuplicatePrevout)
    );
}

/// Every PQ input selects the same variant, 0 or 1, with no associated data; anything else
/// does not decode.
#[test]
fn pq_inputs_select_one_known_variant_on_the_wire() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 3);
    sign_single(&mut tx, &key, &body);
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    let shared_info = [1, 1];
    let individual_info = [1, 0];

    let parsed = read_with_records(
        &tx,
        &[
            record(&shared_info, &script),
            record(&shared_info, &[]),
            record(&shared_info, &[]),
        ],
    )
    .unwrap();
    assert_eq!(
        parsed.pq_parts().unwrap().sighash_variant(),
        PqSighashVariant::Shared
    );
    assert_eq!(parsed.txid(), authorized(&tx).txid());
    assert_eq!(parsed.auth_commitment(), authorized(&tx).auth_commitment());

    const MIXED: &str = "the PQ inputs of a transaction must all use the same sighash variant";
    const UNKNOWN: &str = "a PQ input must use sighash variant 0 or 1 with no associated data";
    const EMPTY: &str = "a v7 sighashInfo must contain its sighash variant";
    let rejected: [(&str, [Vec<u8>; 3], &str); 6] = [
        (
            "a later input on variant 0",
            [
                record(&shared_info, &script),
                record(&individual_info, &[]),
                record(&shared_info, &[]),
            ],
            MIXED,
        ),
        (
            "the first input on variant 0",
            [
                record(&individual_info, &script),
                record(&shared_info, &[]),
                record(&shared_info, &[]),
            ],
            MIXED,
        ),
        (
            "an unknown variant",
            [
                record(&[1, 2], &script),
                record(&[1, 2], &[]),
                record(&[1, 2], &[]),
            ],
            UNKNOWN,
        ),
        (
            "an unknown variant on a later input",
            [
                record(&shared_info, &script),
                record(&shared_info, &[]),
                record(&[1, 2], &[]),
            ],
            UNKNOWN,
        ),
        (
            "associated data",
            [
                record(&[2, 1, 0], &script),
                record(&[2, 1, 0], &[]),
                record(&[2, 1, 0], &[]),
            ],
            UNKNOWN,
        ),
        (
            "an empty sighashInfo",
            [record(&[0], &script), record(&[0], &[]), record(&[0], &[])],
            EMPTY,
        ),
    ];
    for (name, records, message) in rejected {
        let error = read_with_records(&tx, &records).unwrap_err();
        assert_eq!(error.kind(), corez::io::ErrorKind::InvalidData, "{name}");
        assert_eq!(
            alloc::string::ToString::to_string(&error),
            message,
            "{name}"
        );
    }
}

/// The first script is not empty, and every later one is: a script holding `OP_0`, which
/// encodes as `01 00`, is not empty.
#[test]
fn shared_spends_carry_one_script_on_the_first_input() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 3);
    sign_single(&mut tx, &key, &body);
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    let info = [1, 1];

    let cases = [
        (
            [record(&info, &[]), record(&info, &[]), record(&info, &[])],
            SharedPqError::EmptyFirstScript,
        ),
        (
            [
                record(&info, &script),
                record(&info, &[0x00]),
                record(&info, &[]),
            ],
            SharedPqError::LaterScriptNotEmpty(1),
        ),
        (
            [
                record(&info, &script),
                record(&info, &[]),
                record(&info, &script),
            ],
            SharedPqError::LaterScriptNotEmpty(2),
        ),
    ];
    for (records, error) in cases {
        let parsed = read_with_records(&tx, &records).unwrap();
        assert_eq!(parsed.check_v7_transaction_rules(), Err(rule_error(error)));
        assert_eq!(
            parsed
                .prepare_pq_inputs(&[], &parsed.paired_with_prevouts(&tx.spent))
                .err(),
            Some(shared_error(error))
        );
    }
    // The same checks for transaction data that does not report script lengths to the
    // rules: preparation still applies them.
    let mut later_op_0 = tx;
    install_input_at(&mut later_op_0, 1, &[0x00]);
    assert_eq!(
        later_op_0
            .prepare_pq_inputs(&[], &later_op_0.paired_with_prevouts(&later_op_0.spent))
            .err(),
        Some(shared_error(SharedPqError::LaterScriptNotEmpty(1)))
    );
}

/// Shared authorization starts at NU9, and a transaction of an earlier branch may not use
/// it.
#[test]
fn shared_spends_are_rejected_before_nu9() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    tx.branch = BranchId::Nu8.into();
    sign_single(&mut tx, &key, &body);
    let error = SharedPqError::InactiveBranch(BranchId::Nu8);
    assert_eq!(tx.check_v7_transaction_rules(), Err(rule_error(error)));
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );
    let mut wire = Vec::new();
    authorized(&tx).write(&mut wire).unwrap();
    let parsed = Transaction::read(&wire[..], BranchId::Nu8).unwrap();
    assert_eq!(parsed.check_v7_transaction_rules(), Err(rule_error(error)));
}

/// A shared spend must run at least one signature check with a non-empty signature. The
/// same bodies stay valid as individual spends.
#[test]
fn shared_spends_must_check_a_signature() {
    let keys = [key(3), key(4), key(5)];
    let public: Vec<_> = keys.iter().map(SigningKey::public_key).collect();
    let preimage = [5; 32];
    let mut hashlock = vec![0xa8]; // SHA256
    hashlock.extend(pushed(&Sha256::digest(preimage)));
    hashlock.push(0x87); // EQUAL
    let mut zero_of_three = threshold_program(1, &public).0;
    let count_at = zero_of_three.len() - 2;
    zero_of_three[count_at] = 0x00; // OP_0: a minimal zero
    // IF <K> CHECKPQSIG ELSE 1 ENDIF, taking the ELSE branch.
    let mut branch = vec![0x63];
    branch.extend(program(&public[0]).0);
    branch.extend([0x67, 0x51, 0x68]);
    let cases: [(&str, Code, Vec<u8>); 4] = [
        ("OP_TRUE", Code(vec![0x51]), vec![]),
        ("a hashlock", Code(hashlock), pushed(&preimage)),
        ("0-of-3", Code(zero_of_three), slots(&[None, None, None])),
        ("a signature-free branch", Code(branch), pushed(&[])),
    ];
    for (name, body, arguments) in cases {
        let mut tx = shared(&body, 2);
        install_input(&mut tx, &[arguments.clone(), pushed(&body.0)].concat());
        assert_eq!(tx.check_v7_transaction_rules(), Ok(()), "{name}");
        assert_eq!(
            verify_all(&tx),
            Err(shared_error(SharedPqError::NoSignatureCheck)),
            "{name}"
        );
        let mut individual = shared(&body, 2);
        set_variant(&mut individual, PqSighashVariant::Individual);
        for index in 0..2 {
            install_input_at(
                &mut individual,
                index,
                &[arguments.clone(), pushed(&body.0)].concat(),
            );
        }
        assert_eq!(
            verify_all(&individual),
            Ok(()),
            "{name} as individual spends"
        );
    }
}

/// Each spending path that checks a signature works shared, with as many signatures as
/// one input would need.
#[test]
fn shared_spends_take_every_spending_path_that_signs() {
    let keys: Vec<_> = (1..=5).map(key).collect();
    let public: Vec<_> = keys.iter().map(SigningKey::public_key).collect();

    // 100 CLTV DROP <K> CHECKPQSIG
    let mut timelocked = vec![0x01, 100, 0xb1, 0x75];
    timelocked.extend(program(&public[0]).0);
    let timelocked = Code(timelocked);
    // Each case is signed for its own lock time and common sequence number, so only the
    // lock time check can refuse it.
    let timelocked_spend = |lock_time: u32, sequence: u32| {
        let mut tx = shared(&timelocked, 3);
        tx.lock_time = lock_time;
        for index in 0..3 {
            set_pq_input(
                &mut tx,
                index,
                OutPoint::new([7; 32], u32::try_from(index).unwrap()),
                Script::default(),
                sequence,
            );
        }
        authorize(&mut tx, &timelocked, |digest| {
            pushed(&signature(&keys[0], digest))
        });
        verify_all(&tx)
    };
    let too_early = |result: Result<(), PqInputError>| {
        matches!(
            result,
            Err(PqInputError::Output(transparent::pq::output::Error::Pq(
                pq_script::Error::Script(zcash_script::script::Error::Interpreter(
                    _,
                    zcash_script::interpreter::Error::UnsatisfiedLockTime
                ))
            )))
        )
    };
    assert_eq!(timelocked_spend(100, 0), Ok(()), "timelocked");
    assert!(too_early(timelocked_spend(99, 0)), "timelocked, too early");
    // A final sequence number turns the lock time off, which the script then refuses.
    assert!(
        too_early(timelocked_spend(100, u32::MAX)),
        "timelocked, final"
    );
    assert_eq!(
        timelocked_spend(100, u32::MAX - 1),
        Ok(()),
        "timelocked, the last sequence number that is not final"
    );

    // IF <K1> CHECKPQSIG ELSE 100 CLTV DROP <K2> CHECKPQSIG ENDIF
    let mut recovery = vec![0x63];
    recovery.extend(program(&public[0]).0);
    recovery.extend([0x67, 0x01, 100, 0xb1, 0x75]);
    recovery.extend(program(&public[1]).0);
    recovery.push(0x68);
    let recovery = Code(recovery);
    for (signer, selector) in [(0, vec![0x51]), (1, vec![0x00])] {
        let mut tx = shared(&recovery, 3);
        tx.lock_time = 100;
        authorize(&mut tx, &recovery, |digest| {
            [pushed(&signature(&keys[signer], digest)), selector].concat()
        });
        assert_eq!(verify_all(&tx), Ok(()), "recovery, key {signer}");
    }

    let threshold = |required, signers: &[usize], used: &[usize]| {
        threshold_spend(&keys, required, signers, used)
    };
    assert_eq!(threshold(1, &[1], &[0, 1]), Ok(()), "1-of-2");
    for pair in [[0, 1], [0, 2], [1, 2]] {
        assert_eq!(
            threshold(2, &pair, &[0, 1, 2]),
            Ok(()),
            "2-of-3 by {pair:?}"
        );
    }
    // Keys in no particular order.
    let mut unsorted = [4, 2, 3];
    if unsorted
        .windows(2)
        .all(|pair| public[pair[0]] <= public[pair[1]])
    {
        unsorted.reverse();
    }
    assert!(
        !unsorted
            .windows(2)
            .all(|pair| public[pair[0]] <= public[pair[1]])
    );
    assert_eq!(threshold(2, &[4, 3], &unsorted), Ok(()), "unsorted 2-of-3");
    // One signature short.
    assert_eq!(
        threshold(2, &[1], &[0, 1, 2]),
        Err(PqInputError::ScriptFalse),
        "2-of-3 with one signature"
    );
}

/// A shared spend of three inputs locked to `<K1> CHECKPQSIG <K2> CHECKPQSIGADD ...
/// <required> NUMEQUAL` over the keys at the positions `used` of `keys`, signed by those at
/// the positions `signers`, verified.
fn threshold_spend(
    keys: &[SigningKey],
    required: u8,
    signers: &[usize],
    used: &[usize],
) -> Result<(), PqInputError> {
    let public: Vec<_> = used.iter().map(|&k| keys[k].public_key()).collect();
    let body = threshold_program(required, &public);
    let mut tx = shared(&body, 3);
    authorize(&mut tx, &body, |digest| {
        let signatures: Vec<Option<Vec<u8>>> = used
            .iter()
            .map(|k| signers.contains(k).then(|| signature(&keys[*k], digest)))
            .collect();
        slots(&signatures.iter().map(Option::as_ref).collect::<Vec<_>>())
    });
    verify_all(&tx)
}

/// The most checks one input may run, twenty, all in one shared authorization.
#[test]
fn a_shared_spend_may_check_twenty_signatures() {
    let keys: Vec<_> = (1..=20).map(key).collect();
    let all: Vec<usize> = (0..20).collect();
    assert_eq!(threshold_spend(&keys, 20, &all, &all), Ok(()));
}

/// The signatures of a shared spend commit to every input and every effect: with them
/// held fixed, adding, removing or reordering inputs, or changing a spent coin, the
/// sequence number, a payment, the fee, the expiry height or the branch invalidates them.
#[test]
fn shared_signatures_commit_to_every_input_and_effect() {
    type Mutation = fn(&Code) -> Fixture;

    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 3);
    sign_single(&mut tx, &key, &body);
    assert_eq!(verify_all(&tx), Ok(()));
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    let signed_digest = pq_digest(&tx, 0);

    let mutations: [(&str, Mutation); 9] = [
        ("an added input", |body| shared(body, 4)),
        ("a removed input", |body| shared(body, 2)),
        ("reordered inputs", |body| {
            let mut tx = shared(body, 3);
            set_pq_input(&mut tx, 0, OutPoint::new([7; 32], 1), Script::default(), 0);
            set_pq_input(&mut tx, 1, OutPoint::new([7; 32], 0), Script::default(), 0);
            tx
        }),
        ("another spent coin value", |body| {
            let mut tx = shared(body, 3);
            tx.spent[2] = PqTxOut::new(
                Zatoshis::const_from_u64(101),
                PARAMETERS,
                *tx.spent[2].commitment(),
            );
            let fields = tx.v7.as_mut().unwrap();
            fields.value_deltas.transparent = ZatBalance::const_from_i64(301 - 90);
            fields.value_deltas.fee = ZatBalance::const_from_i64(-(301 - 90));
            tx
        }),
        ("another sequence number", |body| {
            let mut tx = shared(body, 3);
            for index in 0..3 {
                set_pq_input(
                    &mut tx,
                    index,
                    OutPoint::new([7; 32], u32::try_from(index).unwrap()),
                    Script::default(),
                    1,
                );
            }
            tx
        }),
        ("another payment", |body| {
            let mut tx = shared(body, 3);
            tx.transparent_bundle.as_mut().unwrap().vout[0] =
                TxOut::new(Zatoshis::const_from_u64(90), Script(Code(vec![0x52])));
            tx
        }),
        ("another fee", |body| {
            let mut tx = shared(body, 3);
            tx.transparent_bundle.as_mut().unwrap().vout[0] =
                TxOut::new(Zatoshis::const_from_u64(89), Script(Code(vec![0x51])));
            let fields = tx.v7.as_mut().unwrap();
            fields.value_deltas.transparent = ZatBalance::const_from_i64(300 - 89);
            fields.value_deltas.fee = ZatBalance::const_from_i64(-(300 - 89));
            tx
        }),
        ("another expiry height", |body| {
            let mut tx = shared(body, 3);
            tx.expiry_height = 101u32.into();
            tx
        }),
        ("another lock time", |body| {
            let mut tx = shared(body, 3);
            tx.lock_time = 1;
            tx
        }),
    ];
    for (name, mutate) in mutations {
        let mut changed = mutate(&body);
        assert_ne!(pq_digest(&changed, 0), signed_digest, "{name}");
        install_input(&mut changed, &script);
        assert_eq!(verify_all(&changed), Err(null_fail()), "{name}");
    }

    // The branch: another one changes the digest, and NU8 also refuses the variant.
    let mut nu8 = shared(&body, 3);
    nu8.branch = BranchId::Nu8.into();
    assert_ne!(pq_digest(&nu8, 0), signed_digest);
    install_input(&mut nu8, &script);
    assert_eq!(
        verify_all(&nu8),
        Err(shared_error(SharedPqError::InactiveBranch(BranchId::Nu8)))
    );
}

/// The shared digest names no input, so it is none of the individual digests, and a
/// signature over one form does not authorize the other.
#[test]
fn shared_and_individual_signatures_do_not_mix() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut shared_tx = shared(&body, 3);
    let mut individual = shared(&body, 3);
    set_variant(&mut individual, PqSighashVariant::Individual);

    let shared_digest = pq_digest(&shared_tx, 0);
    let individual_digests: Vec<_> = (0..3).map(|index| pq_digest(&individual, index)).collect();
    assert!(!individual_digests.contains(&shared_digest));
    // Every index of a shared spend has the one shared digest.
    for index in 0..3 {
        assert_eq!(pq_digest(&shared_tx, index), shared_digest);
    }
    let hashes = V7SignatureHashes::new(
        &shared_tx.tx,
        &shared_tx.tx.paired_with_prevouts(&shared_tx.spent),
    )
    .unwrap();
    assert_eq!(
        *hashes.shared_pq_signature_hash().unwrap().as_ref(),
        shared_digest
    );
    let hashes = V7SignatureHashes::new(
        &individual.tx,
        &individual.tx.paired_with_prevouts(&individual.spent),
    )
    .unwrap();
    assert_eq!(
        hashes.shared_pq_signature_hash().err(),
        Some(crate::transaction::sighash::SighashError::NotSharedPqAuthorization)
    );

    let signed = |digest: &[u8; 32]| [pushed(&signature(&key, digest)), pushed(&body.0)].concat();
    install_input(&mut shared_tx, &signed(&individual_digests[0]));
    assert_eq!(verify_all(&shared_tx), Err(null_fail()));
    for (index, digest) in individual_digests.iter().enumerate() {
        install_input_at(&mut individual, index, &signed(digest));
    }
    install_input_at(&mut individual, 0, &signed(&shared_digest));
    let prepared = individual
        .prepare_pq_inputs(&[], &individual.paired_with_prevouts(&individual.spent))
        .unwrap();
    assert_eq!(prepared.verify(0), Err(null_fail()));
    assert_eq!(prepared.verify(1), Ok(()));
}

/// The individual and shared forms of the same effects have one transaction identifier
/// and two authorizing digests.
#[test]
fn individual_and_shared_forms_share_a_txid_but_not_an_auth_digest() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut shared_tx = shared(&body, 3);
    sign_single(&mut shared_tx, &key, &body);
    let mut individual = shared(&body, 3);
    set_variant(&mut individual, PqSighashVariant::Individual);
    for index in 0..3 {
        let digest = pq_digest(&individual, index);
        install_input_at(
            &mut individual,
            index,
            &[pushed(&signature(&key, &digest)), pushed(&body.0)].concat(),
        );
    }
    assert_eq!(verify_all(&shared_tx), Ok(()));
    assert_eq!(verify_all(&individual), Ok(()));
    let (shared_tx, individual) = (authorized(&shared_tx), authorized(&individual));
    assert_eq!(shared_tx.txid(), individual.txid());
    assert_ne!(shared_tx.auth_commitment(), individual.auth_commitment());
}

/// A node shares one prepared transaction between threads, which may ask about a later
/// input first. Every input gets the first input's verdict, whichever is asked first.
#[cfg(feature = "std")]
#[test]
fn a_later_input_may_be_verified_first_and_from_several_threads() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 4);
    sign_single(&mut tx, &key, &body);

    let prepared = tx
        .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
        .unwrap();
    assert_eq!(prepared.verify(3), Ok(()));
    assert_eq!(prepared.verify(0), Ok(()));
    // A copy made after the verdict keeps it.
    assert_eq!(prepared.clone().verify(1), Ok(()));

    let race = |tx: &Fixture, expected: Result<(), PqInputError>| {
        let prepared = tx
            .prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .unwrap();
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..8)
                .map(|thread| {
                    let prepared = &prepared;
                    let expected = expected.clone();
                    scope.spawn(move || {
                        assert_eq!(prepared.verify(3 - thread % 4), expected);
                        crate::transaction::pq::SHARED_EVALUATIONS.get()
                    })
                })
                .collect();
            let evaluations: usize = handles.into_iter().map(|h| h.join().unwrap()).sum();
            assert_eq!(evaluations, 1);
        });
    };
    race(&tx, Ok(()));
    let mut forged = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    forged[3] ^= 1;
    install_input(&mut tx, &forged);
    race(&tx, Err(null_fail()));
}

/// Rebuild both digests independently from the same transaction. The shared
/// preimage is 67 bytes. The individual preimage also includes the two hashes
/// of the empty legacy lists and the signed input's context.
#[test]
fn the_shared_digest_is_the_hash_of_its_preimage() {
    let blake2b = |personal: &[u8; 16], data: &[u8]| -> [u8; 32] {
        Params::new()
            .hash_length(32)
            .personal(personal)
            .hash(data)
            .as_bytes()
            .try_into()
            .unwrap()
    };
    // Two PQ inputs, each spending a 100-zatoshi format 0, Bonsai coin committing to the
    // body OP_TRUE, paying 90 zatoshis to a legacy output with script OP_TRUE, in the NU9
    // branch (placeholder branch ID 0x3d9f4c21), expiry height 100, lock time 0.
    let body = Code(vec![0x51]);
    let tx = shared(&body, 2);
    let commitment = transparent::pq::output::commitment_to(&body.0);

    let s2 = *authorized(&tx).txid().as_ref();
    assert_eq!(hex::encode(s2), S2_TXID_DIGEST);
    // Build the transaction ID from its fields so the expected digest does not
    // depend on the production implementation.
    let branch_id = 0x3d9f_4c21u32.to_le_bytes();
    let mut header = Vec::new();
    header.extend_from_slice(&0x8000_0007u32.to_le_bytes()); // v7, overwintered
    header.extend_from_slice(&0x8787_a320u32.to_le_bytes()); // nVersionGroupId
    header.extend_from_slice(&branch_id);
    header.extend_from_slice(&100u32.to_le_bytes()); // nExpiryHeight
    // mValuePoolDeltas: the transparent pool (type 0, variant 0) releases 110 zatoshis,
    // and the fee (type 5, variant 0) takes them.
    let mut deltas = Vec::new();
    for (bundle_type, value) in [(0u8, 110i64), (5, -110)] {
        deltas.extend_from_slice(&[bundle_type, 0]);
        deltas.extend_from_slice(&value.to_le_bytes());
    }
    // The PQ lists: two inputs, each an outpoint (txid of 0x07 bytes, its index) and
    // sequence number 0, then no outputs.
    let mut pq_effects = vec![2];
    for index in 0u32..2 {
        pq_effects.extend_from_slice(&[7; 32]);
        pq_effects.extend_from_slice(&index.to_le_bytes());
        pq_effects.extend_from_slice(&0u32.to_le_bytes());
    }
    pq_effects.push(0);
    // The one legacy output: 90 zatoshis, then the length-prefixed script OP_TRUE.
    let mut outputs = 90u64.to_le_bytes().to_vec();
    outputs.extend_from_slice(&[1, 0x51]);
    let mut transparent_effects = Vec::new();
    transparent_effects.extend_from_slice(&blake2b(b"ZTxIdPrevoutHash", &[]));
    transparent_effects.extend_from_slice(&blake2b(b"ZTxIdSequencHash", &[]));
    transparent_effects.extend_from_slice(&blake2b(b"ZTxIdOutputsHash", &outputs));
    transparent_effects.extend_from_slice(&blake2b(b"ZTxIdPqTrnspHash", &pq_effects));
    transparent_effects.extend_from_slice(&0u32.to_le_bytes()); // lock time, as it has inputs
    // The effecting bundles: the transparent bundle (type 0, variant 0) alone.
    let mut bundles = vec![0, 0];
    bundles.extend_from_slice(&blake2b(b"ZTxIdTranspaH_v7", &transparent_effects));
    let mut txid_preimage = Vec::new();
    txid_preimage.extend_from_slice(&blake2b(b"ZTxIdHeadersH_v7", &header));
    txid_preimage.extend_from_slice(&blake2b(b"ZTxIdVPDeltaHash", &deltas));
    txid_preimage.extend_from_slice(&blake2b(b"ZTxIdEffBnd_Hash", &bundles));
    let mut personal = *b"ZcashTxHash_\0\0\0\0";
    personal[12..].copy_from_slice(&branch_id);
    assert_eq!(blake2b(&personal, &txid_preimage), s2);
    // S.3 and S.4: the empty lists of legacy amounts and script public keys.
    let s3 = blake2b(b"ZTxTrAmountsHash", &[]);
    let s4 = blake2b(b"ZTxTrScriptsHash", &[]);
    // S.4b: each spent coin's 8-byte value, format, scheme and commitment, in input order.
    let mut coins = Vec::new();
    for _ in 0..2 {
        coins.extend_from_slice(&100u64.to_le_bytes());
        coins.extend_from_slice(&[0x00, 0x01]);
        coins.extend_from_slice(&commitment);
    }
    let s4b = blake2b(b"ZTxPqSpentOutHsh", &coins);
    assert_eq!(hex::encode(s3), S3_AMOUNTS_DIGEST);
    assert_eq!(hex::encode(s4), S4_SCRIPTPUBKEYS_DIGEST);
    assert_eq!(hex::encode(s4b), S4B_PQ_SPENT_OUTPUTS_DIGEST);

    let mut preimage = vec![0x01]; // S.1 sighashVariant
    preimage.extend_from_slice(&s2);
    preimage.extend_from_slice(&s4b);
    preimage.extend_from_slice(&[0x00, 0x00]); // S.5 bundleType, S.6 bundleVariant
    assert_eq!(preimage.len(), 67);
    let digest = blake2b(b"ZcashSigHash_v7_", &preimage);
    assert_eq!(hex::encode(digest), SHARED_DIGEST);

    let hashes = V7SignatureHashes::new(&tx.tx, &tx.tx.paired_with_prevouts(&tx.spent)).unwrap();
    assert_eq!(*hashes.shared_pq_signature_hash().unwrap().as_ref(), digest);
    assert_eq!(pq_digest(&tx, 1), digest);

    // For the first input signed individually, the 231-byte preimage includes
    // both empty legacy list hashes and the input's context.
    let mut individual = shared(&body, 2);
    set_variant(&mut individual, PqSighashVariant::Individual);
    assert_eq!(*authorized(&individual).txid().as_ref(), s2);
    let mut preimage = vec![0x00]; // S.1 sighashVariant
    for part in [s2, s3, s4, s4b] {
        preimage.extend_from_slice(&part);
    }
    preimage.extend_from_slice(&[0x00, 0x00]); // S.5 bundleType, S.6 bundleVariant
    preimage.extend_from_slice(b"ZTxPqSigContext_"); // S.7, the PQ input's context
    preimage.extend_from_slice(&[7; 32]); // its outpoint: txid, then index 0
    preimage.extend_from_slice(&0u32.to_le_bytes());
    preimage.extend_from_slice(&100u64.to_le_bytes()); // its coin
    preimage.extend_from_slice(&[0x00, 0x01]);
    preimage.extend_from_slice(&commitment);
    preimage.extend_from_slice(&0u32.to_le_bytes()); // its sequence number
    preimage.extend_from_slice(&0u16.to_le_bytes()); // its index among the PQ inputs
    assert_eq!(preimage.len(), 231);
    let individual_digest = blake2b(b"ZcashSigHash_v7_", &preimage);
    assert_eq!(hex::encode(individual_digest), INDIVIDUAL_DIGEST);
    assert_eq!(pq_digest(&individual, 0), individual_digest);
}

/// Isolate the final hash with a synthetic transaction ID (bytes 00 through 1f)
/// and spent PQ coin digest (bytes 20 through 3f).
#[test]
fn the_shared_digest_matches_the_synthetic_vector() {
    let s2: [u8; 32] = core::array::from_fn(|i| i as u8);
    let s4b: [u8; 32] = core::array::from_fn(|i| 0x20 + i as u8);
    assert_eq!(
        hex::encode(crate::transaction::sighash_v7::shared_digest_of(&s2, &s4b).as_bytes()),
        "bcf41be7c69c6b1a542d1965afe77272a54ef804796ed63d8c441e8a15b6ad02"
    );
}

/// A shared signature fails if the signer includes either empty legacy list hash.
#[test]
fn a_shared_signature_over_the_legacy_digests_is_refused() {
    let blake2b = |personal: &[u8; 16], data: &[u8]| -> [u8; 32] {
        Params::new()
            .hash_length(32)
            .personal(personal)
            .hash(data)
            .as_bytes()
            .try_into()
            .unwrap()
    };
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    let s2 = *authorized(&tx).txid().as_ref();
    let mut coins = Vec::new();
    for coin in &tx.spent {
        coin.write(&mut coins).unwrap();
    }
    let s4b = blake2b(b"ZTxPqSpentOutHsh", &coins);
    let s3 = blake2b(b"ZTxTrAmountsHash", &[]);
    let s4 = blake2b(b"ZTxTrScriptsHash", &[]);
    let digest_with = |legacy: &[[u8; 32]]| {
        let mut preimage = vec![0x01];
        preimage.extend_from_slice(&s2);
        for part in legacy {
            preimage.extend_from_slice(part);
        }
        preimage.extend_from_slice(&s4b);
        preimage.extend_from_slice(&[0x00, 0x00]);
        assert_eq!(preimage.len(), 67 + 32 * legacy.len());
        blake2b(b"ZcashSigHash_v7_", &preimage)
    };
    assert_eq!(digest_with(&[]), pq_digest(&tx, 0));
    sign_single(&mut tx, &key, &body);
    assert_eq!(verify_all(&tx), Ok(()));

    for legacy in [&[s3, s4][..], &[s3], &[s4]] {
        let old = digest_with(legacy);
        authorize(&mut tx, &body, |_| pushed(&signature(&key, &old)));
        assert_eq!(
            verify_all(&tx),
            Err(null_fail()),
            "{} legacy digests",
            legacy.len()
        );
    }
}

/// S.2, `txid_digest`: the transaction identifier of the transaction above.
const S2_TXID_DIGEST: &str = "f0cfc78b6f328c8b0df2986f7e5e05f90ff50cda26e35d12e648e4aaa6842d28";
/// S.3, `amounts_sig_digest`: BLAKE2b-256 personalized `ZTxTrAmountsHash` of no bytes.
const S3_AMOUNTS_DIGEST: &str = "cbdc27bd0946a43495971d2887d6dd1eb4bfde3807b0f74e195e9dc17d4eb3f0";
/// S.4, `scriptpubkeys_sig_digest`: BLAKE2b-256 personalized `ZTxTrScriptsHash` of no
/// bytes.
const S4_SCRIPTPUBKEYS_DIGEST: &str =
    "f1c4ad734fe0613f1078b0598d9baa9a9663de48f390393cf842aa37fe095b98";
/// S.4b, `pq_spent_outputs_digest`: BLAKE2b-256 personalized `ZTxPqSpentOutHsh` of the
/// two 42-byte coin encodings.
const S4B_PQ_SPENT_OUTPUTS_DIGEST: &str =
    "0e64d126ce03a15a37e49afcc40441d204a238665294e06145d54d56c96c16a7";
/// BLAKE2b-256 personalized `ZcashSigHash_v7_` of the 67-byte preimage `01 || S.2 || S.4b
/// || 00 || 00`.
const SHARED_DIGEST: &str = "e1a87c8653da09195b571787a88d37b6054dc22fa8b97d04f17fb5559992921c";
/// BLAKE2b-256 personalized `ZcashSigHash_v7_` of the 231-byte variant 0 preimage of the
/// first input of the same transaction with each input signing alone.
const INDIVIDUAL_DIGEST: &str = "b559c25fadbaffa6a7f5277f58560befde40ca3c00226b9a11892faec61a8568";

/// A single-key spend has three inputs whose records are `01 01 fd b2 1e <A>`,
/// `01 01 00` and `01 01 00`, 7,989 bytes of inputs and one signature operation.
#[test]
fn the_single_key_example_encodes_one_script_and_counts_one_operation() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 3);
    sign_single(&mut tx, &key, &body);
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    assert_eq!(script.len(), 7_858);

    let auth = payload(&tx, true);
    let expected = [
        &[0x01, 0x01, 0xfd, 0xb2, 0x1e][..],
        &script,
        &[0x01, 0x01, 0x00],
        &[0x01, 0x01, 0x00],
    ]
    .concat();
    assert_eq!(auth, expected);
    // Each input's 36-byte outpoint and 4-byte sequence number, then its record.
    assert_eq!(3 * 40 + auth.len(), 7_989);

    let output = PqOutput::new(PARAMETERS, *tx.spent[0].commitment());
    assert_eq!(
        output.authenticate_spend(&script).unwrap().sig_op_count(),
        1
    );
    // A later input's empty script authenticates nothing, so counts no operation.
    assert!(output.authenticate_spend(&[]).is_err());
}

/// In a 2-of-3 spend, keys 1 and 3 sign for five inputs. The 15,761-byte first
/// script, counted without its length prefix, has a budget of two checks, so its three
/// checking opcodes count as two signature operations.
#[test]
fn the_two_of_three_example_has_a_budget_of_two() {
    let keys = [key(1), key(2), key(3)];
    let public: Vec<_> = keys.iter().map(SigningKey::public_key).collect();
    let body = threshold_program(2, &public);
    assert_eq!(body.0.len(), 128);
    let expected_body = [
        &[0x28][..],
        &public[0],
        &[0xba, 0x28],
        &public[1],
        &[0xbc, 0x28],
        &public[2],
        &[0xbc, 0x52, 0x9c],
    ]
    .concat();
    assert_eq!(body.0, expected_body);

    let mut tx = shared(&body, 5);
    authorize(&mut tx, &body, |digest| {
        let (first, third) = (signature(&keys[0], digest), signature(&keys[2], digest));
        slots(&[Some(&first), None, Some(&third)])
    });
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    assert_eq!(script.len(), 15_761);
    assert_eq!(script[..3], [0x4d, 0x84, 0x1e]);
    assert_eq!(script[3 + 7_812], 0x00);
    assert_eq!(script[4 + 7_812..7 + 7_812], [0x4d, 0x84, 0x1e]);
    assert_eq!(script[7 + 2 * 7_812..9 + 2 * 7_812], [0x4c, 0x80]);

    assert_eq!(PARAMETERS.check_budget(script.len()).max_checks(), 2);
    assert_eq!(pq_script::signature_check_count(&body), 3);
    let output = PqOutput::new(PARAMETERS, *tx.spent[0].commitment());
    assert_eq!(
        output.authenticate_spend(&script).unwrap().sig_op_count(),
        2
    );
    assert_eq!(verify_all(&tx), Ok(()));
}

/// A check with a non-empty signature that exceeds the first script's budget fails with
/// the budget error, before its signature is verified: a script this short has a budget
/// of zero.
#[test]
fn a_shared_check_over_budget_fails_before_verifying() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    install_input(&mut tx, &[pushed(&[2, 3]), pushed(&body.0)].concat());
    let verdict = verify_all(&tx);
    assert!(
        matches!(
            verdict,
            Err(PqInputError::Output(transparent::pq::output::Error::Pq(
                pq_script::Error::Script(zcash_script::script::Error::Interpreter(
                    _,
                    zcash_script::interpreter::Error::PqCheckBudget
                ))
            )))
        ),
        "{verdict:?}"
    );
}

/// A 1-of-3 spend with every signature empty fails the threshold. The missing
/// signature error is reserved for scripts that otherwise succeed.
#[test]
fn a_shared_one_of_three_with_no_signatures_fails() {
    use zcash_script::interpreter::CallbackTransactionSignatureChecker;

    let public: Vec<_> = [1, 2, 3].map(|seed| key(seed).public_key()).to_vec();
    let body = threshold_program(1, &public);
    let mut tx = shared(&body, 2);
    let script = [slots(&[None, None, None]), pushed(&body.0)].concat();
    install_input(&mut tx, &script);
    assert_eq!(verify_all(&tx), Err(PqInputError::ScriptFalse));

    let sighash = |_: &Code, _: &zcash_script::signature::HashType| Some([0; 32]);
    let verdict = PqOutput::committing_to(PARAMETERS, &body)
        .unwrap()
        .verify_shared_spend(
            &script,
            &CallbackTransactionSignatureChecker {
                sighash: &sighash,
                lock_time: 0,
                is_final: false,
            },
        );
    assert_eq!(verdict, Ok(false));
}

/// Bytes in a later input's script are refused as a script, whatever they hold, before
/// anything tries to parse them.
#[test]
fn a_later_input_with_unparsable_bytes_is_refused_as_a_script() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    sign_single(&mut tx, &key, &body);
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    // PUSHDATA4 claiming four gigabytes.
    let garbage = [0x4e, 0xff, 0xff, 0xff, 0xff];
    let error = SharedPqError::LaterScriptNotEmpty(1);
    let parsed =
        read_with_records(&tx, &[record(&[1, 1], &script), record(&[1, 1], &garbage)]).unwrap();
    assert_eq!(parsed.check_v7_transaction_rules(), Err(rule_error(error)));
    assert_eq!(
        parsed
            .prepare_pq_inputs(&[], &parsed.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );
    install_input_at(&mut tx, 1, &garbage);
    assert_eq!(
        tx.prepare_pq_inputs(&[], &tx.paired_with_prevouts(&tx.spent))
            .err(),
        Some(shared_error(error))
    );
}

/// A shared first script must push minimally, as an individual one must: a body pushed
/// with `OP_PUSHDATA1` where a direct push fits, or a signature pushed with
/// `OP_PUSHDATA4`, is refused.
#[test]
fn a_shared_first_script_must_push_minimally() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    let signature = signature(&key, &pq_digest(&tx, 0));

    let mut long_body_push = pushed(&signature);
    long_body_push.extend([0x4c, u8::try_from(body.0.len()).unwrap()]);
    long_body_push.extend(&body.0);
    let mut long_signature_push = vec![0x4e];
    long_signature_push.extend(u32::try_from(signature.len()).unwrap().to_le_bytes());
    long_signature_push.extend(&signature);
    long_signature_push.extend(pushed(&body.0));
    for script in [long_body_push, long_signature_push] {
        install_input(&mut tx, &script);
        assert_eq!(
            authorized(&tx).check_v7_transaction_rules(),
            Err(rule_error(SharedPqError::MalformedFirstScript))
        );
        assert_eq!(
            verify_all(&tx),
            Err(PqInputError::Output(transparent::pq::output::Error::Pq(
                pq_script::Error::PushEncoding
            )))
        );
    }
}

/// Reject malformed pushes before looking up any coins. A valid push still
/// needs the spent coin to authenticate its body.
#[test]
fn shared_script_scan_precedes_coin_lookup() {
    let mut tx = shared(&Code(vec![0x51]), 2);
    for script in [
        vec![0x4c], // Truncated OP_PUSHDATA1.
        vec![0x76], // OP_DUP is not a push.
        vec![0; 1_001],
        pushed(&vec![0; pq_script::MAX_BODY_BYTES + 1]),
    ] {
        install_input(&mut tx, &script);
        assert_eq!(
            authorized(&tx).check_v7_transaction_rules(),
            Err(rule_error(SharedPqError::MalformedFirstScript))
        );
    }
    // Exactly 1,000 pushes are allowed. The final push reveals the wrong body.
    install_input(&mut tx, &[0; 1_000]);
    assert_eq!(authorized(&tx).check_v7_transaction_rules(), Ok(()));
    assert_eq!(
        verify_all(&tx),
        Err(PqInputError::Output(
            transparent::pq::output::Error::CommitmentMismatch
        ))
    );
}

/// Malformed lengths in a shared record are refused when the transaction is read: a
/// `sizeSighashInfo` other than 1, a length written as a non-canonical `compactSize`, and
/// a script length that runs past the end of the data.
#[test]
fn malformed_lengths_in_a_shared_record_are_refused() {
    let key = key(3);
    let body = program(&key.public_key());
    let mut tx = shared(&body, 2);
    sign_single(&mut tx, &key, &body);
    let script = tx.pq_parts().unwrap().inputs()[0].script_sig().0.0.clone();
    let first = record(&[1, 1], &script);
    let refusal = |records: &[Vec<u8>]| {
        let error = read_with_records(&tx, records).unwrap_err();
        (error.kind(), alloc::string::ToString::to_string(&error))
    };

    assert_eq!(
        refusal(&[record(&[2, 1, 1], &script), record(&[2, 1, 1], &[])]),
        (
            corez::io::ErrorKind::InvalidData,
            "a PQ input must use sighash variant 0 or 1 with no associated data".into()
        )
    );
    // sizeSighashInfo = 1 written in three bytes.
    assert_eq!(
        refusal(&[first.clone(), vec![0xfd, 1, 0, 1, 0]]),
        (
            corez::io::ErrorKind::InvalidInput,
            "non-canonical CompactSize".into()
        )
    );
    // A script length of 5 with one byte left. The authorizing data is a length-delimited
    // payload, so reading the script runs out of it there: the end-of-data error is the
    // exact refusal, not a misread later field.
    assert_eq!(
        refusal(&[first, vec![1, 1, 5, 0]]),
        (
            corez::io::ErrorKind::UnexpectedEof,
            "failed to fill whole buffer".into()
        )
    );
}
