use alloc::vec::Vec;

use zcash_protocol::consensus::NetworkType;
use zcash_script::interpreter::Error as InterpreterError;

use super::*;
use crate::pq::bonsai as crypto;

const PARAMETERS: ParameterSet = ParameterSet::Bonsai;
const NETWORK: NetworkType = NetworkType::Main;

/// The shortest encoding of this payload, which PQ inputs are required to use.
fn push(value: &[u8]) -> Vec<u8> {
    let mut bytes = match value.len() {
        length if length < 0x4c => vec![length as u8],
        length if length < 0x100 => vec![0x4c, length as u8],
        length if length < 0x10000 => {
            let mut prefix = vec![0x4d];
            prefix.extend_from_slice(&(length as u16).to_le_bytes());
            prefix
        }
        length => {
            let mut prefix = vec![0x4e];
            prefix.extend_from_slice(&(length as u32).to_le_bytes());
            prefix
        }
    };
    bytes.extend_from_slice(value);
    bytes
}

/// The PQ output committing to this body.
fn output(body: &[u8]) -> PqOutput {
    PqOutput::new(PARAMETERS, sha256::hash(body))
}

/// The serialized spending input: arguments, then the committed body.
fn input(arguments: &[u8], body: &[u8]) -> Vec<u8> {
    let mut bytes = arguments.to_vec();
    bytes.extend_from_slice(&push(body));
    bytes
}

fn no_digest(_: &Code, _: &zcash_script::signature::HashType) -> Option<[u8; 32]> {
    panic!("this input must not request a signature digest")
}

fn checker() -> CallbackTransactionSignatureChecker<'static> {
    CallbackTransactionSignatureChecker {
        sighash: &no_digest,
        lock_time: 0,
        is_final: false,
    }
}

/// Verifies this input against a previous output.
fn check_output(previous_output: &PqOutput, input: &[u8]) -> Result<bool, Error> {
    previous_output.verify_spend(NETWORK, input, &checker())
}

/// Verifies a spend of the output committing to this body.
fn check(arguments: &[u8], body: &[u8]) -> Result<bool, Error> {
    check_output(&output(body), &input(arguments, body))
}

fn script_error(
    opcode: impl Into<zcash_script::opcode::PossiblyBad>,
    error: InterpreterError,
) -> Error {
    Error::Pq(pq::Error::Script(script::Error::Interpreter(
        Some(opcode.into()),
        error,
    )))
}

fn null_fail(opcode: impl Into<zcash_script::opcode::PossiblyBad>) -> Error {
    script_error(opcode, InterpreterError::PqNullFail)
}

/// A PQ checking opcode as a script error names it: a byte legacy decoding does not know.
fn pq_opcode(byte: u8) -> zcash_script::opcode::Bad {
    zcash_script::opcode::Bad::Unknown(byte)
}

#[test]
fn output_commits_the_exact_body() {
    let body = Code(vec![0x51]);
    let output = PqOutput::committing_to(PARAMETERS, &body).unwrap();
    assert_eq!(output.parameters(), PARAMETERS);
    assert_eq!(output.commitment(), &sha256::hash(&body.0));
    assert_eq!(output.commitment().len(), COMMITMENT_BYTES);
    // Independently computed using hashlib SHA-256.
    assert_eq!(
        hex::encode(output.commitment()),
        "4ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260"
    );
    assert_eq!(check(&[], &body.0), Ok(true));

    // A different body is a different commitment, so the original output rejects it.
    let equivalent = Code(vec![0x00, 0x75, 0x51]); // 0 DROP 1
    assert_eq!(
        check_output(&output, &input(&[], &equivalent.0)),
        Err(Error::CommitmentMismatch)
    );
    // Committing to those bytes in the output authenticates them instead.
    assert_eq!(check(&[], &equivalent.0), Ok(true));
    assert_eq!(
        signing_context(NETWORK, PARAMETERS),
        &b"ZCASH/PQ/OUT/main\x00\x01"[..]
    );
}

#[test]
fn bodies_past_the_script_size_bound_are_refused() {
    let too_large = vec![0; pq::MAX_BODY_BYTES + 1];
    // The size bound is applied before the commitment is computed over those bytes.
    assert!(matches!(
        check(&[], &too_large),
        Err(Error::Pq(pq::Error::Script(script::Error::ScriptSize(_))))
    ));
    // An output cannot be built for a body no spend could execute either.
    assert!(PqOutput::committing_to(PARAMETERS, &Code(vec![0; pq::MAX_BODY_BYTES])).is_ok());
    assert!(PqOutput::committing_to(PARAMETERS, &Code(too_large)).is_err());
}

/// No spend can run a body that breaks a rule of the PQ script language that depends on the
/// body alone, in any branch, so no output commits to one.
#[test]
fn bodies_outside_the_pq_script_language_are_refused() {
    let key = signing_key(1);
    let single_key = crate::pq::single_key::body(PARAMETERS, &key.public_key()).unwrap();
    // `0 IF <x> ENDIF` before the single-key body: x never runs.
    let skipped = |x: &[u8]| Code([&[0x00, 0x63][..], x, &[0x68], &single_key.0].concat());
    assert!(PqOutput::committing_to(PARAMETERS, &single_key).is_ok());
    assert!(PqOutput::committing_to(PARAMETERS, &skipped(&[0x51, 0x75])).is_ok());
    let refused = |body: &Code| {
        assert_eq!(
            PqOutput::committing_to(PARAMETERS, body),
            Err(Error::Pq(pq::check_language(body).unwrap_err())),
            "{:?}",
            body.0
        );
    };
    // An opcode outside the table, a non-minimal push, and a second ELSE.
    refused(&skipped(&[0x61]));
    refused(&skipped(&[0x6d]));
    refused(&skipped(&[0x4c, 0x01, 0x07]));
    refused(&skipped(&[0x67, 0x67]));
    // An unclosed IF, executed.
    refused(&Code([&single_key.0[..], &[0x51, 0x63]].concat()));
}

#[test]
fn callback_receives_the_committed_body_and_a_failed_check_ends_the_spend() {
    let mut body = vec![u8::try_from(crypto::PUBLIC_KEY_BYTES).unwrap()]; // push key
    body.extend_from_slice(&[0; crypto::PUBLIC_KEY_BYTES]);
    body.extend_from_slice(&[
        pq::OP_CHECKPQSIG,
        0x75,
        u8::try_from(crypto::PUBLIC_KEY_BYTES).unwrap(),
    ]); // CHECKPQSIG DROP; push key
    body.extend_from_slice(&[0; crypto::PUBLIC_KEY_BYTES]);
    body.push(pq::OP_CHECKPQSIG);
    let mut signature = vec![0; crypto::SIGNATURE_BYTES];
    signature.push(1);
    // The second check would get the empty argument below the signature.
    let mut arguments = vec![0x00];
    arguments.extend(push(&signature));
    let serialized = input(&arguments, &body);
    let previous_output = output(&body);
    let calls = core::cell::Cell::new(0);
    let sighash = |script: &Code, _: &zcash_script::signature::HashType| {
        assert_eq!(script.0, body);
        calls.set(calls.get() + 1);
        Some([42; 32])
    };
    let checker = CallbackTransactionSignatureChecker {
        sighash: &sighash,
        lock_time: 0,
        is_final: false,
    };
    // A non-empty signature that fails ends the spend at its first check.
    assert_eq!(
        previous_output.verify_spend(NETWORK, &serialized, &checker),
        Err(null_fail(pq_opcode(pq::OP_CHECKPQSIG)))
    );
    assert_eq!(calls.get(), 1);
    // The body has two checks, but one signature's worth of input pays for only one.
    let selected = previous_output.authenticate_spend(&serialized).unwrap();
    assert_eq!(pq::signature_check_count(&Code(body.clone())), 2);
    assert_eq!(selected.sig_op_count(), 1);
    assert_eq!(selected.body(), body);
    // A changed commitment no longer authenticates the same script.
    let mut commitment = *previous_output.commitment();
    commitment[2] ^= 1;
    assert_eq!(
        check_output(&PqOutput::new(PARAMETERS, commitment), &serialized),
        Err(Error::CommitmentMismatch)
    );
}

/// A key of this scheme, from a seed made of `id`.
fn signing_key(id: u8) -> crypto::SigningKey {
    crypto::SigningKey::from_seed(crypto::KeyMode::Regular, &[id; crypto::SEED_BYTES])
}

const DIGEST: [u8; 32] = [42; 32];

/// A signature by `key` over [`DIGEST`] in this network's context, with its hash type byte.
fn signature_by(key: &crypto::SigningKey) -> Vec<u8> {
    let mut signature = key
        .sign(&DIGEST, signing_context(NETWORK, PARAMETERS))
        .unwrap();
    signature.push(1); // SIGHASH_ALL
    signature
}

fn fixed_digest(_: &Code, _: &zcash_script::signature::HashType) -> Option<[u8; 32]> {
    Some(DIGEST)
}

/// Verifies `arguments` (already serialized) against the output committing to `body`,
/// with every digest [`DIGEST`]. Returns the result and the spend's signature-check count.
fn spend(arguments: &[u8], body: &[u8]) -> (Result<bool, Error>, u32) {
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: false,
    };
    let serialized = input(arguments, body);
    let previous_output = output(body);
    let count = previous_output
        .authenticate_spend(&serialized)
        .unwrap()
        .sig_op_count();
    (
        previous_output.verify_spend(NETWORK, &serialized, &checker),
        count,
    )
}

/// A single-key body and a valid signature for it over [`DIGEST`], hash type byte last.
fn single_key_spend() -> (Vec<u8>, Vec<u8>) {
    let key = signing_key(3);
    let mut body = push(&key.public_key());
    body.push(pq::OP_CHECKPQSIG); // CHECKPQSIG
    (body, signature_by(&key))
}

/// `signature` with its hash type byte replaced.
fn naming(signature: &[u8], hash_type: u8) -> Vec<u8> {
    let mut renamed = signature.to_vec();
    *renamed.last_mut().unwrap() = hash_type;
    renamed
}

/// The evaluator requires `SIGHASH_ALL` itself, and does not leave it to the digest
/// callback. [`fixed_digest`] is the careless callback: it returns one digest whatever hash
/// type it is asked for, as the v7 digest does not depend on the hash type.
#[test]
fn the_all_only_rule_does_not_depend_on_the_digest_callback() {
    let (body, signature) = single_key_spend();
    assert_eq!(spend(&push(&signature), &body).0, Ok(true));
    assert_eq!(
        spend(&push(&naming(&signature, 0x81)), &body).0,
        Err(script_error(
            pq_opcode(pq::OP_CHECKPQSIG),
            InterpreterError::SigHashNotAll
        ))
    );
    // An empty signature is a key declining to sign. It names no hash type.
    assert_eq!(spend(&push(&[]), &body).0, Ok(false));
}

#[test]
fn a_signature_of_another_length_fails_the_spend() {
    let (body, signature) = single_key_spend();
    // One byte short, with the hash type byte kept, so the check reaches the signer.
    let short = push(&signature[1..]);
    assert_eq!(
        spend(&short, &body).0,
        Err(script_error(
            pq_opcode(pq::OP_CHECKPQSIG),
            InterpreterError::PqSignatureSize
        ))
    );
}

/// `<K1> CHECKPQSIG <K2> CHECKPQSIGADD ... <Kn> CHECKPQSIGADD <required> NUMEQUAL`.
fn threshold_body(keys: &[crypto::SigningKey], required: u8) -> Vec<u8> {
    let mut body = Vec::new();
    for (index, key) in keys.iter().enumerate() {
        body.extend(push(&key.public_key()));
        body.push(if index == 0 {
            pq::OP_CHECKPQSIG
        } else {
            pq::OP_CHECKPQSIGADD
        });
    }
    body.push(0x50 + required);
    body.push(0x9c); // NUMEQUAL
    body
}

#[test]
fn a_two_of_three_checkpqsigadd_spend_runs_two_checks() {
    let keys = [1, 2, 3].map(signing_key);
    let body = threshold_body(&keys, 2);
    // The first key's slot is on top, so the arguments go in reverse key order.
    let slots = |signers: [bool; 3]| -> Vec<u8> {
        signers
            .iter()
            .zip(&keys)
            .rev()
            .flat_map(|(signs, key)| {
                if *signs {
                    push(&signature_by(key))
                } else {
                    vec![0x00]
                }
            })
            .collect()
    };
    for signers in [
        [true, true, false],
        [true, false, true],
        [false, true, true],
    ] {
        assert_eq!(spend(&slots(signers), &body), (Ok(true), 2), "{signers:?}");
    }
    // The draft ZIP's sizes: a 128-byte body, spent with two signatures by a 15,763-byte
    // input script that pays for two checks. ZIP 317 counts the input as its outpoint and
    // sequence (40), `sighashInfo` (2), the 3-byte length and the script: 15,808 bytes, or
    // 106 logical actions of 150 bytes.
    assert_eq!(body.len(), 128);
    let input_script = input(&slots([true, true, false]), &body);
    assert_eq!(input_script.len(), 15_763);
    assert_eq!(input_script.len() / crypto::SIGNATURE_BYTES, 2);
    let fee_bytes = 36 + 4 + 2 + 3 + input_script.len();
    assert_eq!(fee_bytes, 15_808);
    assert_eq!(fee_bytes.div_ceil(150), 106);
    // One signature is not enough, and costs one check.
    assert_eq!(spend(&slots([false, false, true]), &body), (Ok(false), 1));
    // A signature in another key's slot is a failed signature, which ends the spend.
    let mut swapped = vec![0x00];
    swapped.extend(push(&signature_by(&keys[0])));
    swapped.extend(push(&signature_by(&keys[1])));
    assert_eq!(
        spend(&swapped, &body).0,
        Err(null_fail(pq_opcode(pq::OP_CHECKPQSIG)))
    );
}

#[test]
fn a_real_signature_cannot_be_copied_even_when_the_input_pays_for_two_checks() {
    let key = signing_key(1);
    // SWAP DROP, then DUP <K> CHECKPQSIGVERIFY <K> CHECKPQSIG: one signature, two checks,
    // and a junk argument below it the body discards.
    let mut body = vec![0x7c, 0x75, 0x76];
    body.extend(push(&key.public_key()));
    body.push(pq::OP_CHECKPQSIGVERIFY);
    body.extend(push(&key.public_key()));
    body.push(pq::OP_CHECKPQSIG);
    let signature = push(&signature_by(&key));
    let arguments = |junk: usize| {
        let mut arguments = push(&vec![0xee; junk]);
        arguments.extend_from_slice(&signature);
        arguments
    };
    let two_checks = 2 * crypto::SIGNATURE_BYTES;
    let junk = (1..crypto::SIGNATURE_BYTES)
        .find(|&junk| input(&arguments(junk), &body).len() >= two_checks)
        .unwrap();
    assert_eq!(input(&arguments(junk), &body).len(), two_checks);
    // The input pays for both checks, but a signature is longer than the 520 bytes DUP may
    // copy, so the copy fails before either check runs.
    const { assert!(crypto::SIGNATURE_BYTES > pq::MAX_COPY_BYTES) };
    assert_eq!(
        spend(&arguments(junk), &body),
        (
            Err(script_error(
                zcash_script::op::DUP,
                InterpreterError::PqCopySize
            )),
            2
        )
    );
}

#[test]
fn padding_that_pays_for_more_checks_than_the_script_has_counts_only_its_checks() {
    // DROP <K> CHECKPQSIG, with a signature-sized junk argument the body discards: the input
    // pays for two checks, but the script can only ever run one.
    let key = signing_key(1);
    let mut body = vec![0x75];
    body.extend(push(&key.public_key()));
    body.push(pq::OP_CHECKPQSIG);
    // The junk goes last, so it is on top for DROP.
    let mut arguments = push(&signature_by(&key));
    arguments.extend(push(&vec![0xee; crypto::SIGNATURE_BYTES]));
    assert!(input(&arguments, &body).len() >= 2 * crypto::SIGNATURE_BYTES);
    assert_eq!(spend(&arguments, &body), (Ok(true), 1));
}

/// Verifies a spend of the output committing to `body`, with `signature` as the only
/// argument, on `network`.
fn spend_on(
    network: NetworkType,
    body: &[u8],
    signature: &[u8],
    sighash: zcash_script::interpreter::SighashCalculator<'_>,
) -> Result<bool, Error> {
    let checker = CallbackTransactionSignatureChecker {
        sighash,
        lock_time: 0,
        is_final: false,
    };
    output(body).verify_spend(network, &input(&push(signature), body), &checker)
}

#[test]
fn bonsai_spends_bind_the_signing_context_and_network() {
    let (body, signature) = single_key_spend();
    let failed = Err(null_fail(pq_opcode(pq::OP_CHECKPQSIG)));
    assert_eq!(
        spend_on(NETWORK, &body, &signature, &fixed_digest),
        Ok(true)
    );
    // The right key over the right digest, in another context.
    let mut wrong_context = signing_key(3)
        .sign(&DIGEST, b"wrong-protocol-context")
        .unwrap();
    wrong_context.push(1); // SIGHASH_ALL
    assert_eq!(
        spend_on(NETWORK, &body, &wrong_context, &fixed_digest),
        failed
    );
    // The context binds the network, which no transaction digest separates.
    for network in [NetworkType::Test, NetworkType::Regtest] {
        assert_ne!(
            signing_context(network, PARAMETERS),
            signing_context(NETWORK, PARAMETERS)
        );
        assert_eq!(
            spend_on(network, &body, &signature, &fixed_digest),
            failed,
            "{network:?}"
        );
    }
    // A non-empty signature with no digest to check fails the spend.
    assert_eq!(spend_on(NETWORK, &body, &signature, &|_, _| None), failed);
}

/// The signing contexts the draft ZIP lists for format 0 and scheme 1, with the length byte
/// that precedes each in the signed message.
#[test]
fn signing_contexts_match_the_draft_zip_on_every_network() {
    for (network, expected) in [
        (
            NetworkType::Main,
            "135a434153482f50512f4f55542f6d61696e0001",
        ),
        (
            NetworkType::Test,
            "135a434153482f50512f4f55542f746573740001",
        ),
        (
            NetworkType::Regtest,
            "165a434153482f50512f4f55542f726567746573740001",
        ),
    ] {
        let context = signing_context(network, PARAMETERS);
        let mut prefixed = vec![u8::try_from(context.len()).unwrap()];
        prefixed.extend_from_slice(context);
        assert_eq!(hex::encode(prefixed), expected, "{network:?}");
    }
}

/// The signature-operation count is the smaller of the body's checking opcodes and the
/// input's check budget, which never exceeds twenty however large the input is.
#[test]
fn the_signature_operation_count_is_capped_at_twenty_checks() {
    let key = signing_key(1);
    // Thirty declined checks, each dropping its false result, then true.
    let mut body = Vec::new();
    for _ in 0..30 {
        body.push(0x00);
        body.extend(push(&key.public_key()));
        body.extend([pq::OP_CHECKPQSIG, 0x75]); // CHECKPQSIG DROP
    }
    body.push(0x51);
    assert_eq!(pq::signature_check_count(&Code(body.clone())), 30);
    // Supply enough bytes for one check beyond the cap while staying within the input limit.
    let arguments = push(&vec![0xee; pq::MAX_ARGUMENT_BYTES]).repeat(pq::MAX_INPUT_CHECKS + 1);
    let serialized = input(&arguments, &body);
    assert!(serialized.len() <= pq::MAX_INPUT_SCRIPT_BYTES);
    assert!(serialized.len() / crypto::SIGNATURE_BYTES > pq::MAX_INPUT_CHECKS);
    let spend = output(&body).authenticate_spend(&serialized).unwrap();
    assert_eq!(
        spend.sig_op_count(),
        u32::try_from(pq::MAX_INPUT_CHECKS).unwrap()
    );
}

#[test]
fn a_key_of_another_length_fails_even_an_empty_signature() {
    let mut body = push(&[2; 33]);
    body.push(pq::OP_CHECKPQSIG);
    assert_eq!(
        spend_on(NETWORK, &body, &[], &no_digest),
        Err(script_error(
            pq_opcode(pq::OP_CHECKPQSIG),
            InterpreterError::PubKeyType
        ))
    );
}

/// Verifies `arguments` against the output committing to `body`, in a transaction with
/// `lock_time` whose input is not final, with every digest [`DIGEST`].
fn spend_at(arguments: &[u8], body: &[u8], lock_time: u32) -> Result<bool, Error> {
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: i64::from(lock_time),
        is_final: false,
    };
    output(body).verify_spend(NETWORK, &input(arguments, body), &checker)
}

/// The standard single-key body, and the same body behind a salt that makes each receiver's
/// commitment distinct, stay inside the PQ script language.
#[test]
fn single_key_and_salted_bodies_spend() {
    let key = signing_key(3);
    let signature = push(&signature_by(&key));
    let body = crate::pq::single_key::body(PARAMETERS, &key.public_key()).unwrap();
    assert_eq!(spend(&signature, &body.0), (Ok(true), 1));
    // `<salt> DROP <K> CHECKPQSIG`.
    let mut salted = push(&[0x5a; 32]);
    salted.push(0x75);
    salted.extend_from_slice(&body.0);
    assert_eq!(spend(&signature, &salted), (Ok(true), 1));
}

/// `IF <A> CHECKPQSIG ELSE <h> CHECKLOCKTIMEVERIFY DROP <R> CHECKPQSIG ENDIF`: the owner A
/// spends at any time, and the recovery key R from lock time h on.
#[test]
fn a_recovery_body_spends_by_either_key_at_its_lock_time() {
    let (owner, recovery) = (signing_key(1), signing_key(2));
    let body = |lock_time: u32| {
        let mut body = vec![0x63]; // IF
        body.extend(push(&owner.public_key()));
        body.extend([pq::OP_CHECKPQSIG, 0x67]); // CHECKPQSIG ELSE
        body.extend(push(&zcash_script::num::serialize(i64::from(lock_time))));
        body.extend([0xb1, 0x75]); // CHECKLOCKTIMEVERIFY DROP
        body.extend(push(&recovery.public_key()));
        body.extend([pq::OP_CHECKPQSIG, 0x68]); // CHECKPQSIG ENDIF
        body
    };
    let by_owner = [push(&signature_by(&owner)), vec![0x51]].concat();
    let by_recovery = [push(&signature_by(&recovery)), vec![0x00]].concat();
    let unsatisfied = Err(script_error(
        zcash_script::op::CHECKLOCKTIMEVERIFY,
        InterpreterError::UnsatisfiedLockTime,
    ));
    // Heights end at 499,999,999 and times start at 500,000,000: a lock of one kind is never
    // satisfied by a transaction lock time of the other.
    for (lock, lock_time, recovers) in [
        (499_999_999, 499_999_998, false),
        (499_999_999, 499_999_999, true),
        (499_999_999, 500_000_000, false),
        (500_000_000, 499_999_999, false),
        (500_000_000, 500_000_000, true),
        (500_000_000, 500_000_001, true),
    ] {
        let body = body(lock);
        assert_eq!(spend_at(&by_owner, &body, lock_time), Ok(true));
        let expected = if recovers {
            Ok(true)
        } else {
            unsatisfied.clone()
        };
        assert_eq!(
            spend_at(&by_recovery, &body, lock_time),
            expected,
            "lock {lock}, transaction lock time {lock_time}"
        );
    }
}

/// `SIZE 32 EQUALVERIFY SHA256 <H> EQUALVERIFY <K> CHECKPQSIG`: a signature and the 32-byte
/// preimage of H.
#[test]
fn a_hash_lock_body_spends_with_its_preimage_only() {
    let key = signing_key(1);
    let preimage = [0x42; 32];
    let mut body = vec![0x82]; // SIZE
    body.extend(push(&[32]));
    body.extend([0x88, 0xa8]); // EQUALVERIFY SHA256
    body.extend(push(&sha256::hash(&preimage)));
    body.push(0x88); // EQUALVERIFY
    body.extend(push(&key.public_key()));
    body.push(pq::OP_CHECKPQSIG);
    let signature = push(&signature_by(&key));
    let with = |preimage: &[u8]| [signature.clone(), push(preimage)].concat();
    assert_eq!(spend(&with(&preimage), &body), (Ok(true), 1));
    let failed = Err(script_error(
        zcash_script::op::EQUALVERIFY,
        InterpreterError::Verify,
    ));
    assert_eq!(spend(&with(&[0x43; 32]), &body).0, failed);
    assert_eq!(spend(&with(&preimage[1..]), &body).0, failed);
}
