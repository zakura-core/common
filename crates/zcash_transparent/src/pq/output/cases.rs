// These cases are compiled once per parameter set: `output/tests.rs` includes this file in
// a module for each one, where `PARAMETERS` is that set and `crypto` its primitives.

use crate::{
    address::{Script, TransparentAddress},
    bundle::TxOut,
    // `hash160` is still what a P2SH comparison output needs; the PQ commitment is
    // `sha256`, which `output.rs` already brings into scope for this file.
    util::{hash160, sha256},
};
use zcash_protocol::{consensus::NetworkType, value::Zatoshis};
use zcash_script::interpreter::{Error as InterpreterError, Flags};

const NETWORK: NetworkType = NetworkType::Main;

/// Flags for the legacy evaluator, which no PQ rule consults.
fn flags() -> Flags {
    Flags::P2SH | Flags::CHECKLOCKTIMEVERIFY
}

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

/// The PQ output committing to this body, taken apart byte by byte in the first test.
fn output(body: &[u8]) -> Script {
    let mut bytes = vec![
        FORMAT,
        PARAMETERS.scheme_opcode(),
        COMMITMENT_BYTES as u8,
    ];
    bytes.extend_from_slice(&sha256::hash(body));
    Script(Code(bytes))
}

/// An ordinary P2SH output, for the comparisons against unchanged legacy evaluation.
fn p2sh_output(redeem: &[u8]) -> Script {
    TransparentAddress::ScriptHash(hash160::hash(redeem))
        .script()
        .into()
}

/// The serialized spending input: arguments, then the committed body.
fn input(arguments: &[u8], body: &[u8]) -> Vec<u8> {
    let mut bytes = arguments.to_vec();
    bytes.extend_from_slice(&push(body));
    bytes
}

fn p2sh_raw(arguments: &[u8], redeem: &[u8]) -> script::Raw {
    script::Raw::from_raw_parts(input(arguments, redeem), p2sh_output(redeem).0.0)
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

/// Parses a previous output, then verifies this input against it.
fn check_output(previous_output: &Code, input: &[u8]) -> Result<bool, Error> {
    match parse_output(previous_output)? {
        Some(parsed) => parsed.verify_spend(NETWORK, SignedHashTypes::Zip244, input, &checker()),
        None => panic!("this previous output does not claim the PQ namespace"),
    }
}

/// Verifies a spend of the canonical output for this body.
fn check(arguments: &[u8], body: &[u8]) -> Result<bool, Error> {
    check_output(&output(body).0, &input(arguments, body))
}

fn clean_stack() -> Error {
    Error::Pq(pq::Error::Script(script::Error::CleanStack))
}

fn script_error(opcode: zcash_script::Opcode, error: InterpreterError) -> Error {
    Error::Pq(pq::Error::Script(script::Error::Interpreter(
        Some(zcash_script::opcode::PossiblyBad::Good(opcode)),
        error,
    )))
}

fn null_fail(opcode: zcash_script::Opcode) -> Error {
    script_error(opcode, InterpreterError::PqNullFail)
}

#[test]
fn output_carries_the_scheme_and_commits_the_exact_body() {
    let body = Code(vec![0x51]);
    let script = output_script(PARAMETERS, &body).unwrap();
    // The marker, the scheme as its own opcode, then the push of the body's hash alone.
    assert_eq!(script.0.len(), OUTPUT_BYTES);
    assert_eq!(script.0.len(), 35);
    assert_eq!(script.0[0], FORMAT);
    assert_eq!(script.0[1], PARAMETERS.scheme_opcode());
    assert_eq!(script.0[2], COMMITMENT_BYTES as u8);
    assert_eq!(script.0[HEADER_BYTES..], sha256::hash(&body.0));
    // Independently computed using hashlib SHA-256.
    assert_eq!(
        hex::encode(&script.0),
        if PARAMETERS == ParameterSet::Sha2_128f {
            "0051204ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260"
        } else {
            "0052204ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260"
        }
    );
    // The commitment covers the body alone, so the other scheme's output for the same
    // body differs in exactly the scheme byte. Both are spendable only by a key of
    // their own scheme's length, which is what keeps them apart.
    let other = match PARAMETERS {
        ParameterSet::Sha2_128f => ParameterSet::Sha2_192s,
        ParameterSet::Sha2_192s => ParameterSet::Sha2_128f,
    };
    let other_script = output_script(other, &body).unwrap();
    assert_eq!(other_script.0[1], other.scheme_opcode());
    assert_eq!(other_script.0[HEADER_BYTES..], script.0[HEADER_BYTES..]);
    assert_ne!(other_script.0, script.0);

    // It survives the wire unchanged, and is not any address type this crate encodes.
    let previous = TxOut::new(Zatoshis::const_from_u64(100), Script(script.clone()));
    let mut wire = Vec::new();
    previous.write(&mut wire).unwrap();
    let decoded = TxOut::read(&mut &wire[..]).unwrap();
    assert_eq!(decoded.script_pubkey(), previous.script_pubkey());
    assert_eq!(previous.recipient_address(), None);

    let parsed = parse_output(&script).unwrap().unwrap();
    assert_eq!(parsed.parameters(), PARAMETERS);
    assert_eq!(parsed.commitment(), &sha256::hash(&body.0));
    assert_eq!(classify_created_output(&script), CreatedOutput::Pq(PARAMETERS));
    assert_eq!(check(&[], &body.0), Ok(true));

    // A different body is a different commitment, so the original output rejects it.
    let equivalent = Code(vec![0x61, 0x51]); // NOP 1
    assert_eq!(
        check_output(&script, &input(&[], &equivalent.0)),
        Err(Error::CommitmentMismatch)
    );
    // Committing to those bytes in the output authenticates them instead.
    assert_eq!(check(&[], &equivalent.0), Ok(true));
    // A body spells its own pushes the shortest way too: one committing to a longer
    // spelling of 1 can never be spent, so a wallet must write bodies minimally.
    let long_form = Code(vec![0x01, 0x01]);
    assert!(matches!(
        check(&[], &long_form.0),
        Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(
            _,
            InterpreterError::MinimalData
        ))))
    ));

    // Under the unchanged legacy rules this output is three pushes that leave the truthy
    // commitment on top, so it is satisfied by an *empty* scriptSig: the format is
    // claimable, not unspendable, wherever the PQ rules are not active. That is the whole
    // reason the guard exists, so it is asserted here rather than left implicit, and this
    // test fails loudly if the shape ever stops being anyone-can-spend by accident.
    assert_eq!(
        script::Raw::from_raw_parts(Vec::new(), script.0.clone()).eval(flags(), &checker()),
        Ok(true)
    );
    assert_eq!(
        script::Raw::from_raw_parts(input(&[], &body.0), script.0.clone())
            .eval(flags(), &checker()),
        Ok(true)
    );
    // Setting the guard's flag makes the legacy evaluator refuse it instead of running it,
    // whatever the input pushes.
    for sig in [Vec::new(), input(&[], &body.0), vec![0x51]] {
        assert_eq!(
            script::Raw::from_raw_parts(sig, script.0.clone())
                .eval(flags() | Flags::PqOutputs, &checker()),
            Err((
                script::ComponentType::PubKey,
                script::Error::PqNamespace
            ))
        );
    }
    assert_eq!(
        signing_context(NETWORK, PARAMETERS),
        if PARAMETERS == ParameterSet::Sha2_128f {
            &b"ZCASH/PQ/OUT/main\x00\x01"[..]
        } else {
            &b"ZCASH/PQ/OUT/main\x00\x02"[..]
        }
    );
}

#[test]
fn every_undefined_scheme_is_restricted_at_creation_and_cannot_be_spent() {
    let body = Code(vec![0x51]);
    let script = output_script(PARAMETERS, &body).unwrap();

    // Schemes 3 through 16 are in the namespace and define nothing, so an output naming
    // one is rejected when it is created and yields no output to spend. All fourteen are
    // checked, not a sample, because each is a separate opcode in the namespace.
    for scheme in 3..=16u8 {
        let mut changed = script.clone();
        changed.0[1] = 0x50 + scheme;
        assert_eq!(
            parse_output(&changed),
            Err(Error::UnsupportedScheme(scheme))
        );
        assert_eq!(
            classify_created_output(&changed),
            CreatedOutput::Malformed(Error::UnsupportedScheme(scheme))
        );
        // The guard covers undefined schemes too, so one cannot be swept through the
        // legacy evaluator either, even though nothing will ever define how to spend it.
        assert_eq!(
            script::Raw::from_raw_parts(Vec::new(), changed.0.clone())
                .eval(flags() | Flags::PqOutputs, &checker()),
            Err((
                script::ComponentType::PubKey,
                script::Error::PqNamespace
            ))
        );
    }

    // The namespace is exactly the sixteen scheme opcodes: every one is recognized as
    // being in it, while only the two defined ones parse into an output.
    for scheme in 1..=16u8 {
        let mut changed = script.clone();
        changed.0[1] = 0x50 + scheme;
        assert!(script::is_pq_namespace(&changed.0));
        assert_eq!(
            parse_output(&changed).is_ok(),
            ParameterSet::from_scheme(scheme).is_some()
        );
    }
}

#[test]
fn the_builder_writes_a_recognized_output_of_a_defined_scheme() {
    let body = Code(vec![0x51]);
    let commitment = sha256::hash(&body.0);
    let value = Zatoshis::const_from_u64(100);

    let mut builder = crate::builder::TransparentBuilder::empty();
    builder
        .add_pq_output(PARAMETERS, &commitment, value)
        .unwrap();

    let outputs = builder.outputs();
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0].value(), value);
    assert_eq!(
        outputs[0].script_pubkey().0.0,
        output_script(PARAMETERS, &body).unwrap().0
    );
    // The builder takes a parameter set rather than a script, so there is no way through it
    // to create an output in a scheme nothing defines, and what it writes parses back as
    // a PQ output of this scheme.
    assert_eq!(
        classify_created_output(&outputs[0].script_pubkey().0),
        CreatedOutput::Pq(PARAMETERS)
    );
}

#[test]
fn near_misses_of_the_namespace_are_legacy_outputs() {
    let body = Code(vec![0x51]);
    let script = output_script(PARAMETERS, &body).unwrap();
    let commitment = sha256::hash(&body.0);

    // A script that is not byte-exact is not in the namespace, and unlike under the
    // previous marker it keeps the legacy rules rather than becoming a malformed PQ
    // output: these shapes really are spendable under those rules and may already have an
    // owner, so claiming them here would stop whoever holds one from spending it.
    let mut trailing = script.0.clone();
    trailing.push(0);
    let mut wide_push = script.0.clone();
    wide_push[2] = 0x4c;
    let mut non_minimal_push = vec![FORMAT, PARAMETERS.scheme_opcode(), 0x4c, 0x20];
    non_minimal_push.extend_from_slice(&commitment);
    let mut p2wsh = vec![0x00, 0x20];
    p2wsh.extend_from_slice(&commitment);
    let mut taproot = vec![0x51, 0x20];
    taproot.extend_from_slice(&commitment);
    let mut scheme_is_op_0 = script.0.clone();
    scheme_is_op_0[1] = 0x00;
    let mut scheme_is_reserved = script.0.clone();
    scheme_is_reserved[1] = 0x50;
    for near_miss in [
        vec![FORMAT],
        vec![FORMAT, PARAMETERS.scheme_opcode()],
        vec![FORMAT, PARAMETERS.scheme_opcode(), COMMITMENT_BYTES as u8],
        script.0[..OUTPUT_BYTES - 1].to_vec(),
        trailing,
        wide_push,
        non_minimal_push,
        p2wsh,
        taproot,
        scheme_is_op_0,
        scheme_is_reserved,
    ] {
        let near_miss = Code(near_miss);
        assert!(
            !script::is_pq_namespace(&near_miss.0),
            "unexpectedly in the namespace: {}",
            hex::encode(&near_miss.0)
        );
        assert_eq!(parse_output(&near_miss), Ok(None));
        assert_eq!(classify_created_output(&near_miss), CreatedOutput::Legacy);
    }
}

#[test]
fn shapes_the_namespace_claims_but_this_format_does_not_define_are_restricted() {
    let body = Code(vec![0x51]);
    let script = output_script(PARAMETERS, &body).unwrap();

    // The namespace is wider than the one format defined here: byte 0 names the format,
    // byte 1 the signature scheme, and byte 2 is any direct push running to the end of the
    // script. Claiming that whole shape now is what lets a later format be defined inside
    // it, because a shape left unclaimed cannot be taken back without a second consensus
    // change. Until a format is defined, every shape the namespace holds and this format
    // does not define has to be refused rather than fall through to the legacy rules.
    let mut restricted = Vec::new();
    // Formats other than 0, none of which is defined yet.
    for format in 0x51..=0x60u8 {
        let mut other_format = script.0.clone();
        other_format[0] = format;
        restricted.push((other_format, Error::UnsupportedFormat(format)));
    }
    // Commitment lengths other than the 32 bytes format 0 fixes, including both ends of
    // what a single direct push can carry.
    for length in [1usize, 20, 31, 33, 0x4b] {
        let mut wrong_length = vec![FORMAT, PARAMETERS.scheme_opcode(), length as u8];
        wrong_length.resize(HEADER_BYTES + length, 7);
        restricted.push((wrong_length, Error::UnsupportedCommitmentLength(length)));
    }

    for (shape, expected) in restricted {
        let shape = Code(shape);
        assert!(
            script::is_pq_namespace(&shape.0),
            "unexpectedly outside the namespace: {}",
            hex::encode(&shape.0)
        );
        assert_eq!(parse_output(&shape), Err(expected.clone()));
        assert_eq!(
            classify_created_output(&shape),
            CreatedOutput::Malformed(expected)
        );
        // The guard keys on the namespace alone, so the legacy evaluator refuses these
        // too rather than accepting the empty scriptSig that would otherwise satisfy them.
        assert_eq!(
            script::Raw::from_raw_parts(Vec::new(), shape.0.clone())
                .eval(flags() | Flags::PqOutputs, &checker()),
            Err((script::ComponentType::PubKey, script::Error::PqNamespace))
        );
    }
}

#[test]
fn other_output_shapes_stay_legacy() {
    let body = Code(vec![0x51]);

    // Every other output shape is legacy, and stays spendable under the legacy rules.
    for legacy_output in [
        p2sh_output(&body.0).0,
        Script::from(TransparentAddress::PublicKeyHash([1; 20]).script()).0,
        Code(vec![0x6a, 0x02, 1, 2]), // OP_RETURN data
        Code(vec![]),
        Code(vec![0x51]),
    ] {
        assert_eq!(parse_output(&legacy_output), Ok(None));
        assert_eq!(
            classify_created_output(&legacy_output),
            CreatedOutput::Legacy
        );
    }

    // The same commitment in a P2SH output is a different output under different rules:
    // it is not a PQ output, and legacy rules spend it, here successfully.
    let p2sh = p2sh_raw(&[], &body.0);
    assert_eq!(parse_output(&p2sh.pub_key), Ok(None));
    assert_eq!(p2sh.eval(flags(), &checker()), Ok(true));
}

#[test]
fn pq_arguments_and_committed_body_use_larger_bounds_after_authentication() {
    let body = vec![0x75, 0x51];
    let large = push(&vec![1; pq::MAX_PUSH_BYTES]);
    assert_eq!(check(&large, &body), Ok(true));
    // The same argument exceeds every legacy push bound.
    assert!(matches!(
        p2sh_raw(&large, &body).eval(flags(), &checker()),
        Err((_, script::Error::ScriptSize(_)))
    ));
    let oversized = push(&vec![1; pq::MAX_PUSH_BYTES + 1]);
    assert_eq!(
        check(&oversized, &body),
        Err(Error::Pq(pq::Error::PushSize))
    );
    // A longer-than-necessary encoding of an accepted argument is rejected.
    let mut non_minimal = vec![0x4d, 0x20, 0x00];
    non_minimal.extend_from_slice(&[1; 0x20]);
    assert_eq!(
        check(&non_minimal, &body),
        Err(Error::Pq(pq::Error::PushEncoding))
    );

    // This valid body exceeds legacy P2SH's 520-byte redeem-script push limit.
    let mut body = push(&[1; 500]);
    body.push(0x75);
    body.extend_from_slice(&push(&[1; 500]));
    body.extend_from_slice(&[0x75, 0x51]);
    assert_eq!(check(&[], &body), Ok(true));
    let mut too_large = body;
    too_large.resize(pq::MAX_SCRIPT_BYTES + 1, 0);
    // The size bound is applied before the commitment is computed over those bytes.
    assert!(matches!(
        check(&[], &too_large),
        Err(Error::Pq(pq::Error::Script(script::Error::ScriptSize(_))))
    ));
    // An output cannot be built for a body no spend could execute either.
    assert!(output_script(PARAMETERS, &Code(vec![0; pq::MAX_SCRIPT_BYTES])).is_ok());
    assert!(output_script(PARAMETERS, &Code(vec![0; pq::MAX_SCRIPT_BYTES + 1])).is_err());
}

#[test]
fn full_input_bounds_include_the_committed_body_and_its_push() {
    // Arguments of the largest accepted size, with a body that consumes all of them.
    let large = push(&vec![1; pq::MAX_PUSH_BYTES]);
    let count = (pq::MAX_INPUT_BYTES - 64) / large.len();
    let mut arguments: Vec<u8> = (0..count).flat_map(|_| large.clone()).collect();
    let mut body = vec![0x75; count + 1];
    body.push(0x51);
    // One filler argument brings the complete serialized input to exactly the bound.
    let filler = pq::MAX_INPUT_BYTES - arguments.len() - push(&body).len() - 3;
    arguments.extend(push(&vec![1; filler]));
    let serialized = input(&arguments, &body);
    assert_eq!(serialized.len(), pq::MAX_INPUT_BYTES);
    let previous_output = output(&body).0;
    assert_eq!(check_output(&previous_output, &serialized), Ok(true));
    let mut over = serialized;
    over.insert(0, 0);
    assert_eq!(
        check_output(&previous_output, &over),
        Err(Error::Pq(pq::Error::InputSize))
    );

    // Neither an empty final stack nor a leftover argument satisfies a PQ output.
    assert_eq!(check(&[0x51], &[]), Ok(true));
    assert_eq!(check(&[], &[]), Err(clean_stack()));
    assert_eq!(check(&[0x51, 0x51], &[]), Err(clean_stack()));
    assert_eq!(check(&vec![0; 999], &[]), Err(clean_stack()));
    assert!(matches!(
        check(&vec![0; 1000], &[]),
        Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(
            _,
            InterpreterError::StackSize(_)
        ))))
    ));
}

#[test]
fn preliminary_scan_rejects_malformed_input_without_executing_it() {
    let previous_output = output(&[0x51]).0;
    for (serialized, error) in [
        (vec![], pq::Error::MissingScript),
        (vec![0x4d], pq::Error::TruncatedPush),
        (vec![0x4d, 1], pq::Error::TruncatedPush),
        (vec![0x4d, 1, 0], pq::Error::TruncatedPush),
        (vec![0x4e, 255, 255, 255, 255], pq::Error::PushSize),
        (vec![0x4c, 1, 0x20], pq::Error::PushEncoding),
        (vec![0xac], pq::Error::NotPushOnly),
    ] {
        assert_eq!(
            check_output(&previous_output, &serialized),
            Err(Error::Pq(error))
        );
    }
    // Missing the final script cannot turn an ordinary argument into PQ authority.
    assert_eq!(
        check_output(&previous_output, &push(&[0x52])),
        Err(Error::CommitmentMismatch)
    );
}

#[test]
fn callback_receives_the_committed_body_and_a_failed_check_ends_the_spend() {
    let mut body = vec![0x76, u8::try_from(crypto::PUBLIC_KEY_BYTES).unwrap()]; // DUP argument; push key
    body.extend_from_slice(&[0; crypto::PUBLIC_KEY_BYTES]);
    body.extend_from_slice(&[0xac, 0x75, u8::try_from(crypto::PUBLIC_KEY_BYTES).unwrap()]); // CHECKSIG DROP; push key
    body.extend_from_slice(&[0; crypto::PUBLIC_KEY_BYTES]);
    body.push(0xac);
    let mut signature = vec![0; crypto::SIGNATURE_BYTES];
    signature.push(1);
    let serialized = input(&push(&signature), &body);
    let previous_output = output(&body).0;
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
    let parsed = parse_output(&previous_output).unwrap().unwrap();
    // A non-empty signature that fails ends the spend at its first check.
    assert_eq!(
        parsed.verify_spend(NETWORK, SignedHashTypes::Zip244, &serialized, &checker),
        Err(null_fail(zcash_script::op::CHECKSIG))
    );
    assert_eq!(calls.get(), 1);
    // The body has two checks, but one signature's worth of input pays for only one.
    let selected = parsed.authenticate_spend(&serialized).unwrap();
    assert_eq!(pq::signature_check_count(&Code(body.clone())), 2);
    assert_eq!(selected.sig_op_count(), 1);
    assert_eq!(selected.body(), body);
    // A changed commitment no longer authenticates the same script, a changed scheme
    // selects rules that do not exist, and a changed scheme push is not an encoding.
    let mut changed = previous_output.clone();
    changed.0[HEADER_BYTES + 2] ^= 1;
    assert_eq!(
        check_output(&changed, &serialized),
        Err(Error::CommitmentMismatch)
    );
    // Naming a scheme nothing defines leaves an output in the namespace with no rules,
    // which is restricted rather than spendable. Set rather than flipped, so the scheme
    // is undefined for either parameter set.
    let mut rescheme = previous_output.clone();
    rescheme.0[1] = 0x50 + 5;
    assert_eq!(
        parse_output(&rescheme),
        Err(Error::UnsupportedScheme(5))
    );
    // Changing the commitment's push opcode takes the script out of the namespace
    // altogether, so it is a legacy output and not a malformed PQ one.
    let mut reframed = previous_output;
    reframed.0[2] ^= 1;
    assert_eq!(parse_output(&reframed), Ok(None));
}

/// A key of this scheme, from a seed made of `id`.
fn signing_key(id: u8) -> crypto::SigningKey {
    crypto::SigningKey::from_seed(&[id; crypto::SEED_BYTES])
}

const DIGEST: [u8; 32] = [42; 32];

/// A signature by `key` over [`DIGEST`] in this network's context, with its selector.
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
    let parsed = parse_output(&output(body).0).unwrap().unwrap();
    let count = parsed.authenticate_spend(&serialized).unwrap().sig_op_count();
    (
        parsed.verify_spend(NETWORK, SignedHashTypes::Zip244, &serialized, &checker),
        count,
    )
}

/// A single-key body and a valid signature for it over [`DIGEST`], hash type byte last.
fn single_key_spend() -> (Vec<u8>, Vec<u8>) {
    let key = signing_key(3);
    let mut body = push(&key.public_key());
    body.push(0xac); // CHECKSIG
    (body, signature_by(&key))
}

/// `signature` with its hash type byte replaced.
fn naming(signature: &[u8], hash_type: u8) -> Vec<u8> {
    let mut renamed = signature.to_vec();
    *renamed.last_mut().unwrap() = hash_type;
    renamed
}

/// The library enforces which hash types a signature may name, and does not leave it to
/// the digest callback. [`fixed_digest`] is the careless callback: it returns one digest
/// whatever hash type it is asked for, as a caller might for a transaction version whose
/// digest does not depend on the hash type.
#[test]
fn the_all_only_rule_does_not_depend_on_the_digest_callback() {
    let (body, signature) = single_key_spend();
    let verify = |hash_types, signature: &[u8]| {
        let checker = CallbackTransactionSignatureChecker {
            sighash: &fixed_digest,
            lock_time: 0,
            is_final: false,
        };
        parse_output(&output(&body).0)
            .unwrap()
            .unwrap()
            .verify_spend(
                NETWORK,
                hash_types,
                &input(&push(signature), &body),
                &checker,
            )
    };
    let both = [SignedHashTypes::Zip244, SignedHashTypes::AllOnly];

    for hash_types in both {
        assert_eq!(verify(hash_types, &signature), Ok(true), "{hash_types:?}");
    }
    // NONE, SINGLE, and the ANYONECANPAY forms of all three: accepted where the six
    // ZIP 244 hash types are allowed, since this callback gives each the signed digest,
    // and refused where only SIGHASH_ALL is.
    for hash_type in [0x02, 0x03, 0x81, 0x82, 0x83] {
        assert_eq!(
            verify(SignedHashTypes::Zip244, &naming(&signature, hash_type)),
            Ok(true),
            "hash type {hash_type:#04x}"
        );
        assert_eq!(
            verify(SignedHashTypes::AllOnly, &naming(&signature, hash_type)),
            Err(script_error(
                zcash_script::op::CHECKSIG,
                InterpreterError::SigHashNotAll
            )),
            "hash type {hash_type:#04x}"
        );
    }
    // A byte that is none of the six hash types is refused as an undefined hash type under
    // either rule, since the byte is decoded before the rule is applied.
    use zcash_script::signature::{Error as SignatureError, InvalidHashType};
    for (hash_type, invalid) in [
        (0x00, InvalidHashType::InvalidSignedOutputs),
        (0x04, InvalidHashType::ExtraBitsSet(0x04)),
        (0x80, InvalidHashType::InvalidSignedOutputs),
        (0xff, InvalidHashType::ExtraBitsSet(0x7c)),
    ] {
        for hash_types in both {
            assert_eq!(
                verify(hash_types, &naming(&signature, hash_type)),
                Err(script_error(
                    zcash_script::op::CHECKSIG,
                    InterpreterError::from(SignatureError::from(invalid))
                )),
                "hash type {hash_type:#04x} under {hash_types:?}"
            );
        }
    }
    // An empty signature is a key declining to sign. It names no hash type, so neither
    // rule has anything to refuse.
    for hash_types in both {
        assert_eq!(verify(hash_types, &[]), Ok(false), "{hash_types:?}");
    }
}

/// A check is charged to the input's byte budget before its signature is examined, and the
/// hash type is part of the signature. So a signature naming a refused hash type in an
/// input that cannot pay for the check is reported as over budget, and as a refused hash
/// type only once the check is paid for.
#[test]
fn a_refused_hash_type_is_reported_after_the_budget_charge() {
    let (body, signature) = single_key_spend();
    let arguments = push(&naming(&signature, 0x81));
    let verify = |input_bytes| {
        let checker = CallbackTransactionSignatureChecker {
            sighash: &no_digest,
            lock_time: 0,
            is_final: false,
        };
        crate::pq::script::verify_script(
            PARAMETERS,
            &arguments,
            &Code(body.clone()),
            signing_context(NETWORK, PARAMETERS),
            SignedHashTypes::AllOnly,
            &checker,
            input_bytes,
        )
        .map_err(Error::Pq)
    };
    assert_eq!(
        verify(crypto::SIGNATURE_BYTES - 1),
        Err(script_error(
            zcash_script::op::CHECKSIG,
            InterpreterError::PqCheckBudget
        ))
    );
    // No digest is requested for it either: the callback here panics if asked.
    assert_eq!(
        verify(crypto::SIGNATURE_BYTES),
        Err(script_error(
            zcash_script::op::CHECKSIG,
            InterpreterError::SigHashNotAll
        ))
    );
}

/// The opcode a spend failed at and the error it failed with.
fn failed_at(result: Result<bool, Error>) -> (Vec<u8>, InterpreterError) {
    match result {
        Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(Some(opcode), error)))) => {
            (Vec::from(&opcode), error)
        }
        other => panic!("expected a script opcode to fail, got {other:?}"),
    }
}

/// The rule that a signature names `SIGHASH_ALL` is the checker's, so it holds at every
/// opcode that checks a signature, not only at `CHECKSIG`.
#[test]
fn the_all_only_rule_applies_to_checksigverify_and_checksigadd() {
    let verify = |hash_types, arguments: &[u8], body: &[u8]| {
        let checker = CallbackTransactionSignatureChecker {
            sighash: &fixed_digest,
            lock_time: 0,
            is_final: false,
        };
        parse_output(&output(body).0)
            .unwrap()
            .unwrap()
            .verify_spend(NETWORK, hash_types, &input(arguments, body), &checker)
    };

    // `<K> CHECKSIGVERIFY 1`.
    let key = signing_key(3);
    let mut body = push(&key.public_key());
    body.extend_from_slice(&[0xad, 0x51]);
    let signature = signature_by(&key);
    assert_eq!(
        verify(SignedHashTypes::AllOnly, &push(&signature), &body),
        Ok(true)
    );
    let renamed = push(&naming(&signature, 0x81));
    assert_eq!(verify(SignedHashTypes::Zip244, &renamed, &body), Ok(true));
    assert_eq!(
        failed_at(verify(SignedHashTypes::AllOnly, &renamed, &body)),
        (vec![0xad], InterpreterError::SigHashNotAll)
    );

    // A 2-of-3 threshold, signed by the first two keys. The first key's slot is on top,
    // so the arguments go in reverse key order, with an empty item for the third key.
    let keys = [1, 2, 3].map(signing_key);
    let body = threshold_body(&keys, 2);
    let slots = |first: u8, second: u8| -> Vec<u8> {
        [
            vec![0x00],
            push(&naming(&signature_by(&keys[1]), second)),
            push(&naming(&signature_by(&keys[0]), first)),
        ]
        .concat()
    };
    assert_eq!(
        verify(SignedHashTypes::AllOnly, &slots(0x01, 0x01), &body),
        Ok(true)
    );
    // One otherwise valid signature names 0x81 and the other 0x01: the spend fails at
    // the opcode that checks the one naming 0x81, whichever slot it is in.
    for (first, second, opcode) in [(0x01, 0x81, pq::OP_CHECKSIGADD), (0x81, 0x01, 0xac)] {
        let arguments = slots(first, second);
        assert_eq!(
            verify(SignedHashTypes::Zip244, &arguments, &body),
            Ok(true),
            "hash types {first:#04x} and {second:#04x}"
        );
        assert_eq!(
            failed_at(verify(SignedHashTypes::AllOnly, &arguments, &body)),
            (vec![opcode], InterpreterError::SigHashNotAll),
            "hash types {first:#04x} and {second:#04x}"
        );
    }
}

/// `<K1> CHECKSIG <K2> CHECKSIGADD ... <Kn> CHECKSIGADD <required> NUMEQUAL`.
fn threshold_body(keys: &[crypto::SigningKey], required: u8) -> Vec<u8> {
    let mut body = Vec::new();
    for (index, key) in keys.iter().enumerate() {
        body.extend(push(&key.public_key()));
        body.push(if index == 0 { 0xac } else { pq::OP_CHECKSIGADD });
    }
    body.push(0x50 + required);
    body.push(0x9c); // NUMEQUAL
    body
}

#[test]
fn a_two_of_three_checksigadd_spend_runs_two_checks() {
    let keys = [1, 2, 3].map(signing_key);
    let body = threshold_body(&keys, 2);
    // The first key's slot is on top, so the arguments go in reverse key order.
    let slots = |signers: [bool; 3]| -> Vec<u8> {
        signers
            .iter()
            .zip(&keys)
            .rev()
            .flat_map(|(signs, key)| if *signs { push(&signature_by(key)) } else { vec![0x00] })
            .collect()
    };
    for signers in [[true, true, false], [true, false, true], [false, true, true]] {
        assert_eq!(spend(&slots(signers), &body), (Ok(true), 2), "{signers:?}");
    }
    // One signature is not enough, and costs one check.
    assert_eq!(spend(&slots([false, false, true]), &body), (Ok(false), 1));
    // A signature in another key's slot is a failed signature, which ends the spend.
    let mut swapped = vec![0x00];
    swapped.extend(push(&signature_by(&keys[0])));
    swapped.extend(push(&signature_by(&keys[1])));
    assert_eq!(
        spend(&swapped, &body).0,
        Err(null_fail(zcash_script::op::CHECKSIG))
    );
}

#[test]
fn a_copied_real_signature_needs_another_signatures_worth_of_bytes() {
    let key = signing_key(1);
    // SWAP DROP, then DUP <K> CHECKSIGVERIFY <K> CHECKSIG: one signature, two checks,
    // and a junk argument below it the body discards.
    let mut body = vec![0x7c, 0x75, 0x76];
    body.extend(push(&key.public_key()));
    body.push(0xad);
    body.extend(push(&key.public_key()));
    body.push(0xac);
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
    assert_eq!(spend(&arguments(junk), &body), (Ok(true), 2));
    // One byte short of paying for the copy: the second check is refused before it runs.
    assert_eq!(
        spend(&arguments(junk - 1), &body),
        (
            Err(script_error(
                zcash_script::op::CHECKSIG,
                InterpreterError::PqCheckBudget
            )),
            1
        )
    );
}

#[test]
fn padding_that_pays_for_more_checks_than_the_script_has_counts_only_its_checks() {
    // DROP <K> CHECKSIG, with a signature-sized junk argument the body discards: the input
    // pays for two checks, but the script can only ever run one.
    let key = signing_key(1);
    let mut body = vec![0x75];
    body.extend(push(&key.public_key()));
    body.push(0xac);
    // The junk goes last, so it is on top for DROP.
    let mut arguments = push(&signature_by(&key));
    arguments.extend(push(&vec![0xee; crypto::SIGNATURE_BYTES]));
    assert!(input(&arguments, &body).len() >= 2 * crypto::SIGNATURE_BYTES);
    assert_eq!(spend(&arguments, &body), (Ok(true), 1));
}

#[test]
fn multisig_opcodes_are_refused_even_where_they_never_run() {
    let key = signing_key(1);
    // <K> CHECKSIG 0 IF CHECKMULTISIG ENDIF: a valid single-signer spend with a multisig
    // in a branch that never executes.
    let mut body = push(&key.public_key());
    body.extend([0xac, 0x00, 0x63, 0xae, 0x68]);
    assert_eq!(
        spend(&push(&signature_by(&key)), &body).0,
        Err(script_error(
            zcash_script::op::CHECKMULTISIG,
            InterpreterError::PqMultisig
        ))
    );
}


/// Times the worst block the budget allows against an ordinary full one and the copy attack
/// it replaces. Run with `cargo test --release --features pq -- --ignored worst_block`.
#[test]
#[ignore = "a timing measurement, not a check; run in release"]
fn worst_block_under_the_budget() {
    const BLOCK_BYTES: usize = 2_000_000;
    let key = signing_key(1);
    let signature = push(&signature_by(&key));
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: false,
    };
    // Verifies every input, returning the checks they passed or the checks run before
    // each was refused, and the time taken.
    let verify_block = |inputs: &[(Vec<u8>, Vec<u8>)], expect_valid: bool| {
        let start = std::time::Instant::now();
        for (arguments, body) in inputs {
            let serialized = input(arguments, body);
            let parsed = parse_output(&output(body).0).unwrap().unwrap();
            let result =
                parsed.verify_spend(NETWORK, SignedHashTypes::Zip244, &serialized, &checker);
            assert_eq!(result.is_ok(), expect_valid, "{result:?}");
        }
        start.elapsed()
    };
    // `checks` CHECKSIGVERIFYs and a final CHECKSIG, each with its own copy of the signature
    // in the input: the most checks an input can buy, at one signature's bytes apiece.
    let paid_input = |checks: usize| {
        let mut body = Vec::new();
        for index in 0..checks {
            body.extend(push(&key.public_key()));
            body.push(if index + 1 == checks { 0xac } else { 0xad });
        }
        (signature.repeat(checks), body)
    };

    // An ordinary full block: one signer per input.
    let single = paid_input(1);
    let ordinary: Vec<_> = core::iter::repeat_n(single.clone(), BLOCK_BYTES / input(&single.0, &single.1).len()).collect();
    let ordinary_time = verify_block(&ordinary, true);

    // The worst the budget allows: inputs as large as allowed, each running every check its
    // bytes pay for, then one more input for what is left of the block.
    let per_input = (pq::MAX_INPUT_BYTES - 2_000) / signature.len();
    let mut worst = Vec::new();
    let mut used = 0;
    let mut checks = 0;
    loop {
        let remaining = BLOCK_BYTES - used;
        let count = per_input.min(remaining / (signature.len() + 40 + crypto::PUBLIC_KEY_BYTES));
        if count == 0 {
            break;
        }
        let entry = paid_input(count);
        used += input(&entry.0, &entry.1).len();
        checks += count;
        worst.push(entry);
    }
    assert!(used <= BLOCK_BYTES);
    assert!(checks <= BLOCK_BYTES / crypto::SIGNATURE_BYTES);
    let worst_time = verify_block(&worst, true);

    // The copy attack: one signature checked a hundred times per input. Under the budget
    // each input is refused at its second check.
    let mut copies = push(&key.public_key());
    for _ in 0..99 {
        copies.extend([0x6e, 0xad]); // 2DUP CHECKSIGVERIFY
    }
    copies.push(0xac);
    let copy_entry = (signature.clone(), copies);
    let attack: Vec<_> = core::iter::repeat_n(copy_entry.clone(), BLOCK_BYTES / input(&copy_entry.0, &copy_entry.1).len()).collect();
    let attack_time = verify_block(&attack, false);

    let per_check = worst_time / u32::try_from(checks).unwrap();
    std::eprintln!(
        "{PARAMETERS:?}: ordinary block {} checks in {ordinary_time:?}; worst block {checks} checks \
         ({} inputs, {used} bytes) in {worst_time:?}; copy attack {} inputs refused in \
         {attack_time:?}, which before the budget was {} checks, about {:?} at {per_check:?} each",
        ordinary.len(),
        worst.len(),
        attack.len(),
        attack.len() * 100,
        per_check * u32::try_from(attack.len() * 100).unwrap(),
    );
}
