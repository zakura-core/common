//! Real-Bonsai spend boundary tests for `zcash_transparent::pq::output::PqOutput`:
//! - 174,080-byte (170 KiB) complete input script cap (Common #822)
//! - 20-of-200 acceptance vs 21-of-21 (`PqCheckBudget`) vs 20-of-201 (`OpCount`) with real Bonsai keys
//! - `OP_CHECKPQSIGADD` 4-byte/5-byte signed endpoints and BIP 65 CLTV 500,000,000 / `u32::MAX` endpoints
//! - FOOT-008: a real 40-byte Bonsai public key containing legacy opcode bytes `0xab..=0xaf`
//! - Context framing (`255`/`256` bytes), the one signing context every network shares,
//!   key/signature length bounds, and single-key non-malleability.

use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, Error as InterpreterError},
    pq::{self, OP_CHECKPQSIG, OP_CHECKPQSIGADD, SIGHASH_ALL},
    script::{self, Code},
    signature::HashType,
};
use zcash_transparent::pq::{
    self as tpq, ParameterSet,
    bonsai::{KeyMode, SEED_BYTES, SIGNATURE_BYTES, SigningKey},
    output::{Error, PqOutput, SIGNING_CONTEXT},
    single_key,
};

const PARAMS: ParameterSet = ParameterSet::Bonsai;
const DIGEST: [u8; 32] = [0x42; 32];

fn push(value: &[u8]) -> Vec<u8> {
    let mut out = match value {
        [] => return vec![0x00],
        [b @ 1..=16] => return vec![0x50 + b],
        [0x81] => return vec![0x4f],
        _ if value.len() <= 75 => vec![value.len() as u8],
        _ if value.len() <= 255 => vec![0x4c, value.len() as u8],
        _ if value.len() <= 65_535 => {
            let mut v = vec![0x4d];
            v.extend_from_slice(&(value.len() as u16).to_le_bytes());
            v
        }
        _ => {
            let mut v = vec![0x4e];
            v.extend_from_slice(&(value.len() as u32).to_le_bytes());
            v
        }
    };
    out.extend_from_slice(value);
    out
}

/// The format 0 commitment, computed apart from `commitment_to`: `BLAKE2b-256` over the
/// body bytes with the personalization `ZcashIP273Script` (Common #862).
fn commitment(data: &[u8]) -> [u8; 32] {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(b"ZcashIP273Script")
        .hash(data)
        .as_bytes()
        .try_into()
        .unwrap()
}

fn output(body: &[u8]) -> PqOutput {
    PqOutput::new(PARAMS, commitment(body))
}

fn input_from_raw_args(arguments: &[u8], body: &[u8]) -> Vec<u8> {
    let mut bytes = arguments.to_vec();
    bytes.extend_from_slice(&push(body));
    bytes
}

fn input_script(arguments: &[&[u8]], body: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for arg in arguments {
        bytes.extend_from_slice(&push(arg));
    }
    bytes.extend_from_slice(&push(body));
    bytes
}

fn signing_key(tag: u16) -> SigningKey {
    let mut seed = [0u8; SEED_BYTES];
    seed[..2].copy_from_slice(&tag.to_le_bytes());
    SigningKey::from_seed(KeyMode::Regular, &seed)
}

fn signature_by(key: &SigningKey) -> Vec<u8> {
    // Common #865 removed the hash-type byte: the argument is the bare signature.
    key.sign(&DIGEST, SIGNING_CONTEXT)
        .expect("Bonsai signing succeeds")
}

fn no_digest(_: &Code, _: &HashType) -> Option<[u8; 32]> {
    panic!("this input must not request a signature digest")
}

fn fixed_digest(_: &Code, _: &HashType) -> Option<[u8; 32]> {
    Some(DIGEST)
}

fn check(arguments: &[u8], body: &[u8]) -> Result<bool, Error> {
    let checker = CallbackTransactionSignatureChecker {
        sighash: &no_digest,
        lock_time: 0,
        is_final: false,
    };
    output(body).verify_spend(&input_from_raw_args(arguments, body), &checker)
}

fn spend(arguments: &[u8], body: &[u8]) -> (Result<bool, Error>, u32) {
    let raw = input_from_raw_args(arguments, body);
    let out = output(body);
    let sigops = out.authenticate_spend(&raw).unwrap().sig_op_count();
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: false,
    };
    (out.verify_spend(&raw, &checker), sigops)
}

// Properties: PP-1, PP-41
/// Complete PQ input script cap at 174,079 / 174,080 / 174,081 bytes through
/// `PqOutput::verify_spend` (Common #822: 170 KiB cap).
#[test]
fn revised_zip_complete_input_length_170kib() {
    let mut body = vec![0x75; 23]; // Drop the 22 full arguments and the filler.
    body.push(0x51);
    for size in [174_079usize, 174_080, 174_081] {
        let mut arguments = push(&vec![0x33; 7_812]).repeat(22);
        let filler = size - arguments.len() - push(&body).len() - 3;
        arguments.extend(push(&vec![0x33; filler]));
        assert_eq!(input_from_raw_args(&arguments, &body).len(), size);
        if size <= 174_080 {
            assert_eq!(check(&arguments, &body), Ok(true), "size {size}");
        } else {
            assert_eq!(
                check(&arguments, &body),
                Err(Error::Pq(pq::Error::InputSize)),
                "size {size}"
            );
        }
    }
}

// Properties: PP-1, PP-51, PP-79, PP-90, PP-100
/// Distinguishes candidate keys (capped at 200 by the 201-op limit) from non-empty signature
/// checks (capped at 20 by `MAX_INPUT_CHECKS`) with real Bonsai keys and signatures:
/// 20-of-21 passes, 21-of-21 fails `PqCheckBudget`, 20-of-200 passes, 20-of-201 fails `OpCount`,
/// and all four report `sig_op_count == 20`.
#[test]
fn revised_zip_candidate_keys_and_nonempty_checks() {
    let keys: Vec<_> = (1u16..=201).map(signing_key).collect();
    let signatures: Vec<_> = keys[..21]
        .iter()
        .map(|key| push(&signature_by(key)))
        .collect();
    for (candidates, required, valid) in [
        (21usize, 20usize, true),
        (21, 21, false),
        (200, 20, true),
        (201, 20, false),
    ] {
        let mut body = Vec::new();
        for (i, key) in keys[..candidates].iter().enumerate() {
            body.extend(push(&key.public_key()));
            body.push(if i == 0 {
                OP_CHECKPQSIG
            } else {
                OP_CHECKPQSIGADD
            });
        }
        body.extend(push(&[required as u8]));
        body.push(0x9c); // OP_NUMEQUAL
        let mut arguments = vec![0u8; candidates - required];
        for signature in signatures[..required].iter().rev() {
            arguments.extend(signature);
        }
        let (result, static_sigops) = spend(&arguments, &body);
        assert_eq!(
            result == Ok(true),
            valid,
            "{required}-of-{candidates}: {result:?}"
        );
        if required == 21 {
            assert!(matches!(
                result,
                Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(
                    _,
                    InterpreterError::PqCheckBudget
                ))))
            ));
        }
        if candidates == 201 {
            assert!(matches!(
                result,
                Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(
                    _,
                    InterpreterError::OpCount
                ))))
            ));
        }
        assert_eq!(static_sigops, 20);
    }
}

// Properties: PP-55, PP-77
/// Real Bonsai `OP_CHECKPQSIGADD` signed 4-byte endpoints: `i32::MAX` (`0x7fffffff`) increments
/// to the 5-byte `0x00_00_00_80_00` (`2^31`), and `-2,147,483,647` increments to `-2,147,483,646`.
#[test]
fn reviewed_boundaries_pqsigadd_preserves_exact_signed_number() {
    let key = signing_key(9);
    let signature = push(&signature_by(&key));
    let max_i32: &[u8] = &[0xff, 0xff, 0xff, 0x7f];
    let min_four_bytes: &[u8] = &[0xff, 0xff, 0xff, 0xff]; // -2,147,483,647
    for (count, incremented) in [
        (max_i32, &[0x00, 0x00, 0x00, 0x80, 0x00][..]),
        (min_four_bytes, &[0xfe, 0xff, 0xff, 0xff][..]),
    ] {
        for (arg, expected) in [(signature.as_slice(), incremented), (&[0][..], count)] {
            let mut body = push(count);
            body.extend(push(&key.public_key()));
            body.push(OP_CHECKPQSIGADD);
            body.extend(push(expected));
            body.push(0x87); // OP_EQUAL compares returned bytes
            assert_eq!(spend(arg, &body).0, Ok(true));
        }
    }
}

// Properties: PP-28, PP-53
/// BIP 65 CLTV height/timestamp boundary (`499_999_999` vs `500_000_000`), final sequence
/// rejection, and 5-byte `u32::MAX` timestamp through `PqOutput::verify_spend`.
#[test]
fn reviewed_boundaries_cltv_distinguishes_height_time_and_final_sequence() {
    for (operand, lock_time, final_sequence, expected) in [
        (499_999_999u32, 499_999_998u32, false, false),
        (499_999_999, 499_999_999, false, true),
        (499_999_999, 500_000_000, false, false),
        (500_000_000, 499_999_999, false, false),
        (500_000_000, 500_000_000, false, true),
        (500_000_000, 500_000_001, false, true),
        (500_000_000, 500_000_001, true, false),
        (u32::MAX, u32::MAX, false, true),
    ] {
        let mut bytes = operand.to_le_bytes().to_vec();
        if bytes[3] & 0x80 != 0 {
            bytes.push(0); // 5th byte keeps unsigned timestamp positive
        }
        let mut body = push(&bytes);
        body.extend([0xb1, 0x75, 0x51]); // CHECKLOCKTIMEVERIFY DROP TRUE
        let checker = CallbackTransactionSignatureChecker {
            sighash: &no_digest,
            lock_time: i64::from(lock_time),
            is_final: final_sequence,
        };
        let result = output(&body).verify_spend(&input_from_raw_args(&[], &body), &checker);
        if expected {
            assert_eq!(result, Ok(true));
        } else {
            assert!(matches!(
                result,
                Err(Error::Pq(pq::Error::Script(script::Error::Interpreter(
                    _,
                    InterpreterError::UnsatisfiedLockTime
                ))))
            ));
        }
    }
}

// Properties: PP-52, PP-144
/// FOOT-008: a random 40-byte Bonsai public key contains one of `0xab..=0xaf` (OP_CODESEPARATOR
/// and the four legacy signature opcodes) with probability ~46.7%. Inside a push, those bytes
/// are key data and MUST verify cleanly without triggering `Disabled` / `PqLegacyCheckSig` /
/// `PqMultisig`.
#[test]
fn foot_008_40_byte_bonsai_key_containing_legacy_opcode_bytes_passes() {
    // Find a real Bonsai key whose 40-byte public key contains at least one byte in 0xab..=0xaf.
    let key = (1u16..=64)
        .map(signing_key)
        .find(|k| k.public_key().iter().any(|b| (0xab..=0xaf).contains(b)))
        .expect("a real 40-byte Bonsai key containing 0xab..=0xaf must be found quickly");
    let pk = key.public_key();
    assert!(pk.iter().any(|b| (0xab..=0xaf).contains(b)));

    let body = single_key::body(PARAMS, &pk).unwrap();
    let sig_arg = push(&signature_by(&key));
    let (res, sigops) = spend(&sig_arg, &body.0);
    assert_eq!(
        res,
        Ok(true),
        "real Bonsai key containing legacy opcode byte must verify"
    );
    assert_eq!(sigops, 1);

    // Also verify a 40-byte pushed key containing ALL FIVE bytes `0xab..=0xaf` passes scanning
    // and evaluation (with empty sig + OP_NOT -> Ok(true), and `sig_op_count == 1`).
    let mut synthetic_pk = [0x11u8; 40];
    synthetic_pk[..5].copy_from_slice(&[0xab, 0xac, 0xad, 0xae, 0xaf]);
    let mut syn_body = push(&synthetic_pk);
    syn_body.extend([OP_CHECKPQSIG, 0x91]); // CHECKPQSIG OP_NOT
    let (res, sigops) = spend(&[0x00], &syn_body);
    assert_eq!(res, Ok(true));
    // Budget is floor(45 / 7,812) = 0 for an empty-sig spend, while static opcode count is 1.
    assert_eq!(sigops, 0);
    assert_eq!(pq::signature_check_count(&Code(syn_body)), 1);
}

// Properties: PP-38, PP-39, PP-68, PP-71, PP-72, PP-73, PP-142
/// Context length boundaries (255 passes vs 256 fails), the one signing context that every
/// network shares, Bonsai key/signature length enforcement (on both empty and non-empty signatures), and
/// single-bit flip rejection in signatures and public keys.
#[test]
fn key_signature_length_and_context_framing_with_bonsai_verifier() {
    let key = signing_key(42);
    let pk = key.public_key();
    // Common #871 fixed one context for every network, format and scheme.
    assert_eq!(SIGNING_CONTEXT, b"ZcashT");

    // Context framing boundary: 255 bytes succeeds, 256 bytes fails both sign and verify.
    let ctx_255 = vec![0x33u8; 255];
    let ctx_256 = vec![0x33u8; 256];
    let sig_255 = key.sign(&DIGEST, &ctx_255).expect("255B ctx signs");
    assert_eq!(sig_255.len(), SIGNATURE_BYTES);
    assert!(tpq::verify(PARAMS, &pk, &DIGEST, &ctx_255, &sig_255).is_ok());
    assert!(key.sign(&DIGEST, &ctx_256).is_err());
    assert!(tpq::verify(PARAMS, &pk, &DIGEST, &ctx_256, &sig_255).is_err());

    // `PqOutput::verify_spend` takes no network: it verifies under `SIGNING_CONTEXT` alone.
    let body = single_key::body(PARAMS, &pk).unwrap();
    let pq_out = PqOutput::committing_to(PARAMS, &body).unwrap();
    let good = signature_by(&key);
    assert_eq!(good.len(), SIGNATURE_BYTES);
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: true,
    };
    assert_eq!(
        pq_out.verify_spend(&input_script(&[&good], &body.0), &checker),
        Ok(true)
    );
    // A signature under any other context fails, including each retired per-network context.
    for other in [
        &b"ZCASH/PQ/OUT/main\x00\x01"[..],
        b"ZCASH/PQ/OUT/test\x00\x01",
        b"ZCASH/PQ/OUT/regtest\x00\x01",
        b"ZcashS",
        b"ZcashT\x00",
        b"",
    ] {
        let foreign = key.sign(&DIGEST, other).expect("Bonsai signing succeeds");
        assert!(
            pq_out
                .verify_spend(&input_script(&[&foreign], &body.0), &checker)
                .is_err(),
            "context {other:?}"
        );
    }

    let run_check = |sig_item: &[u8], pk_item: &[u8], drop_result: bool| {
        let mut b = push(pk_item);
        b.push(OP_CHECKPQSIG);
        if drop_result {
            b.extend([0x75, 0x51]); // DROP OP_1
        }
        output(&b).verify_spend(&input_script(&[sig_item], &b), &checker)
    };

    // Signature length boundaries: 7,811 and 7,813 bytes fail, and so does one byte. The
    // 7,813-byte case is a signature that still carries the retired hash-type byte.
    assert!(run_check(&good, &pk, true) == Ok(true));
    assert!(run_check(&good[..SIGNATURE_BYTES - 1], &pk, true).is_err());
    let mut long = good.clone();
    long.push(SIGHASH_ALL);
    assert!(run_check(&long, &pk, true).is_err());
    assert!(run_check(&[SIGHASH_ALL], &pk, true).is_err());

    // Key length boundaries (0 / 20 / 39 / 41) rejected on BOTH empty and non-empty signatures.
    let mut pk41 = pk.to_vec();
    pk41.push(0);
    for bad_pk in [&[][..], &pk[..20], &pk[..39], &pk41[..]] {
        assert!(
            run_check(&[], bad_pk, true).is_err(),
            "empty sig, pk len {}",
            bad_pk.len()
        );
        assert!(
            run_check(&good, bad_pk, true).is_err(),
            "good sig, pk len {}",
            bad_pk.len()
        );
    }

    // Empty signature with valid 40-byte key returns Ok(false) (not Err).
    assert_eq!(run_check(&[], &pk, false), Ok(false));
    assert_eq!(run_check(&[], &pk, true), Ok(true));

    // Single-bit flips in signature or key fail spend.
    for i in [0usize, 1, 100, 3_000, SIGNATURE_BYTES - 1] {
        let mut s = good.clone();
        s[i] ^= 1;
        assert!(run_check(&s, &pk, true).is_err(), "sig flip at {i}");
    }
    for i in [0usize, 19, 20, 39] {
        let mut k = pk;
        k[i] ^= 0x80;
        assert!(run_check(&good, &k, true).is_err(), "pk flip at {i}");
    }
}

// Properties: PP-2, PP-7, PP-43, PP-57, PP-70, PP-138, PP-145
/// Single-key spend has a unique wire spelling: prepended/appended/inserted pushes,
/// non-minimal push encodings, empty signature, and single-bit flips across headers, signature
/// sample offsets, and body all fail `PqOutput::verify_spend`.
#[test]
fn single_key_input_script_has_no_second_spelling() {
    let key = signing_key(7);
    let body = single_key::body(PARAMS, &key.public_key()).unwrap();
    let pq_out = PqOutput::committing_to(PARAMS, &body).unwrap();
    let sig = signature_by(&key);
    let script = input_script(&[&sig], &body.0);
    let checker = CallbackTransactionSignatureChecker {
        sighash: &fixed_digest,
        lock_time: 0,
        is_final: true,
    };
    assert_eq!(pq_out.verify_spend(&script, &checker), Ok(true));

    let cut = 3 + SIGNATURE_BYTES;
    let mut variants: Vec<(&str, Vec<u8>)> = Vec::new();
    for extra in [vec![0x00u8], vec![0x51], vec![0x01, 0x07], vec![0x4f]] {
        variants.push(("prepend", [extra.as_slice(), &script].concat()));
        variants.push(("append", [script.as_slice(), &extra].concat()));
        variants.push((
            "insert",
            [&script[..cut], extra.as_slice(), &script[cut..]].concat(),
        ));
    }
    // Non-minimal PUSHDATA4 for sig and PUSHDATA1 for 42B body.
    variants.push((
        "sig as PUSHDATA4",
        [&[0x4eu8, 0x84, 0x1e, 0, 0][..], &script[3..]].concat(),
    ));
    variants.push((
        "body as PUSHDATA1",
        [&script[..cut], &[0x4c, 0x2a], &script[cut + 1..]].concat(),
    ));
    // Empty signature declines to sign.
    variants.push(("empty sig", [&[0x00u8][..], &script[cut..]].concat()));

    for (name, mutated) in variants {
        assert_ne!(
            pq_out.verify_spend(&mutated, &checker),
            Ok(true),
            "{name} must not authorize spend"
        );
    }

    // Bit flips across push headers, 64 signature offsets, the last signature byte, and the
    // entire body.
    let mut offsets: Vec<usize> = (0..3).collect();
    offsets.extend((0..64).map(|i| 3 + i * 122));
    offsets.extend(cut - 1..script.len());
    for off in offsets {
        for bit in 0..8 {
            let mut mutated = script.clone();
            mutated[off] ^= 1 << bit;
            assert_ne!(
                pq_out.verify_spend(&mutated, &checker),
                Ok(true),
                "flip at {off} bit {bit} must not authorize spend"
            );
        }
    }

    // `PqOutput::committing_to` enforces MAX_BODY_BYTES = 10,000.
    assert!(PqOutput::committing_to(PARAMS, &Code(vec![0x51; 10_000])).is_ok());
    assert!(PqOutput::committing_to(PARAMS, &Code(vec![0x51; 10_001])).is_err());
}
