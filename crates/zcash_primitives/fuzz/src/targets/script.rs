//! `pq_script`: one PQ input against one coin, under a fixed digest.
//!
//! Production entry points compared with the reference:
//! - `PqOutput::verify_spend` (the path every PQ input takes);
//! - `zcash_script::pq::SpendingInput::scan` with `eval_script`, under a checker written to
//!   the specification, which must reach the same verdict as `verify_spend`;
//! - `PqOutput::authenticate_spend` and `PqSpend::sig_op_count`;
//! - `zcash_script::pq::check_body` and `PqOutput::committing_to`;
//! - `single_key::body` and `single_key::commitment`.

use crate::build;
use crate::input::Input;
use crate::keys;
use crate::production as prod;
use crate::reference::script::{self as rs, Coin, SpendContext};
use crate::soak::Stats;

pub static STATS: Stats = Stats::new("pq_script", crate::soak::SPEND_MILESTONES);

pub fn digest() -> [u8; 32] {
    keys::derive(b"script digest")[..32].try_into().unwrap()
}

fn other_digest() -> [u8; 32] {
    keys::derive(b"script other digest")[..32]
        .try_into()
        .unwrap()
}

fn hex(bytes: &[u8]) -> String {
    const MAX: usize = 160;
    let shown: String = bytes.iter().take(MAX).map(|b| format!("{b:02x}")).collect();
    if bytes.len() > MAX {
        format!("{shown}... ({} bytes)", bytes.len())
    } else {
        shown
    }
}

pub fn run(data: &[u8]) {
    let mut input = Input::new(data);
    let mut spend = if input.one_in(3) {
        build::valid_spend(&mut input)
    } else {
        build::spend(&mut input)
    };
    if input.one_in(8) {
        // An input script, an argument or an operation count at, just under or just over its
        // limit.
        let delta = input.below(3);
        match input.u8() % 3 {
            0 => build::fit_to_length(&mut spend, rs::MAX_INPUT_SCRIPT_BYTES + delta - 1),
            1 => build::add_argument(&mut spend, rs::MAX_ARGUMENT_BYTES + delta - 1),
            _ => build::fit_operations(&mut spend, rs::MAX_OPS + delta - 1),
        }
    }
    let lock_time = match input.u8() % 4 {
        0 => 0,
        1 => input.u32() % 500_000_000,
        2 => 500_000_000 + input.u32() % 1_000_000_000,
        _ => input.u32(),
    };
    let sequence = if input.bool() { u32::MAX } else { input.u32() };
    let digest = digest();
    let script = build::render(&spend, &digest, rs::context());
    let commitment = match input.u8() % 16 {
        0 => input.array(),
        1 => {
            let mut c = rs::commitment(&spend.body);
            c[input.below(32)] ^= 1 << (input.u8() % 8);
            c
        }
        _ => rs::commitment(&spend.body),
    };
    let coin = Coin {
        value: 0,
        format: 0,
        scheme: 1,
        commitment,
    };
    let ctx = SpendContext {
        digest: &digest,
        lock_time,
        sequence,
    };

    let reference = rs::verify_spend(&script, &coin, &ctx);
    let production = prod::verify_spend(&script, commitment, Some(digest), lock_time, sequence);
    let interpreter = prod::interpreter_only(&script, commitment, digest, lock_time, sequence);
    let dump = || {
        format!(
            "body {}\nscript {}\nargs {:?}\nlock_time {lock_time} sequence {sequence:#x}\n\
             reference {:?} (checks {})\nproduction {production:?}\ninterpreter {interpreter:?}",
            hex(&spend.body),
            hex(&script),
            spend
                .input
                .args
                .iter()
                .map(|(a, e)| match a {
                    build::Arg::Bytes(b) => format!("bytes[{}] {e:?}", b.len()),
                    build::Arg::Sig { key, kind } => format!("sig k{key} {kind:?} {e:?}"),
                })
                .collect::<Vec<_>>(),
            reference.result,
            reference.signature_checks,
        )
    };

    // The same verdict from the reference and both production paths.
    let accepted = matches!(production, Ok(true));
    if accepted != reference.accepted() {
        panic!("verdict: production and reference disagree\n{}", dump());
    }
    if matches!(interpreter, Ok((true, _))) != accepted {
        panic!(
            "verdict: verify_spend and the bare interpreter disagree\n{}",
            dump()
        );
    }
    // An accepted spend ran the same number of signature checks with a non-empty
    // signature in both, the count shared authorization requires to be at least one.
    if let Ok((true, checks)) = interpreter
        && checks != reference.signature_checks
    {
        panic!(
            "signature checks: interpreter {checks}, reference {}\n{}",
            reference.signature_checks,
            dump()
        );
    }
    let shared = prod::verify_shared_spend(&script, commitment, Some(digest), lock_time, sequence);
    if matches!(shared, Ok(true)) != (reference.accepted() && reference.signature_checks > 0) {
        panic!(
            "shared verdict: {shared:?} disagrees with reference\n{}",
            dump()
        );
    }
    STATS.bump(if accepted { 1 } else { 2 });

    // Nothing accepted for a message it was not signed for.
    if accepted && reference.signature_checks > 0 {
        STATS.bump(4);
        STATS.bump(5);
        for (name, other) in [
            ("another digest", Some(other_digest())),
            ("no digest", None),
        ] {
            if matches!(
                prod::verify_spend(&script, commitment, other, lock_time, sequence),
                Ok(true)
            ) {
                panic!(
                    "replay: a spend that checked a signature verifies under {name}\n{}",
                    dump()
                );
            }
        }
    }

    // `authenticate_spend` and the signature-operation count.
    let reference_split = rs::parse_input_script(&script).ok();
    let authenticated = prod::authenticated_sig_op_count(&script, commitment);
    let reference_authenticates =
        split_for_authentication(&script).is_some_and(|body| rs::commitment(&body) == commitment);
    if authenticated.is_some() != reference_authenticates {
        panic!(
            "authenticate_spend: production {authenticated:?}, reference {reference_authenticates}\n{}",
            dump()
        );
    }
    // The count matters only for a spend that can be valid, so only a body that passes the
    // static checks is compared: the specification does not count a body that cannot run.
    if let (Some(count), Some((_, body))) = (authenticated, &reference_split)
        && let (Ok(_), Some(expected)) = (
            rs::check_body_static(body),
            rs::sig_op_count(script.len(), body),
        )
        && count as usize != expected
    {
        panic!(
            "sig_op_count: production {count}, reference {expected}\n{}",
            dump()
        );
    }

    let body_ok = rs::check_body_static(&spend.body).is_ok_and(|ops| valid_in_skipped_branch(&ops));
    if prod::check_body(&spend.body) != body_ok {
        panic!(
            "check_body: production {}, reference {body_ok}\n{}",
            !body_ok,
            dump()
        );
    }
    match prod::committing_to(&spend.body) {
        Some(c) if !body_ok || c != rs::commitment(&spend.body) => {
            panic!("committing_to: {}\n{}", hex(&c), dump())
        }
        None if body_ok => panic!("committing_to refused a runnable body\n{}", dump()),
        _ => {}
    }

    // Single-key bodies from keys of any length.
    let key_len = input.length_near(&[40]);
    let mut key = keys::public_key(input.below(keys::KEY_COUNT)).to_vec();
    key.resize(key_len, input.u8());
    let (body, commitment) = prod::single_key(&key);
    let expected = rs::single_key_body(&key);
    if body != expected || commitment != expected.as_deref().map(rs::commitment) {
        panic!("single_key: key of {key_len} bytes gives {body:?}, reference {expected:?}");
    }

    STATS.case_done();
}

/// The cheap scan "Input script" describes, without the per-argument bound that evaluation
/// applies: 1 to 1,000 shortest pushes in at most `MaxInputScriptBytes`, and a body of at most
/// `MaxBodyBytes`. Returns the body.
fn split_for_authentication(script: &[u8]) -> Option<Vec<u8>> {
    if script.len() > rs::MAX_INPUT_SCRIPT_BYTES {
        return None;
    }
    let mut rest = script;
    let mut last = None;
    let mut pushes = 0;
    while !rest.is_empty() {
        pushes += 1;
        if pushes > rs::MAX_PUSHES {
            return None;
        }
        match rs::read_op(rest)? {
            (
                rs::Op::Push {
                    data,
                    shortest: true,
                    ..
                },
                after,
            ) => {
                last = Some(data);
                rest = after;
            }
            _ => return None,
        }
    }
    last.filter(|body| body.len() <= rs::MAX_BODY_BYTES)
}

/// The wallet also checks rules that apply even when execution skips the entire body.
fn valid_in_skipped_branch(ops: &[rs::Op]) -> bool {
    let mut depth = 0;
    let mut count = 0;
    for op in ops {
        let rs::Op::Other(byte) = *op else {
            continue;
        };
        if byte > 0x60 {
            count += 1;
        }
        if count > rs::MAX_OPS || rs::is_disabled(byte) {
            return false;
        }
        match byte {
            0x63 | 0x64 => depth += 1,                 // IF, NOTIF
            0x65 | 0x66 => return false,               // VERIF, VERNOTIF
            0x67 | 0x68 if depth == 0 => return false, // unmatched ELSE or ENDIF
            0x68 => depth -= 1,
            _ => {}
        }
    }
    depth == 0
}

#[test]
fn wallet_checks_skipped_branches_and_counts_only_operations() {
    for (body, expected) in [
        (vec![0x00, 0x63, 0x65, 0x68], false),
        (vec![0x00, 0x63, 0x66, 0x68], false),
        (vec![0x64, 0x67], false),
        (vec![0x67], false),
        (vec![0x68], false),
        (vec![0x61; rs::MAX_OPS + 1], false),
        // The push contains VERIF as data and adds no operation.
        ([vec![0x61; rs::MAX_OPS], vec![0x01, 0x65]].concat(), true),
        (vec![0x00, 0x63, 0x67, 0x68], true),
    ] {
        let ops = rs::check_body_static(&body).unwrap();
        assert_eq!(valid_in_skipped_branch(&ops), expected, "{body:x?}");
        assert_eq!(prod::check_body(&body), expected, "{body:x?}");
    }
}
