//! Tests of the PQ script language: the opcode table, checked byte by byte against the
//! conformance table in `opcode_table.json`, the push and branch rules that hold in every
//! branch, the bound on copies, the numeric width of `CHECKLOCKTIMEVERIFY`, and the exact
//! success item.

use alloc::{vec, vec::Vec};

use sha2::{Digest, Sha256};

use super::{
    CheckBudget, Error, MAX_ARGUMENT_BYTES, MAX_COPY_BYTES, SignatureChecker, SpendingInput,
    check_tests::push, defines, eval_script, execute,
};
use crate::{
    Opcode,
    interpreter::{self, CallbackTransactionSignatureChecker, NullSignatureChecker},
    num,
    opcode::{Bad, Control, Operation, PossiblyBad},
    script, signature,
};

const OP_0: u8 = 0x00;
const OP_1: u8 = 0x51;
const IF: u8 = 0x63;
const NOTIF: u8 = 0x64;
const ELSE: u8 = 0x67;
const ENDIF: u8 = 0x68;
const VERIFY: u8 = 0x69;
const DROP: u8 = 0x75;
const DUP: u8 = 0x76;
const SWAP: u8 = 0x7c;
const SIZE: u8 = 0x82;
const EQUAL: u8 = 0x87;
const EQUALVERIFY: u8 = 0x88;
const NUMEQUALVERIFY: u8 = 0x9d;
const ADD: u8 = 0x93;
const SHA256: u8 = 0xa8;
const CHECKLOCKTIMEVERIFY: u8 = 0xb1;

/// No check with a non-empty signature may run.
const NO_CHECKS: CheckBudget = CheckBudget::new(0, core::num::NonZeroUsize::MIN);

/// Runs `body` on `arguments`, bottom of the stack first, with no signature checks.
fn run(arguments: &[Vec<u8>], body: &[u8]) -> Result<bool, Error> {
    run_with(arguments, body, &NullSignatureChecker())
}

fn run_with(
    arguments: &[Vec<u8>],
    body: &[u8],
    checker: &dyn SignatureChecker,
) -> Result<bool, Error> {
    let input: Vec<u8> = arguments.iter().flat_map(|item| push(item)).collect();
    eval_script(&input, &script::Code(body.to_vec()), checker, NO_CHECKS)
}

/// The error a failing instruction `op` reports.
fn failed_at(op: PossiblyBad, error: interpreter::Error) -> Result<bool, Error> {
    Err(Error::Script(script::Error::Interpreter(Some(op), error)))
}

fn control(control: Control) -> PossiblyBad {
    PossiblyBad::Good(Opcode::Control(control))
}

/// One instruction that begins with `byte`: for a push opcode, the opcode and the shortest
/// payload it can carry; for any other byte, the byte alone.
fn instruction(byte: u8) -> Vec<u8> {
    let mut bytes = vec![byte];
    match byte {
        // 0x20 is no small number, so a one-byte push of it is the shortest encoding.
        0x01..=0x4b => bytes.extend(vec![0x20; usize::from(byte)]),
        0x4c => {
            bytes.push(0x4c);
            bytes.extend(vec![0x20; 0x4c]);
        }
        0x4d => {
            bytes.extend([0x00, 0x01]);
            bytes.extend(vec![0x20; 0x100]);
        }
        // Never the shortest encoding of a payload a script may push.
        0x4e => bytes.extend([1, 0, 0, 0, 0x20]),
        _ => {}
    }
    bytes
}

/// `byte` inside a branch that never executes, framed so the script is otherwise valid.
fn skipped(byte: u8) -> Vec<u8> {
    let mut body = vec![OP_0, IF];
    match byte {
        IF | NOTIF => body.extend([byte, ENDIF]),
        // Inside an inner branch, so that the ELSE or ENDIF belongs to it.
        ELSE => body.extend([OP_0, IF, ELSE, ENDIF]),
        ENDIF => body.extend([OP_0, IF, ENDIF]),
        _ => body.extend(instruction(byte)),
    }
    body.extend([ENDIF, OP_1]);
    body
}

/// `byte` where it executes.
fn executed(byte: u8) -> Vec<u8> {
    let mut body = instruction(byte);
    if matches!(byte, IF | NOTIF) {
        body.push(ENDIF);
    }
    body
}

#[test]
fn the_opcode_table_matches_the_conformance_table() {
    let table: serde_json::Value =
        serde_json::from_str(include_str!("opcode_table.json")).expect("valid JSON");
    let rows = table["rows"].as_array().expect("rows");
    assert_eq!(rows.len(), 256);
    for (row, byte) in rows.iter().zip(0..=u8::MAX) {
        assert_eq!(row["byte"], alloc::format!("{byte:02x}"));
        let body_class = row["body"].as_str().unwrap();
        // The table in the code and the conformance table agree on every byte.
        assert_eq!(defines(byte), body_class != "undefined", "{byte:#04x}");
        if defines(byte) {
            // And on the kind of instruction the byte begins.
            let (parsed, _) = PossiblyBad::parse(&instruction(byte));
            let decoded_class = match parsed.unwrap() {
                PossiblyBad::Good(Opcode::PushValue(_)) => "push",
                PossiblyBad::Good(Opcode::Control(_)) => "branch",
                PossiblyBad::Good(Opcode::Operation(_)) => "operation",
                PossiblyBad::Bad(Bad::Unknown(_)) => "check",
                PossiblyBad::Bad(_) => "undefined",
            };
            assert_eq!(decoded_class, body_class, "{byte:#04x}");
        }

        // The evaluator follows the table, where the byte executes and where it does not.
        let six_items = vec![vec![1]; 6];
        if body_class == "undefined" {
            let undefined = Err(Error::UndefinedOpcode(byte));
            assert_eq!(run(&[], &skipped(byte)), undefined, "{byte:#04x} skipped");
            assert_eq!(
                run(&six_items, &executed(byte)),
                undefined,
                "{byte:#04x} executed"
            );
        } else {
            assert_eq!(run(&[], &skipped(byte)), Ok(true), "{byte:#04x} skipped");
            assert_ne!(
                run(&six_items, &executed(byte)),
                Err(Error::UndefinedOpcode(byte)),
                "{byte:#04x} executed"
            );
        }
        if body_class == "push" {
            let mut body = instruction(byte);
            body.extend([DROP, OP_1]);
            assert_eq!(run(&[], &body), Ok(true), "{byte:#04x} executed");
        }

        // An input script holds only pushes, in their shortest encoding, before the body.
        let mut input = instruction(byte);
        input.extend(push(&[DROP, OP_1]));
        let spend = SpendingInput::scan(&input).and_then(|spend| {
            eval_script(
                spend.arguments(),
                &script::Code(spend.body().to_vec()),
                &NullSignatureChecker(),
                NO_CHECKS,
            )
        });
        assert_eq!(
            spend == Ok(true),
            row["input"] == "push",
            "{byte:#04x} in the input: {spend:?}"
        );
    }
}

#[test]
fn op_reserved_is_no_push_in_an_input_script() {
    // The legacy push-only rule counts OP_RESERVED (0x50) as a push.
    assert!(matches!(
        SpendingInput::scan(&[0x50, 0x01, OP_1]),
        Err(Error::NotPushOnly)
    ));
    assert_eq!(
        eval_script(
            &[0x50],
            &script::Code(vec![DROP, OP_1]),
            &NullSignatureChecker(),
            NO_CHECKS
        ),
        Err(Error::NotPushOnly)
    );
}

#[test]
fn every_if_has_one_endif_and_at_most_one_else() {
    for body in [
        vec![OP_1, IF, OP_1, ENDIF],
        vec![OP_0, IF, OP_0, ELSE, OP_1, ENDIF],
        vec![OP_0, NOTIF, OP_1, ELSE, OP_0, ENDIF],
        // Nested branches, each with its own ELSE.
        vec![
            OP_1, IF, OP_0, IF, OP_0, ELSE, OP_1, ENDIF, ELSE, OP_0, ENDIF,
        ],
    ] {
        assert_eq!(run(&[], &body), Ok(true), "{body:?}");
    }
    let unbalanced = |op| failed_at(control(op), interpreter::Error::UnbalancedConditional);
    // A second ELSE, where it would execute and in a branch that never does. The legacy
    // evaluator accepts both: each ELSE toggles the branch.
    for body in [
        vec![OP_1, IF, ELSE, ELSE, OP_1, ENDIF],
        vec![OP_0, IF, OP_0, IF, ELSE, ELSE, ENDIF, ENDIF, OP_1],
    ] {
        assert_eq!(run(&[], &body), unbalanced(Control::OP_ELSE), "{body:?}");
    }
    // An ELSE or ENDIF with no open IF, and an IF that never closes. Each fails before
    // anything runs, so a VERIFY that would fail first does not decide the error, and the
    // rule holds where execution never reaches the bad branch opcode.
    let fails_first = [OP_0, VERIFY];
    for (tail, expected) in [
        (vec![ELSE], unbalanced(Control::OP_ELSE)),
        (vec![ENDIF], unbalanced(Control::OP_ENDIF)),
        (
            vec![OP_1, IF, OP_0, IF, ENDIF],
            Err(Error::Script(script::Error::UnclosedConditional(1))),
        ),
    ] {
        assert_eq!(
            run(&[], &[&[OP_1][..], &tail].concat()),
            expected,
            "{tail:?}"
        );
        assert_eq!(
            run(&[], &[&fails_first[..], &tail].concat()),
            expected,
            "{tail:?}"
        );
    }
}

#[test]
fn every_push_takes_its_shortest_encoding_executed_or_not() {
    let mut barely_short = vec![0x4c, 0x4b];
    barely_short.extend(vec![7; 0x4b]);
    for wider in [
        vec![0x4c, 0x01, 0x07],
        vec![0x4d, 0x01, 0x00, 0x07],
        vec![0x01, 0x05],
        vec![0x01, 0x81],
        barely_short,
    ] {
        let mut skipped = vec![OP_0, IF];
        skipped.extend(&wider);
        skipped.extend([ENDIF, OP_1]);
        let mut executed = wider.clone();
        executed.extend([DROP, OP_1]);
        for body in [skipped, executed] {
            let (op, _) = PossiblyBad::parse(&wider);
            assert_eq!(
                run(&[], &body),
                failed_at(op.unwrap(), interpreter::Error::MinimalData),
                "{body:?}"
            );
        }
    }
    // OP_PUSHDATA4 is not in the table at all.
    assert_eq!(
        run(&[], &[OP_0, IF, 0x4e, 1, 0, 0, 0, 7, ENDIF, OP_1]),
        Err(Error::UndefinedOpcode(0x4e))
    );
    // A push of more than 520 bytes, or one that runs past the end, fails in a skipped branch.
    let mut oversized = vec![OP_0, IF, 0x4d, 0x09, 0x02];
    oversized.extend(vec![7; 521]);
    oversized.extend([ENDIF, OP_1]);
    assert!(matches!(
        run(&[], &oversized),
        Err(Error::Script(script::Error::Opcode(_)))
    ));
    assert!(matches!(
        run(&[], &[OP_0, IF, 0x05, 0x01, ENDIF, OP_1]),
        Err(Error::Script(script::Error::Opcode(_)))
    ));
}

#[test]
fn the_bytes_a_push_carries_are_data() {
    // Every byte the table leaves out, carried by one push.
    let undefined: Vec<u8> = (0..=u8::MAX).filter(|&byte| !defines(byte)).collect();
    assert_eq!(undefined.len(), 138);
    let mut executed = push(&undefined);
    executed.extend([DROP, OP_1]);
    let mut skipped = vec![OP_0, IF];
    skipped.extend(push(&undefined));
    skipped.extend([ENDIF, OP_1]);
    assert_eq!(run(&[], &executed), Ok(true));
    assert_eq!(run(&[], &skipped), Ok(true));
    // And the same bytes as arguments.
    assert_eq!(run(&[undefined], &[DROP, OP_1]), Ok(true));
}

#[test]
fn only_the_item_0x01_succeeds() {
    assert_eq!(run(&[], &[OP_1]), Ok(true));
    assert_eq!(run(&[vec![1]], &[]), Ok(true));
    // True under the legacy rule, but not exactly 0x01: an argument left as the result, which
    // a third party could respell, or a computed number.
    for item in [
        vec![2],
        vec![1, 0],
        vec![0x81],
        vec![0xff; 520],
        vec![1; MAX_ARGUMENT_BYTES],
    ] {
        assert_eq!(
            run(core::slice::from_ref(&item), &[]),
            Ok(false),
            "{:?}",
            &item[..2.min(item.len())]
        );
    }
    assert_eq!(run(&[], &[OP_1, OP_1, ADD]), Ok(false));
    // False items stay false.
    for item in [vec![], vec![0], vec![0x80]] {
        assert_eq!(
            run(core::slice::from_ref(&item), &[]),
            Ok(false),
            "{item:?}"
        );
    }
}

#[test]
fn dup_copies_at_most_520_bytes() {
    let dup = PossiblyBad::Good(Opcode::Operation(Operation::OP_DUP));
    for length in [
        MAX_COPY_BYTES - 1,
        MAX_COPY_BYTES,
        MAX_COPY_BYTES + 1,
        MAX_ARGUMENT_BYTES - 1,
        MAX_ARGUMENT_BYTES,
    ] {
        let result = run(&[vec![7; length]], &[DUP, DROP, DROP, OP_1]);
        if length <= 520 {
            assert_eq!(result, Ok(true), "{length}");
        } else {
            assert_eq!(
                result,
                failed_at(dup.clone(), interpreter::Error::PqCopySize),
                "{length}"
            );
        }
    }
    // A DUP that does not execute copies nothing.
    assert_eq!(
        run(
            &[vec![7; MAX_ARGUMENT_BYTES]],
            &[OP_0, IF, DUP, ENDIF, DROP, OP_1]
        ),
        Ok(true)
    );
    // A large argument can still be hashed, measured and compared, once each.
    let argument = vec![9; MAX_ARGUMENT_BYTES];
    let mut hash_lock = vec![SHA256];
    hash_lock.extend(push(&Sha256::digest(&argument)));
    hash_lock.push(EQUAL);
    assert_eq!(run(core::slice::from_ref(&argument), &hash_lock), Ok(true));
    let mut measured = vec![SIZE];
    measured.extend(push(&num::serialize(MAX_ARGUMENT_BYTES as i64)));
    measured.extend([NUMEQUALVERIFY, DROP, OP_1]);
    assert_eq!(run(core::slice::from_ref(&argument), &measured), Ok(true));
    assert_eq!(run(&[argument.clone(), argument], &[EQUAL]), Ok(true));
}

/// Accepts every non-empty signature and every lock time, so that the checks and
/// `CHECKLOCKTIMEVERIFY` run to their results instead of failing.
struct AcceptAll;

impl SignatureChecker for AcceptAll {
    fn check_signature(
        &self,
        signature: &[u8],
        _: &[u8],
        _: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        Ok(!signature.is_empty())
    }

    fn check_lock_time(&self, _: i64) -> bool {
        true
    }
}

/// The items of a stack longer than [`MAX_COPY_BYTES`], sorted.
fn large_items(mut stack: interpreter::Stack<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut items = Vec::new();
    while let Ok(item) = stack.pop() {
        if item.len() > MAX_COPY_BYTES {
            items.push(item);
        }
    }
    items.sort();
    items
}

#[test]
fn only_the_input_supplies_an_item_longer_than_520_bytes() {
    // Every opcode of the table that is not a push or a branch: fifteen shared operations,
    // CHECKLOCKTIMEVERIFY and the three checks.
    let operations: Vec<u8> = (0..=u8::MAX)
        .filter(|&byte| defines(byte) && !matches!(byte, 0x00..=0x60 | IF | NOTIF | ELSE | ENDIF))
        .collect();
    assert_eq!(operations.len(), 19);
    // Each operation alone, each ordered pair, and each pair as the two arms of a branch.
    let mut bodies = Vec::new();
    for &first in &operations {
        bodies.push(vec![first]);
        for &second in &operations {
            bodies.push(vec![first, second]);
            bodies.push(vec![IF, first, ELSE, second, ENDIF]);
        }
    }
    // Arguments just over and at the copy bound, and the true and false items a branch takes.
    let pool = [
        vec![0xaa; MAX_ARGUMENT_BYTES],
        vec![0xbb; MAX_COPY_BYTES + 1],
        vec![0xcc; MAX_COPY_BYTES],
        vec![1],
        vec![],
    ];
    let budget = CheckBudget::new(usize::MAX, core::num::NonZeroUsize::MIN);
    let mut runs_keeping_a_large_item = 0;
    for first in &pool {
        for second in &pool {
            for third in &pool {
                let arguments = [first.clone(), second.clone(), third.clone()];
                let input: Vec<u8> = arguments.iter().flat_map(|item| push(item)).collect();
                let before = large_items(super::parse_input_stack(&input).unwrap());
                for body in &bodies {
                    let Ok(stack) =
                        execute(&input, &script::Code(body.clone()), &AcceptAll, budget)
                    else {
                        continue;
                    };
                    // Every item over 520 bytes left on the stack is an argument, and no
                    // argument appears more often than the input pushed it.
                    let mut unclaimed = before.clone();
                    for item in large_items(stack) {
                        let position = unclaimed.iter().position(|argument| *argument == item);
                        assert!(
                            position.map(|index| unclaimed.remove(index)).is_some(),
                            "{body:02x?} made an item of {} bytes",
                            item.len()
                        );
                        runs_keeping_a_large_item += 1;
                    }
                }
            }
        }
    }
    assert!(runs_keeping_a_large_item > 0);
}

#[test]
fn swap_and_drop_move_an_item_of_any_size() {
    let (a, b) = (
        vec![0xaa; MAX_ARGUMENT_BYTES],
        vec![0xbb; MAX_ARGUMENT_BYTES],
    );
    // SWAP SHA256 <H(a)> EQUALVERIFY SHA256 <H(b)> EQUAL: both arguments arrive intact, in
    // swapped order.
    let mut body = vec![SWAP, SHA256];
    body.extend(push(&Sha256::digest(&a)));
    body.extend([EQUALVERIFY, SHA256]);
    body.extend(push(&Sha256::digest(&b)));
    body.push(EQUAL);
    assert_eq!(run(&[a.clone(), b.clone()], &body), Ok(true));
    assert_eq!(run(&[a, b], &[SWAP, DROP, DROP, OP_1]), Ok(true));
}

/// A checker for spends that run no signature check, with the lock time rule of a real
/// transaction.
struct LockTime(CallbackTransactionSignatureChecker<'static>);

fn no_digest(_: &script::Code, _: &signature::HashType) -> Option<[u8; 32]> {
    None
}

impl LockTime {
    fn new(lock_time: u32, is_final: bool) -> Self {
        Self(CallbackTransactionSignatureChecker {
            sighash: &no_digest,
            lock_time: i64::from(lock_time),
            is_final,
        })
    }
}

impl SignatureChecker for LockTime {
    fn check_signature(
        &self,
        _: &[u8],
        _: &[u8],
        _: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        unreachable!("these scripts check no signature")
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        self.0.check_lock_time(lock_time)
    }
}

#[test]
fn checklocktimeverify_reads_a_number_of_at_most_five_bytes() {
    let cltv = PossiblyBad::Good(Opcode::Operation(Operation::OP_CHECKLOCKTIMEVERIFY));
    let body = |operand: &[u8]| {
        let mut body = push(operand);
        body.extend([CHECKLOCKTIMEVERIFY, DROP, OP_1]);
        body
    };
    let at = |operand: &[u8], lock_time: u32| {
        run_with(&[], &body(operand), &LockTime::new(lock_time, false))
    };
    // The largest lock time, 2^32 - 1, takes five bytes; its sign bit needs the fifth.
    let largest = num::serialize(i64::from(u32::MAX));
    assert_eq!(largest, [0xff, 0xff, 0xff, 0xff, 0x00]);
    assert_eq!(at(&largest, u32::MAX), Ok(true));
    // It is the only operand that may take five bytes: ADD refuses the same number.
    let mut add = push(&largest);
    add.extend([OP_1, ADD, DROP, OP_1]);
    assert!(matches!(
        run(&[], &add),
        Err(Error::Script(script::Error::Interpreter(
            Some(PossiblyBad::Good(Opcode::Operation(Operation::OP_ADD))),
            interpreter::Error::Num(_)
        )))
    ));
    // Six bytes are refused, even for a number a lock time could never reach anyway.
    assert!(matches!(
        at(&num::serialize(1 << 40), u32::MAX),
        Err(Error::Script(script::Error::Interpreter(
            _,
            interpreter::Error::Num(_)
        )))
    ));
    // So is a five-byte spelling of a number that fits in fewer bytes.
    assert!(matches!(
        at(&[100, 0, 0, 0, 0], 100),
        Err(Error::Script(script::Error::Interpreter(
            _,
            interpreter::Error::Num(_)
        )))
    ));
    assert_eq!(
        at(&num::serialize(-1), 100),
        failed_at(cltv.clone(), interpreter::Error::NegativeLockTime)
    );
    // Heights stop at 499,999,999; times start at 500,000,000; the two never compare.
    let unsatisfied = failed_at(cltv.clone(), interpreter::Error::UnsatisfiedLockTime);
    for (operand, lock_time, expected) in [
        (499_999_999, 499_999_998, unsatisfied.clone()),
        (499_999_999, 499_999_999, Ok(true)),
        (499_999_999, 500_000_000, unsatisfied.clone()),
        (500_000_000, 499_999_999, unsatisfied.clone()),
        (500_000_000, 500_000_000, Ok(true)),
        (500_000_000, 500_000_001, Ok(true)),
    ] {
        assert_eq!(
            at(&num::serialize(operand), lock_time),
            expected,
            "{operand} against {lock_time}"
        );
    }
    // A final input satisfies no lock time.
    assert_eq!(
        run_with(&[], &body(&num::serialize(100)), &LockTime::new(100, true)),
        unsatisfied
    );
}
