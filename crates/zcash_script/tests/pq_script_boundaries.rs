//! Post-quantum script boundary tests, 256-opcode sweep, budget/static-count invariants,
//! malleability checks, and legacy check-count comparison for `zcash_script::pq`.
//!
//! Covers every numeric limit and single-rule boundary of zcash/zips#1518 (at the tightened
//! 174,080-byte / 170 KiB `MAX_INPUT_SCRIPT_BYTES` cap from Common #822), checked
//! against the independent `opcode_table.json` classification and ZIP budget formulas.

use core::cell::Cell;
use core::num::NonZeroUsize;

use sha2::{Digest as _, Sha256};
use zcash_script::{
    interpreter::{self, Error as InterpreterError},
    num,
    pq::{
        self, CheckBudget, MAX_ARGUMENT_BYTES, MAX_BODY_BYTES, MAX_INPUT_CHECKS,
        MAX_INPUT_SCRIPT_BYTES, MAX_STACK_BYTES, OP_CHECKPQSIG, OP_CHECKPQSIGADD,
        OP_CHECKPQSIGVERIFY, SIGHASH_ALL, SpendingInput,
    },
    script::{self, Code},
};

const SIG_BYTES: usize = 7_812;
const PK_BYTES: usize = 40;
const SIG_PUSH: usize = 3 + 7_813; // PUSHDATA2 header (3) + sig (7,812) + hash type (1)
const BODY_PUSH_MAX: usize = 3 + 10_000;

const OP_0: u8 = 0x00;
const OP_1: u8 = 0x51;
const OP_NOP: u8 = 0x61;
const OP_IF: u8 = 0x63;
const OP_NOTIF: u8 = 0x64;
const OP_ELSE: u8 = 0x67;
const OP_ENDIF: u8 = 0x68;
const OP_VERIFY: u8 = 0x69;
const OP_RETURN: u8 = 0x6a;
const OP_TOALTSTACK: u8 = 0x6b;
const OP_FROMALTSTACK: u8 = 0x6c;
const OP_2DROP: u8 = 0x6d;
const OP_2DUP: u8 = 0x6e;
const OP_3DUP: u8 = 0x6f;
const OP_DROP: u8 = 0x75;
const OP_DUP: u8 = 0x76;
const OP_SWAP: u8 = 0x7c;
const OP_EQUAL: u8 = 0x87;
const OP_NUMEQUAL: u8 = 0x9c;
const OP_CLTV: u8 = 0xb1;

/// Minimal push encoding per zcash/zips#1518 Input script rule 2.
fn push(item: &[u8]) -> Vec<u8> {
    let mut out = match item {
        [] => return vec![0x00],
        [b @ 1..=16] => return vec![0x50 + b],
        [0x81] => return vec![0x4f],
        _ if item.len() <= 75 => vec![item.len() as u8],
        _ if item.len() <= 255 => vec![0x4c, item.len() as u8],
        _ if item.len() <= 65_535 => {
            let mut v = vec![0x4d];
            v.extend_from_slice(&(item.len() as u16).to_le_bytes());
            v
        }
        _ => {
            let mut v = vec![0x4e];
            v.extend_from_slice(&(item.len() as u32).to_le_bytes());
            v
        }
    };
    out.extend_from_slice(item);
    out
}

fn input_script(arguments: &[Vec<u8>], body: &[u8]) -> Vec<u8> {
    let mut s: Vec<u8> = arguments.iter().flat_map(|a| push(a)).collect();
    s.extend(push(body));
    s
}

fn mock_key(id: u8) -> Vec<u8> {
    vec![id; PK_BYTES]
}

fn mock_sig(id: u8) -> Vec<u8> {
    let mut s = vec![0x42u8; SIG_BYTES + 1];
    s[0] = id;
    s[SIG_BYTES] = SIGHASH_ALL;
    s
}

fn budget_for(input_len: usize) -> CheckBudget {
    CheckBudget::new(input_len, NonZeroUsize::new(SIG_BYTES).unwrap())
}

/// Mock PQ signature checker enforcing Bonsai key/signature lengths and counting invocations.
struct MockChecker {
    calls: Cell<usize>,
    non_empty: Cell<usize>,
    lock_time: Option<i64>,
    is_final: bool,
    accept_all: bool,
}

impl MockChecker {
    fn new() -> Self {
        Self {
            calls: Cell::new(0),
            non_empty: Cell::new(0),
            lock_time: None,
            is_final: false,
            accept_all: false,
        }
    }

    fn accepting_all() -> Self {
        Self {
            accept_all: true,
            ..Self::new()
        }
    }

    fn with_lock_time(mut self, lock_time: i64, is_final: bool) -> Self {
        self.lock_time = Some(lock_time);
        self.is_final = is_final;
        self
    }
}

impl pq::SignatureChecker for MockChecker {
    fn check_signature(
        &self,
        signature: &[u8],
        public_key: &[u8],
        _: &Code,
    ) -> Result<bool, InterpreterError> {
        self.calls.set(self.calls.get() + 1);
        if public_key.len() != PK_BYTES {
            return Err(InterpreterError::PubKeyType);
        }
        if signature.is_empty() {
            return Ok(false);
        }
        self.non_empty.set(self.non_empty.get() + 1);
        if signature.len() != SIG_BYTES + 1 {
            return Err(InterpreterError::PqSignatureSize);
        }
        Ok(self.accept_all || signature[0] == public_key[0])
    }

    fn check_lock_time(&self, operand: i64) -> bool {
        let Some(tx_lt) = self.lock_time else {
            return false;
        };
        const THRESHOLD: i64 = 500_000_000;
        (tx_lt < THRESHOLD) == (operand < THRESHOLD) && operand <= tx_lt && !self.is_final
    }
}

fn run_with(args: &[Vec<u8>], body: &[u8], checker: &MockChecker) -> Result<bool, pq::Error> {
    let raw = input_script(args, body);
    let scanned = SpendingInput::scan(&raw)?;
    let budget = budget_for(scanned.input_bytes());
    pq::eval_script(
        scanned.arguments(),
        &Code(scanned.body().to_vec()),
        checker,
        budget,
    )
}

fn run(args: &[Vec<u8>], body: &[u8]) -> (Result<bool, pq::Error>, MockChecker) {
    let checker = MockChecker::new();
    let res = run_with(args, body, &checker);
    (res, checker)
}

fn interp_err(r: &Result<bool, pq::Error>) -> Option<InterpreterError> {
    match r {
        Err(pq::Error::Script(script::Error::Interpreter(_, e))) => Some(e.clone()),
        _ => None,
    }
}

/// `<K1> CHECKPQSIG <K2> CHECKPQSIGADD ... <k> NUMEQUAL`
fn threshold_body(n: usize, k: i64) -> Vec<u8> {
    let mut body = Vec::new();
    for i in 0..n {
        body.extend(push(&mock_key(i as u8 + 1)));
        body.push(if i == 0 {
            OP_CHECKPQSIG
        } else {
            OP_CHECKPQSIGADD
        });
    }
    body.extend(push(&num::serialize(k)));
    body.push(OP_NUMEQUAL);
    body
}

/// Arguments for `threshold_body`: slot `i` holds a signature when `signers[i]` is true.
fn threshold_slots(signers: &[bool]) -> Vec<Vec<u8>> {
    signers
        .iter()
        .enumerate()
        .rev()
        .map(|(i, s)| if *s { mock_sig(i as u8 + 1) } else { vec![] })
        .collect()
}

fn body_of_len(len: usize) -> Vec<u8> {
    let mut body = Vec::new();
    for _ in 0..19 {
        body.extend(push(&[7u8; 520]));
        body.push(OP_DROP);
    }
    let rem = len - body.len() - 1;
    body.extend(push(&vec![7u8; rem - 2]));
    body.push(OP_DROP);
    body.push(OP_1);
    assert_eq!(body.len(), len);
    body
}

// ---------------------------------------------------------------------------
// Input script, argument, body, push, stack, and operation limits
// ---------------------------------------------------------------------------

// Properties: PP-1, PP-41
/// Complete input script length boundary at 174,079 / 174,080 / 174,081 bytes (Common #822:
/// 170 KiB cap matching `zcash/zips#1518` HEAD).
#[test]
fn limit_max_input_script_bytes_170kib() {
    assert_eq!(MAX_INPUT_SCRIPT_BYTES, 174_080);
    // 22 full 7,813-byte arguments (22 * 7,816 = 171,952 bytes) + 1 filler argument = 23 args,
    // dropped by 11 OP_2DROP + 1 OP_DROP + OP_1.
    let mut body = vec![OP_2DROP; 11];
    body.extend([OP_DROP, OP_1]);
    let body_push_len = push(&body).len();

    for (size, ok) in [(174_079, true), (174_080, true), (174_081, false)] {
        let filler = size - 22 * SIG_PUSH - body_push_len - 3;
        let mut args = vec![vec![0x33u8; MAX_ARGUMENT_BYTES]; 22];
        args.push(vec![0x33u8; filler]);
        let raw = input_script(&args, &body);
        assert_eq!(raw.len(), size);
        let scanned = SpendingInput::scan(&raw);
        if ok {
            let s = scanned.unwrap_or_else(|e| panic!("size {size}: {e:?}"));
            let res = pq::eval_script(
                s.arguments(),
                &Code(s.body().to_vec()),
                &MockChecker::new(),
                budget_for(s.input_bytes()),
            );
            assert_eq!(res, Ok(true), "size {size}");
        } else {
            assert_eq!(scanned.err(), Some(pq::Error::InputSize), "size {size}");
        }
    }
}

// Properties: PP-1, PP-47, PP-48, PP-60
/// Exact boundaries for `MAX_ARGUMENT_BYTES` (7,812 / 7,813 / 7,814), `MAX_BODY_BYTES`
/// (9,999 / 10,000 / 10,001), and body push size (519 / 520 / 521, both executed and skipped).
#[test]
fn limit_argument_body_and_body_push_sizes() {
    assert_eq!(MAX_ARGUMENT_BYTES, 7_813);
    assert_eq!(MAX_BODY_BYTES, 10_000);

    // Argument size: 7,812 and 7,813 pass; 7,814 fails with PushSize.
    let drop_true = [OP_DROP, OP_1];
    for (n, ok) in [(7_812, true), (7_813, true), (7_814, false)] {
        let (r, _) = run(&[vec![0x11u8; n]], &drop_true);
        if ok {
            assert_eq!(r, Ok(true), "arg {n}");
        } else {
            assert_eq!(r, Err(pq::Error::PushSize), "arg {n}");
        }
    }

    // Body size: 9,999 and 10,000 pass; 10,001 fails with ScriptSize.
    for (n, ok) in [(9_999, true), (10_000, true), (10_001, false)] {
        let body = body_of_len(n);
        let (r, _) = run(&[], &body);
        if ok {
            assert_eq!(r, Ok(true), "body {n}");
        } else {
            assert!(
                matches!(r, Err(pq::Error::Script(script::Error::ScriptSize(_)))),
                "body {n}: {r:?}"
            );
        }
    }

    // Body push size: 519 and 520 pass; 521 fails whether executed or skipped.
    for (n, ok) in [(519, true), (520, true), (521, false)] {
        let mut exec = push(&vec![0x99u8; n]);
        exec.extend([OP_DROP, OP_1]);
        assert_eq!(run(&[], &exec).0 == Ok(true), ok, "exec body push {n}");

        let mut skipped = vec![OP_0, OP_IF];
        skipped.extend(push(&vec![0x99u8; n]));
        skipped.extend([OP_ENDIF, OP_1]);
        assert_eq!(
            run(&[], &skipped).0 == Ok(true),
            ok,
            "skipped body push {n}"
        );
    }
}

// Properties: PP-1, PP-62, PP-64
/// `MAX_STACK_BYTES` (1,048,576) at 1,048,575 / 1,048,576 / 1,048,577 across main and alt stacks.
#[test]
fn limit_max_stack_bytes_with_altstack() {
    assert_eq!(MAX_STACK_BYTES, 1_048_576);

    // Case A: main stack only — 134 * 7,813 = 1,046,942 bytes + filler 1,633 / 1,634 / 1,635.
    for (rest, ok) in [(1_633, true), (1_634, true), (1_635, false)] {
        let mut body = vec![OP_DUP; 133];
        body.extend(vec![OP_2DROP; 67]);
        let args = [vec![3u8; rest], vec![1u8; 7_813]];
        let (r, _) = run(&args, &body);
        if ok {
            assert_eq!(r, Ok(true), "main stack filler {rest}");
        } else {
            assert_eq!(
                interp_err(&r),
                Some(InterpreterError::StackBytes),
                "main stack filler {rest}: {r:?}"
            );
        }
    }

    // Case B: single-byte step across combined main + alt stack.
    // 192 items of 5,461 bytes = 1,048,512 bytes; an extra item parked on altstack supplies
    // the final 63, 64, or 65 bytes (totals 1,048,575 / 1,048,576 / 1,048,577).
    for small in [63usize, 64, 65] {
        let args = vec![
            vec![0x11u8; 5_461],
            vec![0x11u8; 5_461],
            vec![0x11u8; 5_461],
            vec![0x22u8; small],
        ];
        let mut body = vec![OP_TOALTSTACK];
        body.extend([OP_3DUP; 63]); // 3 + 63 * 3 = 192 items = 1,048,512 bytes on main stack
        body.extend([OP_2DROP; 96]); // clear main stack
        body.push(OP_FROMALTSTACK); // leave `small` (non-empty -> true)
        let (r, _) = run(&args, &body);
        if small <= 64 {
            assert_eq!(r, Ok(true), "combined stack small={small}");
        } else {
            assert_eq!(
                interp_err(&r),
                Some(InterpreterError::StackBytes),
                "combined stack small={small}: {r:?}"
            );
        }
    }
}

// Properties: PP-44, PP-45, PP-61, PP-64
/// Input push count boundaries (0 / 1 / 403 / 404 / 999 / 1,000 / 1,001 pushes) and combined
/// 1,000-item stack limit with an alternate-stack sentinel.
#[test]
fn limit_push_count_and_stack_items() {
    assert_eq!(SpendingInput::scan(&[]).err(), Some(pq::Error::MissingBody));

    // Scan accepts up to 1,000 pushes (including body) and rejects 1,001.
    for pushes in [1usize, 999, 1_000, 1_001] {
        let mut encoded = vec![0x00u8; pushes - 1];
        encoded.extend(push(&[OP_1]));
        assert_eq!(
            SpendingInput::scan(&encoded).is_ok(),
            pushes <= 1_000,
            "pushes {pushes}"
        );
    }

    // 403 arguments with 201 OP_2DROP leaves 1 item (largest valid push count = 404 pushes);
    // 404 arguments with 201 OP_2DROP leaves 2 items (CleanStack); 202 OP_2DROP hits OpCount.
    assert_eq!(run(&vec![vec![1]; 403], &vec![OP_2DROP; 201]).0, Ok(true));
    assert_eq!(
        run(&vec![vec![1]; 404], &vec![OP_2DROP; 201]).0,
        Err(pq::Error::Script(script::Error::CleanStack))
    );
    assert_eq!(
        interp_err(&run(&vec![vec![1]; 405], &vec![OP_2DROP; 202]).0),
        Some(InterpreterError::OpCount)
    );

    // Combined stack-item limit = 1,000 across main + alt stack.
    // Body `TOALTSTACK OP_1 OP_1 OP_RETURN`: reaches OpReturn iff both pushes fit in 1,000 items.
    let sentinel_body = [OP_TOALTSTACK, OP_1, OP_1, OP_RETURN];
    for (initial, expected) in [
        (997usize, InterpreterError::OpReturn),
        (998, InterpreterError::OpReturn),
        (999, InterpreterError::StackSize(None)),
    ] {
        let (r, _) = run(&vec![vec![]; initial], &sentinel_body);
        assert_eq!(interp_err(&r), Some(expected), "initial {initial}: {r:?}");
    }
}

// Properties: PP-51, PP-63
/// Operation count limit = 201, counting every opcode > OP_16 including skipped PQ opcodes and
/// unknown opcodes, while pushes and skipped OP_RESERVED (0x50) are not counted.
#[test]
fn limit_op_count_executed_and_skipped() {
    // 201 OP_NOP pass, 202 fail.
    let mut nops = vec![OP_NOP; 201];
    nops.push(OP_1);
    assert_eq!(run(&[], &nops).0, Ok(true));
    nops.insert(0, OP_NOP);
    assert_eq!(
        interp_err(&run(&[], &nops).0),
        Some(InterpreterError::OpCount)
    );

    // Skipped PQ opcodes count: `OP_0 OP_IF <n PQ ops> OP_ENDIF OP_1` = n + 2 operations.
    for op in [OP_CHECKPQSIG, OP_CHECKPQSIGVERIFY, OP_CHECKPQSIGADD] {
        for (n, ok) in [(198usize, true), (199, true), (200, false)] {
            let mut body = vec![OP_0, OP_IF];
            body.extend(vec![op; n]);
            body.extend([OP_ENDIF, OP_1]);
            let (r, c) = run(&[], &body);
            assert_eq!(c.calls.get(), 0);
            if ok {
                assert_eq!(r, Ok(true), "{op:#x} x {n}");
            } else {
                assert_eq!(
                    interp_err(&r),
                    Some(InterpreterError::OpCount),
                    "{op:#x} x {n}"
                );
            }
        }
    }

    // Skipped OP_RESERVED (0x50 <= 0x60) is not counted; skipped 0xfe (> 0x60) is counted.
    let mut reserved = vec![OP_0, OP_IF];
    reserved.extend([0x50u8; 500]);
    reserved.extend([OP_ENDIF, OP_1]);
    assert_eq!(run(&[], &reserved).0, Ok(true));

    let mut unk = vec![OP_0, OP_IF];
    unk.extend([0xfeu8; 199]);
    unk.extend([OP_ENDIF, OP_1]);
    assert_eq!(run(&[], &unk).0, Ok(true));
    unk.insert(2, 0xfe);
    assert_eq!(
        interp_err(&run(&[], &unk).0),
        Some(InterpreterError::OpCount)
    );
}

// ---------------------------------------------------------------------------
// Check budget, derived constants, and filler behavior
// ---------------------------------------------------------------------------

// Properties: PP-1, PP-67, PP-78, PP-79, PP-80
/// Budget formula sweep across every length `0..=524_288`, exact evaluation boundary at
/// `15,623 / 15,624 / 15,625`, `MAX_INPUT_CHECKS` (19 / 20 / 21), 20-of-20 with a 10,000-byte
/// body at 166,323 bytes, and padding/filler check-budget behavior.
#[test]
fn check_budget_formula_boundaries_and_max_input_checks() {
    let sig_len = NonZeroUsize::new(SIG_BYTES).unwrap();
    for length in 0..=524_288usize {
        let expected = (length / SIG_BYTES).min(MAX_INPUT_CHECKS);
        assert_eq!(CheckBudget::new(length, sig_len).max_checks(), expected);
    }
    assert_eq!(CheckBudget::new(usize::MAX, sig_len).max_checks(), 20);

    // Derived threshold sizes: 20 full signatures + 10,000B body = 166,323 bytes.
    assert_eq!(MAX_INPUT_CHECKS * SIG_PUSH + BODY_PUSH_MAX, 166_323);
    assert_eq!(15 * SIG_PUSH + BODY_PUSH_MAX, 127_243);

    // Exact evaluation boundary at 2 * 7,812 = 15,624: one signature checked twice.
    let key = mock_key(5);
    let mut dup_body = vec![OP_DUP];
    dup_body.extend(push(&key));
    dup_body.push(OP_CHECKPQSIGVERIFY);
    dup_body.extend(push(&key));
    dup_body.push(OP_CHECKPQSIG);
    dup_body.extend([OP_SWAP, OP_DROP]);
    for (total, ok) in [(15_623usize, false), (15_624, true), (15_625, true)] {
        let fixed = push(&mock_sig(5)).len() + push(&dup_body).len() + 3;
        let pad = vec![1u8; total - fixed];
        let args = [pad, mock_sig(5)];
        assert_eq!(input_script(&args, &dup_body).len(), total);
        let (r, c) = run(&args, &dup_body);
        if ok {
            assert_eq!(r, Ok(true), "L={total}");
            assert_eq!(c.non_empty.get(), 2);
        } else {
            assert_eq!(
                interp_err(&r),
                Some(InterpreterError::PqCheckBudget),
                "L={total}"
            );
            assert_eq!(
                c.non_empty.get(),
                1,
                "over-budget check must not reach verifier"
            );
        }
    }

    // Skipped body filler also counts toward L (budget counts every encoded input-script byte).
    let mut body_paid = vec![OP_DUP];
    body_paid.extend(push(&key));
    body_paid.push(OP_CHECKPQSIGVERIFY);
    body_paid.extend(push(&key));
    body_paid.push(OP_CHECKPQSIG);
    body_paid.extend([OP_0, OP_IF]);
    for _ in 0..15 {
        body_paid.extend(push(&[0u8; 520]));
    }
    body_paid.push(OP_ENDIF);
    let (r, c) = run(&[mock_sig(5)], &body_paid);
    assert_eq!(r, Ok(true));
    assert_eq!(c.non_empty.get(), 2);

    // MAX_INPUT_CHECKS = 20: 19 and 20 pass; 21 aborts after exactly 20 verifications.
    for (k, ok) in [(19usize, true), (20, true), (21, false)] {
        let body = threshold_body(k, k as i64);
        let (r, c) = run(&threshold_slots(&vec![true; k]), &body);
        if ok {
            assert_eq!(r, Ok(true), "k={k}");
            assert_eq!(c.non_empty.get(), k);
        } else {
            assert_eq!(interp_err(&r), Some(InterpreterError::PqCheckBudget));
            assert_eq!(c.non_empty.get(), 20);
        }
    }

    // 20-of-20 with a 10,000-byte body measures exactly 166,323 bytes and succeeds.
    let mut full_body = threshold_body(20, 20);
    full_body.extend([OP_0, OP_IF]);
    while full_body.len() + 523 < 10_000 - 1 {
        full_body.extend(push(&[0u8; 520]));
    }
    let rest = 10_000 - 1 - full_body.len();
    if rest >= 3 {
        full_body.extend(push(&vec![0u8; rest - 3]));
    } else {
        full_body.extend(vec![OP_NOP; rest]);
    }
    full_body.push(OP_ENDIF);
    assert_eq!(full_body.len(), 10_000);
    let args = threshold_slots(&[true; 20]);
    assert_eq!(input_script(&args, &full_body).len(), 166_323);
    let (r, c) = run(&args, &full_body);
    assert_eq!(r, Ok(true));
    assert_eq!(c.non_empty.get(), 20);
}

// ---------------------------------------------------------------------------
// PQ checking opcodes, minimal encodings, CLTV, and malleability
// ---------------------------------------------------------------------------

// Properties: PP-36, PP-55, PP-66, PP-67, PP-68, PP-69, PP-70, PP-71, PP-72, PP-74, PP-75, PP-76, PP-77
/// Truth tables, stack effects, NULLFAIL, 256 hash types, underflow, key/signature length rules,
/// and `OP_CHECKPQSIGADD` 4-byte/5-byte number endpoints for all three PQ checking opcodes.
#[test]
fn pq_check_opcodes_semantics_nullfail_and_hash_types() {
    let pk = push(&mock_key(1));

    // OP_CHECKPQSIG returns exact 0x01 on valid sig and empty item on empty sig.
    let mut b_eq1 = pk.clone();
    b_eq1.extend([OP_CHECKPQSIG, OP_1, OP_EQUAL]);
    assert_eq!(run(&[mock_sig(1)], &b_eq1).0, Ok(true));
    let mut b_eq0 = pk.clone();
    b_eq0.extend([OP_CHECKPQSIG, OP_0, OP_EQUAL]);
    assert_eq!(run(&[vec![]], &b_eq0).0, Ok(true));

    // OP_CHECKPQSIGVERIFY pushes nothing and fails on empty signature.
    let mut b_ver = pk.clone();
    b_ver.extend([OP_CHECKPQSIGVERIFY, OP_1]);
    assert_eq!(run(&[mock_sig(1)], &b_ver).0, Ok(true));
    assert_eq!(
        interp_err(&run(&[vec![]], &b_ver).0),
        Some(InterpreterError::Verify)
    );

    // OP_CHECKPQSIGADD: exact signed 4-byte arithmetic, including i32::MAX -> 5-byte 2^31.
    for (n, signed, expect) in [
        (0i64, true, 1i64),
        (0, false, 0),
        (5, true, 6),
        (-1, true, 0),
        (-1, false, -1),
        (0x7fff_ffff, true, 0x8000_0000),
        (-0x7fff_ffff, true, -0x7fff_fffe),
        (-0x7fff_ffff, false, -0x7fff_ffff),
    ] {
        let mut body = push(&num::serialize(n));
        body.extend(&pk);
        body.push(OP_CHECKPQSIGADD);
        body.extend(push(&num::serialize(expect)));
        body.push(OP_EQUAL);
        let sig = if signed { mock_sig(1) } else { vec![] };
        assert_eq!(run(&[sig], &body).0, Ok(true), "n={n} signed={signed}");
    }

    // OP_CHECKPQSIGADD rejects non-minimal or 5-byte `n` before calling the verifier.
    for (n_bytes, ok) in [
        (vec![], true),
        (vec![0x01], true),
        (vec![0xff, 0xff, 0xff, 0x7f], true),
        (vec![0x00], false),                         // non-minimal zero
        (vec![0x80], false),                         // negative zero
        (vec![0x01, 0x00], false),                   // non-minimal one
        (vec![0x00, 0x00, 0x00, 0x80, 0x00], false), // 5-byte 2^31
    ] {
        let mut body = pk.clone();
        body.extend([OP_CHECKPQSIGADD, OP_DROP, OP_1]);
        let (r, c) = run(&[mock_sig(1), n_bytes.clone()], &body);
        assert_eq!(r == Ok(true), ok, "n={n_bytes:?}: {r:?}");
        if !ok {
            assert_eq!(c.non_empty.get(), 0, "bad n must fail before verifier");
        }
    }

    // Stack underflow runs zero checks.
    for (op, need) in [
        (OP_CHECKPQSIG, 2usize),
        (OP_CHECKPQSIGVERIFY, 2),
        (OP_CHECKPQSIGADD, 3),
    ] {
        for have in 0..need {
            let mut items = vec![mock_sig(1), vec![], mock_key(1)];
            let args: Vec<Vec<u8>> = items.drain(3 - have..).collect();
            let (r, c) = run(&args, &[op]);
            assert!(
                matches!(
                    interp_err(&r),
                    Some(InterpreterError::InvalidStackOperation(_))
                ),
                "op={op:#x} have={have}: {r:?}"
            );
            assert_eq!(c.non_empty.get(), 0);
        }
    }

    // NULLFAIL across all three opcodes: non-empty invalid signature aborts even if result dropped.
    for op in [OP_CHECKPQSIG, OP_CHECKPQSIGVERIFY, OP_CHECKPQSIGADD] {
        let mut body = if op == OP_CHECKPQSIGADD {
            vec![OP_0]
        } else {
            vec![]
        };
        body.extend(&pk);
        body.push(op);
        if op != OP_CHECKPQSIGVERIFY {
            body.push(OP_DROP);
        }
        body.push(OP_1);

        let (r, c) = run(&[mock_sig(2)], &body);
        assert_eq!(
            interp_err(&r),
            Some(InterpreterError::PqNullFail),
            "op={op:#x}"
        );
        assert_eq!(c.non_empty.get(), 1);

        let (r, c) = run(&[vec![]], &body);
        assert_eq!(r.is_ok(), op != OP_CHECKPQSIGVERIFY, "empty sig op={op:#x}");
        assert_eq!(c.non_empty.get(), 0);
    }

    // All 256 hash-type bytes: only 0x01 (SIGHASH_ALL) reaches the verifier and passes.
    let mut single = pk.clone();
    single.push(OP_CHECKPQSIG);
    for ht in 0u8..=255 {
        let mut sig = mock_sig(1);
        sig[SIG_BYTES] = ht;
        let (r, c) = run(&[sig], &single);
        if ht == SIGHASH_ALL {
            assert_eq!(r, Ok(true));
            assert_eq!(c.calls.get(), 1);
        } else {
            assert!(r.is_err(), "hash type {ht:#x} must fail");
            assert_eq!(
                c.calls.get(),
                0,
                "hash type {ht:#x} must not reach verifier"
            );
        }
    }

    // Exhaustive small k-of-n thresholds (n = 1..=5, k = 0..=n, all 2^n subsets).
    for n in 1..=5usize {
        for k in 0..=n {
            let body = threshold_body(n, k as i64);
            for mask in 0u32..(1 << n) {
                let signers: Vec<bool> = (0..n).map(|i| (mask >> i) & 1 == 1).collect();
                let count = signers.iter().filter(|s| **s).count();
                let (r, c) = run(&threshold_slots(&signers), &body);
                assert_eq!(r, Ok(count == k), "{k}-of-{n} mask={mask:b}");
                assert_eq!(c.non_empty.get(), count);
                assert_eq!(c.calls.get(), n);
            }
        }
    }
}

// Properties: PP-42, PP-43, PP-53, PP-54, PP-55, PP-56, PP-57, PP-58, PP-59, PP-65
/// Input-script push-only & minimal-push rules, body minimal-push/MINIMALIF/CLEANSTACK,
/// no-P2SH re-evaluation, altstack behavior, and BIP 65 CLTV enforcement.
#[test]
fn push_rules_minimal_encodings_no_p2sh_and_cltv() {
    let drop_true = [OP_DROP, OP_1];
    let run_raw_prefix = |prefix: &[u8]| {
        let mut raw = prefix.to_vec();
        raw.extend(push(&drop_true));
        let scanned = SpendingInput::scan(&raw)?;
        pq::eval_script(
            scanned.arguments(),
            &Code(scanned.body().to_vec()),
            &MockChecker::new(),
            budget_for(scanned.input_bytes()),
        )
    };

    // Every non-push opcode (including OP_RESERVED 0x50) fails SpendingInput::scan.
    for b in 0x4fu8..=0xff {
        let script = [b, 0x01, OP_1];
        let is_push = b == 0x4f || (0x51..=0x60).contains(&b);
        assert_eq!(
            SpendingInput::scan(&script).is_ok(),
            is_push,
            "input byte {b:#x}"
        );
    }
    for bad in [
        vec![0x4c, 0x01, 0x20],
        vec![0x4d, 0x01, 0x00, 0x20],
        vec![0x4e, 0x01, 0x00, 0x00, 0x00, 0x20],
        vec![0x01, 0x01],
        vec![0x01, 0x10],
        vec![0x01, 0x81],
        vec![0x4c, 0x00],
    ] {
        assert!(
            run_raw_prefix(&bad).is_err(),
            "non-minimal input push {bad:?}"
        );
    }
    for good in [
        vec![0x00],
        vec![0x4f],
        vec![0x51],
        vec![0x60],
        vec![0x01, 0x00],
        vec![0x01, 0x80],
        vec![0x01, 0x11],
    ] {
        assert_eq!(
            run_raw_prefix(&good),
            Ok(true),
            "minimal input push {good:?}"
        );
    }

    // Body minimal push: enforced when executed, ignored when skipped.
    assert!(run(&[], &[0x01, 0x01]).0.is_err());
    assert!(run(&[], &[0x4c, 0x01, 0x07]).0.is_err());
    assert_eq!(
        run(&[], &[OP_0, OP_IF, 0x01, 0x01, OP_ENDIF, OP_1]).0,
        Ok(true)
    );

    // MINIMALIF: IF/NOTIF accept only empty item or [0x01] when executed.
    for (arg, ok) in [
        (vec![], true),
        (vec![1], true),
        (vec![2], false),
        (vec![0], false),
        (vec![1, 0], false),
        (vec![0x80], false),
    ] {
        for op in [OP_IF, OP_NOTIF] {
            let (r, _) = run(
                core::slice::from_ref(&arg),
                &[op, OP_1, OP_ELSE, OP_1, OP_ENDIF],
            );
            assert_eq!(r == Ok(true), ok, "MINIMALIF op={op:#x} arg={arg:?}");
        }
    }

    // CLEANSTACK: exactly one item on main stack; altstack is ignored at exit; legacy truth cast.
    assert!(run(&[vec![]], &[OP_1]).0.is_err());
    assert!(run(&[], &[]).0.is_err());
    assert_eq!(run(&[], &[OP_1, OP_1, OP_TOALTSTACK]).0, Ok(true));
    for (item, truth) in [
        (vec![], false),
        (vec![0], false),
        (vec![0x80], false),
        (vec![0, 0x80], false),
        (vec![1], true),
        (vec![2], true),
        (vec![0, 1], true),
    ] {
        assert_eq!(
            run(core::slice::from_ref(&item), &[]).0,
            Ok(truth),
            "truth {item:?}"
        );
    }

    // No P2SH re-evaluation: HASH160 <20B> EQUAL over a failing inner script (`OP_RETURN`) passes.
    let fake_redeem = [OP_RETURN];
    let h160: [u8; 20] = ripemd::Ripemd160::digest(Sha256::digest(fake_redeem)).into();
    let mut p2sh_like = vec![0xa9]; // OP_HASH160
    p2sh_like.extend(push(&h160));
    p2sh_like.push(OP_EQUAL);
    assert_eq!(run(&[fake_redeem.to_vec()], &p2sh_like).0, Ok(true));

    // BIP 65 OP_CHECKLOCKTIMEVERIFY height/time/finality/5-byte u32::MAX endpoints.
    for (operand, lock_time, is_final, ok) in [
        (499_999_999i64, 499_999_998i64, false, false),
        (499_999_999, 499_999_999, false, true),
        (499_999_999, 500_000_000, false, false),
        (500_000_000, 499_999_999, false, false),
        (500_000_000, 500_000_000, false, true),
        (500_000_000, 500_000_001, false, true),
        (500_000_000, 500_000_001, true, false),
        (i64::from(u32::MAX), i64::from(u32::MAX), false, true),
    ] {
        let mut body = push(&num::serialize(operand));
        body.extend([OP_CLTV, OP_DROP, OP_1]);
        let checker = MockChecker::new().with_lock_time(lock_time, is_final);
        let res = run_with(&[], &body, &checker);
        if ok {
            assert_eq!(res, Ok(true), "cltv {operand}/{lock_time}/{is_final}");
        } else {
            assert_eq!(
                interp_err(&res),
                Some(InterpreterError::UnsatisfiedLockTime),
                "cltv {operand}/{lock_time}/{is_final}: {res:?}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Exhaustive 256-opcode executed and skipped sweep vs opcode_table.json
// ---------------------------------------------------------------------------

// Properties: PP-50, PP-52, PP-65, PP-144
/// Exhaustive 256-opcode sweep (`0x00..=0xff`) in executed and skipped branches, verified
/// against the exact `invalid_anywhere` and `fails_only_when_executed` classifications of
/// `opcode_table.json` (22 bytes invalid anywhere, 72 bytes invalid only when executed).
#[test]
fn exhaustive_256_opcode_sweep_matches_opcode_table() {
    let checker = MockChecker::accepting_all();

    // Pinned sets from the pre-deployment audit `opcode_table.json` for bytes 0x4f..=0xff.
    const EXPECTED_INVALID_ANYWHERE: &[u8] = &[
        0x65, 0x66, // OP_VERIF, OP_VERNOTIF
        0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x86, 0x8d, 0x8e, 0x95, 0x96, 0x97, 0x98, 0x99,
        0xab, // 15 disabled opcodes + OP_CODESEPARATOR (0xab)
        0xac, 0xad, 0xae, 0xaf, // 4 legacy signature opcodes
    ];
    let mut expected_fails_only_executed: Vec<u8> = vec![0x50, 0x62, 0x6a, 0x89, 0x8a];
    expected_fails_only_executed.extend(0xbdu8..=0xff);

    let mut invalid_anywhere = Vec::new();
    let mut fails_only_executed = Vec::new();

    for byte in 0x00u8..=0xff {
        // 1. Skipped-branch probe: `OP_0 OP_IF <instruction> OP_ENDIF OP_1`.
        let mut skipped = vec![OP_0, OP_IF];
        let skipped_ok = match byte {
            0x01..=0x4b => {
                skipped.push(byte);
                skipped.extend(core::iter::repeat_n(0xaa, usize::from(byte)));
                skipped.extend([OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            0x4c => {
                skipped.extend([0x4c, 0x01, 0xaa, OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            0x4d => {
                skipped.extend([0x4d, 0x01, 0x00, 0xaa, OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            0x4e => {
                skipped.extend([0x4e, 0x01, 0x00, 0x00, 0x00, 0xaa, OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            OP_IF | OP_NOTIF => {
                skipped.extend([byte, OP_ENDIF, OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            OP_ELSE => {
                skipped.extend([OP_ELSE, OP_1, OP_ENDIF]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            OP_ENDIF => {
                skipped.extend([OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
            _ => {
                skipped.extend([byte, OP_ENDIF, OP_1]);
                run_with(&[], &skipped, &checker) == Ok(true)
            }
        };

        // Push opcodes 0x00..=0x4e are always valid in skipped branches.
        if byte <= 0x4e {
            assert!(skipped_ok, "push opcode {byte:#04x} must pass when skipped");
            // Executed probe must never panic.
            let mut exec = vec![OP_1, OP_1, OP_1];
            match byte {
                0x00 => exec.push(0x00),
                0x01..=0x4b => {
                    exec.push(byte);
                    exec.extend(core::iter::repeat_n(0x01, usize::from(byte)));
                }
                0x4c => exec.extend([0x4c, 0x01, 0x01]),
                0x4d => exec.extend([0x4d, 0x01, 0x00, 0x01]),
                0x4e => exec.extend([0x4e, 0x01, 0x00, 0x00, 0x00, 0x01]),
                _ => unreachable!(),
            }
            let _ = run_with(&[], &exec, &checker);
            continue;
        }

        // 2. Executed-branch classification for 0x4f..=0xff with 6 small items on the stack.
        let args = vec![vec![1u8]; 6];
        let exec_res = run_with(&args, &[byte], &checker);
        let exec_class = match &exec_res {
            Ok(_) => "runs",
            Err(pq::Error::Script(script::Error::Interpreter(_, e))) => match e {
                InterpreterError::BadOpcode => "bad-opcode",
                InterpreterError::OpReturn => "op-return",
                InterpreterError::PqLegacyCheckSig | InterpreterError::PqMultisig => "legacy-check",
                _ => "runs",
            },
            Err(pq::Error::Script(script::Error::Opcode(
                zcash_script::opcode::Error::Disabled(_),
            ))) => "disabled",
            Err(_) => "runs",
        };

        if !skipped_ok {
            invalid_anywhere.push(byte);
            // Verify specific error classes for legacy checks vs disabled vs VERIF/VERNOTIF.
            let skipped_res = run_with(&[], &skipped, &checker);
            match byte {
                0xac | 0xad => assert_eq!(
                    interp_err(&skipped_res),
                    Some(InterpreterError::PqLegacyCheckSig)
                ),
                0xae | 0xaf => {
                    assert_eq!(interp_err(&skipped_res), Some(InterpreterError::PqMultisig))
                }
                0x65 | 0x66 => {
                    assert_eq!(interp_err(&skipped_res), Some(InterpreterError::BadOpcode))
                }
                _ => assert!(
                    matches!(
                        skipped_res,
                        Err(pq::Error::Script(script::Error::Opcode(
                            zcash_script::opcode::Error::Disabled(_)
                        )))
                    ),
                    "disabled byte {byte:#04x}: {skipped_res:?}"
                ),
            }
        } else if exec_class != "runs" {
            fails_only_executed.push(byte);
            if byte == OP_RETURN {
                assert_eq!(exec_class, "op-return");
            } else {
                assert_eq!(exec_class, "bad-opcode", "byte {byte:#04x}");
            }
        }
    }

    assert_eq!(invalid_anywhere, EXPECTED_INVALID_ANYWHERE);
    assert_eq!(fails_only_executed, expected_fails_only_executed);
    assert_eq!(
        checker.calls.get(),
        0,
        "skipped PQ opcodes never call checker"
    );

    // Upgradable NOPs (0xb0, 0xb2..=0xb9) execute as consensus no-ops on origin/main.
    for nop in [0xb0u8, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9] {
        assert_eq!(
            run_with(&[], &[nop, OP_1], &checker),
            Ok(true),
            "nop {nop:#x}"
        );
    }
}

// ---------------------------------------------------------------------------
// Static count, script malleability, and randomized budget/static-count invariant
// ---------------------------------------------------------------------------

// Properties: PP-90, PP-91
/// Static `signature_check_count` rules: counts PQ opcodes outside pushed data across all
/// branches (ignoring legacy opcodes, continuing past disabled/OP_RETURN, stopping on truncated
/// or oversized pushes).
#[test]
fn static_signature_check_count_rules() {
    let count = |b: &[u8]| pq::signature_check_count(&Code(b.to_vec()));
    assert_eq!(count(&[]), 0);
    assert_eq!(count(&[0xba, 0xbb, 0xbc]), 3);
    assert_eq!(count(&[OP_0, OP_IF, 0xba, OP_ELSE, 0xbb, OP_ENDIF]), 2);
    assert_eq!(count(&[0x03, 0xba, 0xbb, 0xbc, 0xba]), 1);
    assert_eq!(count(&[0x4c, 0x02, 0xba, 0xbb]), 0);
    assert_eq!(count(&[0xac, 0xad, 0xae, 0xaf]), 0);
    assert_eq!(count(&[0x7e, 0xba]), 1);
    assert_eq!(count(&[OP_RETURN, 0xba]), 1);
    assert_eq!(count(&[0xba, 0x05, 0x01]), 1);
    assert_eq!(count(&vec![0xba; 10_000]), 10_000);

    // An oversized (>520B) push stops parsing (such a body is unspendable anyway).
    let mut oversized = vec![0x4d];
    oversized.extend_from_slice(&521u16.to_le_bytes());
    oversized.extend(vec![0u8; 521]);
    oversized.push(OP_CHECKPQSIG);
    assert_eq!(count(&oversized), 0);
    assert!(run(&[], &oversized).0.is_err());

    // Legacy `sig_op_count` reads PQ opcodes as 0 and must not be used for PQ scripts.
    assert_eq!(Code(vec![0xba, 0xbb, 0xbc]).sig_op_count(true), 0);
}

// Properties: PP-57, PP-70, PP-100, PP-138
/// Script-level malleability: `NUMEQUAL` thresholds reject surplus signatures and non-empty
/// filler in empty slots; truth-only or dropped arguments allow multiple spellings by design.
#[test]
fn script_malleability_threshold_and_slot_rules() {
    // 2-of-3 with NUMEQUAL rejects 3 signatures (no stripping) and rejects junk in empty slot.
    let eq_2of3 = threshold_body(3, 2);
    let all3 = vec![mock_sig(3), mock_sig(2), mock_sig(1)];
    let two = vec![vec![], mock_sig(2), mock_sig(1)];
    assert_eq!(run(&two, &eq_2of3).0, Ok(true));
    assert_eq!(run(&all3, &eq_2of3).0, Ok(false));

    // A signature in the wrong key's slot triggers NULLFAIL (never treated as false).
    let wrong_slot = vec![vec![], vec![], mock_sig(2)];
    assert_eq!(
        interp_err(&run(&wrong_slot, &threshold_body(3, 1)).0),
        Some(InterpreterError::PqNullFail)
    );

    // Replacing an empty slot in a 1-of-2 with any non-empty junk aborts.
    let eq_1of2 = threshold_body(2, 1);
    assert_eq!(run(&[vec![], mock_sig(1)], &eq_1of2).0, Ok(true));
    for junk in [vec![0u8], vec![1], vec![0x80], vec![2; 7_813]] {
        assert!(run(&[junk, mock_sig(1)], &eq_1of2).0.is_err());
    }

    // Conversely, `GREATERTHANOREQUAL` (0xa2) allows stripping a 3rd signature.
    let mut ge_2of3 = Vec::new();
    for i in 0..3 {
        ge_2of3.extend(push(&mock_key(i + 1)));
        ge_2of3.push(if i == 0 {
            OP_CHECKPQSIG
        } else {
            OP_CHECKPQSIGADD
        });
    }
    ge_2of3.extend([0x52, 0xa2]); // OP_2 OP_GREATERTHANOREQUAL
    assert_eq!(run(&all3, &ge_2of3).0, Ok(true));
    assert_eq!(run(&two, &ge_2of3).0, Ok(true));
}

// Properties: PP-79, PP-90, PP-93
/// Randomized invariant over 3,000 generated scripts: deterministic results, non-empty checks
/// never exceed `min(floor(L / 7,812), 20)`, and checker calls never exceed static count.
#[test]
fn random_scripts_respect_budget_and_static_count() {
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut accepted = 0usize;
    let mut over_budget = 0usize;
    for _ in 0..3_000 {
        let mut body = Vec::new();
        let mut depth = 0usize;
        for _ in 0..rng.below(40) {
            match rng.below(16) {
                0..=3 => body.extend(push(&mock_key(rng.below(3) as u8 + 1))),
                4 => body.push(OP_CHECKPQSIG),
                5 => body.push(OP_CHECKPQSIGVERIFY),
                6 => body.push(OP_CHECKPQSIGADD),
                7 => body.push(OP_DUP),
                8 => body.push(OP_2DUP),
                9 => body.push(OP_SWAP),
                10 => body.push(OP_DROP),
                11 => {
                    body.push(OP_IF);
                    depth += 1;
                }
                12 if depth > 0 => body.push(OP_ELSE),
                13 if depth > 0 => {
                    body.push(OP_ENDIF);
                    depth -= 1;
                }
                14 => body.push(OP_0),
                _ => body.push(OP_1),
            }
        }
        body.extend(vec![OP_ENDIF; depth]);
        let args: Vec<Vec<u8>> = (0..rng.below(6))
            .map(|_| match rng.below(5) {
                0 => vec![],
                1 => vec![1],
                2 => mock_key(1),
                _ => mock_sig(rng.below(3) as u8 + 1),
            })
            .collect();
        let total = input_script(&args, &body).len();
        let (r1, c1) = run(&args, &body);
        let (r2, c2) = run(&args, &body);
        assert_eq!(r1, r2);
        assert_eq!(c1.non_empty.get(), c2.non_empty.get());
        let cap = (total / SIG_BYTES).min(MAX_INPUT_CHECKS);
        assert!(c1.non_empty.get() <= cap);
        let static_count = pq::signature_check_count(&Code(body)) as usize;
        assert!(c1.calls.get() <= static_count);
        if r1 == Ok(true) {
            accepted += 1;
        }
        if interp_err(&r1) == Some(InterpreterError::PqCheckBudget) {
            over_budget += 1;
        }
    }
    assert!(
        accepted > 0 && over_budget > 0,
        "random generator must hit both accept and over-budget paths: accepted={accepted} over_budget={over_budget}"
    );
}

// Properties: PP-78, PP-79
/// `eval_script` enforces the caller-supplied `CheckBudget`: passing a zero budget rejects
/// even a valid single-key signature before reaching the checker.
#[test]
fn eval_script_enforces_caller_budget() {
    let mut body = push(&mock_key(1));
    body.push(OP_CHECKPQSIG);
    let args = push(&mock_sig(1));
    let c = MockChecker::new();
    let r = pq::eval_script(
        &args,
        &Code(body),
        &c,
        CheckBudget::new(0, NonZeroUsize::MIN),
    );
    assert_eq!(interp_err(&r), Some(InterpreterError::PqCheckBudget));
    assert_eq!(c.calls.get(), 0);
}

// ---------------------------------------------------------------------------
// Legacy 191 vs 182 check-count rationale verification (pzip-9)
// ---------------------------------------------------------------------------

#[cfg(feature = "signature-validation")]
mod legacy_check_count {
    use super::*;
    use zcash_script::{interpreter::Flags, signature};

    struct CountingLegacy {
        calls: Cell<usize>,
        accept_key: u8,
    }

    impl interpreter::SignatureChecker for CountingLegacy {
        fn check_sig(&self, _: &signature::Decoded, key: &[u8], _: &Code) -> bool {
            self.calls.set(self.calls.get() + 1);
            key.get(1) == Some(&self.accept_key)
        }
        fn check_lock_time(&self, _: i64) -> bool {
            false
        }
    }

    fn der_sig() -> Vec<u8> {
        vec![0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x01]
    }

    fn legacy_key(tag: u8) -> Vec<u8> {
        let mut k = vec![0x02; 33];
        k[1] = tag;
        k
    }

    fn multisig(n: u8, verify: bool) -> Vec<u8> {
        let mut s = vec![OP_0];
        s.extend(push(&der_sig()));
        s.push(OP_1);
        s.extend(push(&legacy_key(0xaa)));
        for _ in 1..n {
            s.extend(push(&legacy_key(0x00)));
        }
        s.extend(push(&[n]));
        s.push(if verify { 0xaf } else { 0xae });
        s
    }

    fn run_legacy(script: Vec<u8>) -> (Result<bool, script::Error>, usize) {
        let c = CountingLegacy {
            calls: Cell::new(0),
            accept_key: 0xaa,
        };
        let r = script::Raw::from_raw_parts(vec![], script)
            .eval(Flags::empty(), &c)
            .map_err(|(_, e)| e);
        (r, c.calls.get())
    }

    // Properties: PP-80
    /// Verifies the pzip-9 measurement: legacy script rules allow 191 signature checks in 201
    /// operations (9 x 1-of-20 CHECKMULTISIGVERIFY + 1 x 1-of-11 CHECKMULTISIG), vs 182 when
    /// spending a separate VERIFY after each CHECKMULTISIG.
    #[test]
    fn legacy_rules_allow_191_checks_in_201_operations() {
        let mut s = Vec::new();
        for _ in 0..9 {
            s.extend(multisig(20, true));
        }
        s.extend(multisig(11, false));
        assert!(s.len() <= 10_000);
        let (r, calls) = run_legacy(s);
        assert_eq!(r, Ok(true));
        assert_eq!(calls, 191);

        // One additional key exceeds the 201-operation limit.
        let mut over = Vec::new();
        for _ in 0..9 {
            over.extend(multisig(20, true));
        }
        over.extend(multisig(12, false));
        assert!(matches!(
            run_legacy(over).0,
            Err(script::Error::Interpreter(_, InterpreterError::OpCount))
        ));

        // 9 x (CHECKMULTISIG + VERIFY) + 1 x 1-of-2 = 201 ops, 182 checks.
        let mut s182 = Vec::new();
        for _ in 0..9 {
            s182.extend(multisig(20, false));
            s182.push(OP_VERIFY);
        }
        s182.extend(multisig(2, false));
        let (r, calls) = run_legacy(s182);
        assert_eq!(r, Ok(true));
        assert_eq!(calls, 182);
    }
}
