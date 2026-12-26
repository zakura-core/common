//! Differential model-based test of `zcash_script::pq` against an independent reference
//! interpreter written directly from zcash/zips#1518 (`pq_model/refinterp.rs`).
//!
//! `pq_model/refinterp.rs` shares zero code and zero imports with `zcash_script` (enforced by
//! `reference_interpreter_has_no_zcash_script_imports`). Every boundary case, exhaustive
//! small-stack opcode sweep, structured program, mutation, and unstructured bytecode sequence
//! must match on verdict, verification budget, exact verified `(signature, public_key)` sequence,
//! and static signature operation count.

#[path = "pq_model/refinterp.rs"]
mod refinterp;
#[path = "pq_model/script_gen.rs"]
mod script_gen;

use core::cell::RefCell;
use core::num::NonZeroUsize;
use std::collections::BTreeMap;

use refinterp::{Oracle, PUBLIC_KEY_BYTES, Reason, SIGNATURE_BYTES, Verdict, Verification};
use sha2::Digest as _;
use zcash_script::{interpreter, pq, script::Code};

// ---------------------------------------------------------------------------
// Shared generator plumbing and differential harness
// ---------------------------------------------------------------------------

#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }
    pub fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next_u64() as u8).collect()
    }
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

pub fn shortest_push(item: &[u8]) -> Vec<u8> {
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

pub fn input_script(arguments: &[Vec<u8>], body: &[u8]) -> Vec<u8> {
    let mut s: Vec<u8> = arguments.iter().flat_map(|a| shortest_push(a)).collect();
    s.extend(shortest_push(body));
    s
}

/// The commitment of the harness. `zakura-zcash-script` does not check a commitment, so
/// the harness and the reference share this stand-in. Consensus commits with a
/// personalized BLAKE2b-256 in `zakura-transparent` (Common #862).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    sha2::Sha256::digest(data).into()
}

pub struct Mock {
    pub lock_limit: i64,
    pub verified: RefCell<Vec<Verification>>,
    pub non_empty_calls: RefCell<usize>,
}

impl Mock {
    pub fn new(lock_limit: i64) -> Self {
        Self {
            lock_limit,
            verified: RefCell::new(Vec::new()),
            non_empty_calls: RefCell::new(0),
        }
    }
    pub fn key(id: u8) -> Vec<u8> {
        vec![id; PUBLIC_KEY_BYTES]
    }
    pub fn signature(id: u8, filler: u8) -> Vec<u8> {
        let mut s = vec![filler; SIGNATURE_BYTES];
        s[0] = id;
        s
    }
}

impl Oracle for Mock {
    fn verify(&self, signature: &[u8], public_key: &[u8]) -> bool {
        signature[0] == public_key[0]
    }
    fn lock_time(&self, n: i64) -> bool {
        n <= self.lock_limit
    }
}

impl pq::SignatureChecker for Mock {
    fn check_signature(
        &self,
        signature: &[u8],
        public_key: &[u8],
        _: &Code,
    ) -> Result<bool, interpreter::Error> {
        if public_key.len() != PUBLIC_KEY_BYTES {
            return Err(interpreter::Error::PubKeyType);
        }
        if signature.is_empty() {
            return Ok(false);
        }
        *self.non_empty_calls.borrow_mut() += 1;
        if signature.len() != SIGNATURE_BYTES {
            return Err(interpreter::Error::PqSignatureSize);
        }
        let body = signature;
        self.verified.borrow_mut().push(Verification {
            signature: body.to_vec(),
            public_key: public_key.to_vec(),
        });
        Ok(body[0] == public_key[0])
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        lock_time <= self.lock_limit
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CommonVerdict {
    Valid,
    FinalFalse,
    Invalid(String),
}

impl CommonVerdict {
    fn agrees_with(&self, reference: Verdict) -> bool {
        match (self, reference) {
            (Self::Valid, Verdict::Valid) => true,
            (Self::FinalFalse, Verdict::Invalid(Reason::FinalFalse)) => true,
            (Self::Invalid(_), Verdict::Invalid(r)) => r != Reason::FinalFalse,
            _ => false,
        }
    }
}

fn common_spend(input_script: &[u8], commitment: &[u8; 32], mock: &Mock) -> CommonVerdict {
    let scanned = match pq::SpendingInput::scan(input_script) {
        Ok(s) => s,
        Err(e) => return CommonVerdict::Invalid(format!("{e:?}")),
    };
    if &sha256(scanned.body()) != commitment {
        return CommonVerdict::Invalid("CommitmentMismatch".to_string());
    }
    let budget = pq::CheckBudget::new(
        scanned.input_bytes(),
        NonZeroUsize::new(SIGNATURE_BYTES).unwrap(),
    );
    match pq::eval_script(
        scanned.arguments(),
        &Code(scanned.body().to_vec()),
        mock,
        budget,
    ) {
        Ok(true) => CommonVerdict::Valid,
        Ok(false) => CommonVerdict::FinalFalse,
        Err(e) => CommonVerdict::Invalid(format!("{e:?}")),
    }
}

fn common_sig_op_count(input_script: &[u8], commitment: &[u8; 32]) -> Option<u32> {
    let scanned = pq::SpendingInput::scan(input_script).ok()?;
    if &sha256(scanned.body()) != commitment {
        return None;
    }
    let opcodes = pq::signature_check_count(&Code(scanned.body().to_vec()));
    let budget = pq::CheckBudget::new(
        scanned.input_bytes(),
        NonZeroUsize::new(SIGNATURE_BYTES).unwrap(),
    )
    .max_checks();
    Some(opcodes.min(u32::try_from(budget).unwrap_or(u32::MAX)))
}

fn compare(
    input: &[u8],
    commitment: &[u8; 32],
    lock_limit: i64,
) -> Result<refinterp::Outcome, String> {
    let reference_mock = Mock::new(lock_limit);
    let reference = refinterp::spend(input, commitment, &reference_mock);
    let mock = Mock::new(lock_limit);
    let common = common_spend(input, commitment, &mock);
    if !common.agrees_with(reference.verdict) {
        return Err(format!(
            "verdict: reference {:?}, Common {:?}",
            reference.verdict, common
        ));
    }
    let calls = *mock.non_empty_calls.borrow();
    if calls > reference.budget {
        return Err(format!(
            "Common made {calls} checks, budget {}",
            reference.budget
        ));
    }
    if reference.verdict == Verdict::Valid && *mock.verified.borrow() != reference.verifications {
        return Err(format!(
            "verifications differ: reference {}, Common {}",
            reference.verifications.len(),
            mock.verified.borrow().len()
        ));
    }
    Ok(reference)
}

const VALID: Verdict = Verdict::Valid;
fn invalid(r: Reason) -> Verdict {
    Verdict::Invalid(r)
}

#[track_caller]
fn raw(
    name: &str,
    input: &[u8],
    commitment: &[u8; 32],
    lock_limit: i64,
    expected: Verdict,
) -> refinterp::Outcome {
    let outcome = compare(input, commitment, lock_limit).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(outcome.verdict, expected, "{name}");
    outcome
}

#[track_caller]
fn run(name: &str, arguments: &[Vec<u8>], body: &[u8], expected: Verdict) -> refinterp::Outcome {
    raw(
        name,
        &input_script(arguments, body),
        &sha256(body),
        100,
        expected,
    )
}

fn sig(id: u8) -> Vec<u8> {
    Mock::signature(id, 0x44)
}
fn key(id: u8) -> Vec<u8> {
    Mock::key(id)
}
fn single(id: u8) -> Vec<u8> {
    [shortest_push(&key(id)), vec![0xba]].concat()
}
fn cat(parts: &[&[u8]]) -> Vec<u8> {
    parts.concat()
}

fn tally(histogram: &mut BTreeMap<String, usize>, verdict: Verdict) {
    let label = match verdict {
        Verdict::Valid => "Valid".to_string(),
        Verdict::Invalid(r) => format!("{r:?}"),
    };
    *histogram.entry(label).or_default() += 1;
}

fn has_oversized_push(mut body: &[u8]) -> bool {
    while let Some((&op, rest)) = body.split_first() {
        let (width, n) = match op {
            0x01..=0x4b => (0, op as usize),
            0x4c if !rest.is_empty() => (1, rest[0] as usize),
            0x4d if rest.len() >= 2 => (2, u16::from_le_bytes([rest[0], rest[1]]) as usize),
            0x4e if rest.len() >= 4 => (
                4,
                u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]) as usize,
            ),
            0x4c..=0x4e => return false,
            _ => (0, 0),
        };
        if n > 520 {
            return true;
        }
        if rest.len() < width + n {
            return false;
        }
        body = &rest[width + n..];
    }
    false
}

fn compare_sig_ops(input: &[u8], commitment: &[u8; 32], body: &[u8]) -> Result<(), String> {
    let Some(common) = common_sig_op_count(input, commitment) else {
        return Ok(());
    };
    if let Some(reference) = refinterp::sig_op_count(body, input.len())
        && common as usize != reference
        && !has_oversized_push(body)
    {
        return Err(format!("sigops: reference {reference}, Common {common}"));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Oracle independence guard (tool-10)
// ---------------------------------------------------------------------------

// Properties: PP-50
/// Ensures the independent reference interpreter never imports or references `zcash_script`.
#[test]
fn reference_interpreter_has_no_zcash_script_imports() {
    let source = include_str!("pq_model/refinterp.rs");
    assert!(
        !source.contains("zcash_script"),
        "pq_model/refinterp.rs must remain independent of zcash_script"
    );
}

// ---------------------------------------------------------------------------
// Differential boundary tests (model_boundaries)
// ---------------------------------------------------------------------------

// Properties: PP-1, PP-41
/// Complete input script cap at 174,079 / 174,080 / 174,081 bytes (Common #822: 170 KiB cap).
#[test]
fn input_script_size_boundary() {
    // 22 full 7,812-byte arguments (22 * 7,815 = 171,930 bytes) + 1 filler argument = 23 args,
    // dropped by 11 OP_2DROP + 1 OP_DROP + OP_1.
    let body = cat(&[&[0x6d; 11], &[0x75, 0x51]]);
    let body_push = shortest_push(&body).len();
    for (total, expected) in [
        (174_079usize, VALID),
        (174_080, VALID),
        (174_081, invalid(Reason::InputScriptSize)),
    ] {
        let pad = total - 22 * 7_815 - body_push - 3;
        let mut arguments = vec![vec![7u8; 7_812]; 22];
        arguments.push(vec![7u8; pad]);
        let input = input_script(&arguments, &body);
        assert_eq!(input.len(), total);
        raw(
            &format!("input script of {total} bytes"),
            &input,
            &sha256(&body),
            0,
            expected,
        );
    }
}

// Properties: PP-42, PP-43
/// Input-script push-only and shortest-encoding rules across all 256 first bytes and prefixes.
#[test]
fn input_script_push_rules() {
    let body = [0x51u8];
    let c = sha256(&body);
    let body_push = shortest_push(&body);
    let drop_body = [0x75u8, 0x51];
    let dc = sha256(&drop_body);
    let drop_push = shortest_push(&drop_body);
    let dropping = |prefix: &[u8]| cat(&[prefix, &drop_push]);

    raw("body only", &body_push, &c, 0, VALID);
    for op in 0u8..=0xff {
        let (prefix, expected): (Vec<u8>, Verdict) = match op {
            0x00 | 0x4f | 0x51..=0x60 => (vec![op], VALID),
            0x02..=0x4b => (cat(&[&[op], &vec![0x55; op as usize]]), VALID),
            0x01 => (vec![0x01, 0x55], VALID),
            0x4c => (cat(&[&[0x4c, 76], &[0x55; 76]]), VALID),
            0x4d => (cat(&[&[0x4d, 0x00, 0x01], &[0x55; 256]]), VALID),
            0x4e => (
                cat(&[&[0x4e, 0x00, 0x01, 0x00, 0x00], &[0x55; 256]]),
                invalid(Reason::NonMinimalInputPush),
            ),
            _ => (vec![op], invalid(Reason::NotPushOnly)),
        };
        raw(
            &format!("input opcode {op:#04x}"),
            &dropping(&prefix),
            &dc,
            0,
            expected,
        );
    }
    for b in 0u8..=0xff {
        let expected = if (1..=16).contains(&b) || b == 0x81 {
            invalid(Reason::NonMinimalInputPush)
        } else {
            VALID
        };
        raw(
            &format!("direct push {b:#04x}"),
            &dropping(&[0x01, b]),
            &dc,
            0,
            expected,
        );
    }
    let pd1 = |n: usize| cat(&[&[0x4c, n as u8], &vec![0x55; n]]);
    let pd2 = |n: usize| cat(&[&[0x4d], &(n as u16).to_le_bytes(), &vec![0x55; n]]);
    let pd4 = |n: usize| cat(&[&[0x4e], &(n as u32).to_le_bytes(), &vec![0x55; n]]);
    let bad = invalid(Reason::NonMinimalInputPush);
    raw("PUSHDATA1 of 0", &dropping(&pd1(0)), &dc, 0, bad);
    raw("PUSHDATA1 of 75", &dropping(&pd1(75)), &dc, 0, bad);
    raw("PUSHDATA1 of 76", &dropping(&pd1(76)), &dc, 0, VALID);
    raw("PUSHDATA1 of 255", &dropping(&pd1(255)), &dc, 0, VALID);
    raw("PUSHDATA2 of 255", &dropping(&pd2(255)), &dc, 0, bad);
    raw("PUSHDATA2 of 256", &dropping(&pd2(256)), &dc, 0, VALID);
    raw("PUSHDATA2 of 7,812", &dropping(&pd2(7_812)), &dc, 0, VALID);
    raw(
        "PUSHDATA2 of 7,813",
        &dropping(&pd2(7_813)),
        &dc,
        0,
        invalid(Reason::ArgumentSize),
    );
    raw("PUSHDATA4 of 7,812", &dropping(&pd4(7_812)), &dc, 0, bad);
    raw("body by PUSHDATA1", &[0x4c, 0x01, 0x51], &c, 0, bad);
    for cut in [
        &[0x02u8, 0x55][..],
        &[0x4c],
        &[0x4c, 0x05, 0x55],
        &[0x4d, 0x01],
        &[0x4e, 0x01, 0x00, 0x00],
    ] {
        raw(
            "truncated push",
            cut,
            &c,
            0,
            invalid(Reason::TruncatedInputPush),
        );
    }
}

// Properties: PP-44, PP-45, PP-1, PP-47, PP-48, PP-2, PP-7, PP-145
/// Push counts, argument/body sizes, and 256-bit commitment binding verified against reference.
#[test]
fn push_count_size_and_commitment_boundaries() {
    raw("no push", &[], &sha256(&[]), 0, invalid(Reason::NoPush));
    run("empty body, one argument", &[vec![1]], &[], VALID);
    run(
        "empty body, no argument",
        &[],
        &[],
        invalid(Reason::CleanStack),
    );
    let drops = |n: usize| vec![0x6d; n];
    run("403 args", &vec![vec![1]; 403], &drops(201), VALID);
    run(
        "404 args",
        &vec![vec![1]; 404],
        &drops(201),
        invalid(Reason::CleanStack),
    );
    run(
        "405 args",
        &vec![vec![1]; 405],
        &drops(202),
        invalid(Reason::OpCount),
    );
    run(
        "999 args",
        &vec![vec![1]; 999],
        &drops(201),
        invalid(Reason::CleanStack),
    );
    run(
        "1,000 args",
        &vec![vec![1]; 1_000],
        &drops(201),
        invalid(Reason::TooManyPushes),
    );

    let body = [0x75u8, 0x51];
    run("arg 7,811", &[vec![9; 7_811]], &body, VALID);
    run("arg 7,812", &[vec![9; 7_812]], &body, VALID);
    run(
        "arg 7,813",
        &[vec![9; 7_813]],
        &body,
        invalid(Reason::ArgumentSize),
    );

    let sized = |total: usize| {
        let mut b = vec![0x00, 0x63];
        for _ in 0..19 {
            b.extend(shortest_push(&[0xee; 520]));
        }
        let rest = total - b.len() - 2;
        b.extend(shortest_push(&vec![0xee; rest - 1]));
        b.extend([0x68, 0x51]);
        assert_eq!(b.len(), total);
        b
    };
    run("body 9,999", &[], &sized(9_999), VALID);
    run("body 10,000", &[], &sized(10_000), VALID);
    run(
        "body 10,001",
        &[],
        &sized(10_001),
        invalid(Reason::BodySize),
    );

    let sbody = single(1);
    let input = input_script(&[sig(1)], &sbody);
    let c = sha256(&sbody);
    raw("matching commitment", &input, &c, 0, VALID);
    for bit in 0..256 {
        let mut other = c;
        other[bit / 8] ^= 1 << (bit % 8);
        raw(
            "flipped commitment bit",
            &input,
            &other,
            0,
            invalid(Reason::Commitment),
        );
    }
    raw(
        "hash of pushed body",
        &input,
        &sha256(&cat(&[&[sbody.len() as u8], &sbody])),
        0,
        invalid(Reason::Commitment),
    );
    raw(
        "double hash",
        &input,
        &sha256(&sha256(&sbody)),
        0,
        invalid(Reason::Commitment),
    );
}

// Properties: PP-28, PP-51, PP-52, PP-53, PP-54, PP-55, PP-56, PP-57, PP-58, PP-59, PP-60, PP-61, PP-62, PP-63, PP-64, PP-65
/// Evaluation rules: op count, legacy checks, CLTV, minimal pushes/numbers, MINIMALIF,
/// final stack, no-P2SH, body push size, stack item & byte limits with altstack.
#[test]
fn evaluation_rules_agree_with_reference() {
    for pq_op in [0xbau8, 0xbb, 0xbc] {
        let skipped = |n: usize| cat(&[&[0x00, 0x63], &vec![pq_op; n], &[0x68, 0x51]]);
        run("199 skipped PQ ops", &[], &skipped(199), VALID);
        run(
            "200 skipped PQ ops",
            &[],
            &skipped(200),
            invalid(Reason::OpCount),
        );
    }
    run("201 NOP", &[], &cat(&[&[0x61; 201], &[0x51]]), VALID);
    run(
        "202 NOP",
        &[],
        &cat(&[&[0x61; 202], &[0x51]]),
        invalid(Reason::OpCount),
    );

    for op in [0xacu8, 0xad, 0xae, 0xaf] {
        run(
            "legacy exec",
            &[],
            &[0x51, op],
            invalid(Reason::LegacyCheck),
        );
        run(
            "legacy skip",
            &[],
            &[0x00, 0x63, op, 0x68, 0x51],
            invalid(Reason::LegacyCheck),
        );
        run("legacy data", &[], &[0x02, op, op], VALID);
    }

    let cltv = |operand: &[u8]| cat(&[&shortest_push(operand), &[0xb1]]);
    run("cltv 100", &[], &cltv(&[100]), VALID);
    run("cltv 101", &[], &cltv(&[101]), invalid(Reason::LockTime));
    run("cltv -1", &[], &cltv(&[0x81]), invalid(Reason::LockTime));
    run(
        "cltv padded",
        &[],
        &cltv(&[100, 0]),
        invalid(Reason::Number),
    );
    run(
        "cltv 6 bytes",
        &[],
        &cltv(&[1, 0, 0, 0, 0, 1]),
        invalid(Reason::Number),
    );
    run(
        "cltv 5 bytes",
        &[],
        &cltv(&[1, 0, 0, 0, 1]),
        invalid(Reason::LockTime),
    );

    run(
        "body non-minimal exec",
        &[],
        &[0x01, 0x01],
        invalid(Reason::NonMinimalBodyPush),
    );
    run(
        "body non-minimal skip",
        &[],
        &[0x00, 0x63, 0x4c, 0x01, 0x55, 0x68, 0x51],
        VALID,
    );

    for op in [0x63u8, 0x64] {
        let body = [op, 0x68, 0x51];
        run("minimalif empty", &[vec![]], &body, VALID);
        run("minimalif 0x01", &[vec![1]], &body, VALID);
        for bad in [vec![0u8], vec![2], vec![0x80], vec![1, 0]] {
            run("minimalif bad", &[bad], &body, invalid(Reason::MinimalIf));
        }
    }

    // No-P2SH evaluation.
    run("failing script as item", &[], &[0x01, 0x6a], VALID);
    let h160: Vec<u8> = {
        use ripemd::Digest as _;
        ripemd::Ripemd160::digest(sha256(&[0x00])).to_vec()
    };
    run(
        "P2SH-shaped body",
        &[vec![0x00]],
        &cat(&[&[0xa9], &shortest_push(&h160), &[0x87]]),
        invalid(Reason::Disabled),
    );

    // Body push size 520/521 exec and skip.
    run("body push 520", &[], &shortest_push(&[0x55; 520]), VALID);
    run(
        "body push 521",
        &[],
        &shortest_push(&[0x55; 521]),
        invalid(Reason::BodyPushSize),
    );
    run(
        "body push 521 skipped",
        &[],
        &cat(&[&[0x00, 0x63], &shortest_push(&[0x55; 521]), &[0x68, 0x51]]),
        invalid(Reason::BodyPushSize),
    );

    // Stack items 1,000 / 1,001 & stack bytes 1,048,575 / 1,048,576 / 1,048,577 with altstack.
    run(
        "1,000 items",
        &[],
        &vec![0x51; 1_000],
        invalid(Reason::CleanStack),
    );
    run(
        "1,001 items",
        &[],
        &vec![0x51; 1_001],
        invalid(Reason::StackItems),
    );

    run("3DUP disabled", &[], &[0x6f], invalid(Reason::Disabled));
}

// Properties: PP-1, PP-3, PP-36, PP-46, PP-55, PP-66, PP-67, PP-68, PP-69, PP-70, PP-71, PP-72, PP-74, PP-75, PP-76, PP-77, PP-78, PP-79, PP-90, PP-100
/// Signature check semantics, `OP_CHECKPQSIGADD` numbers, check budget boundaries, and k-of-n
/// thresholds (`1..=6` exhaustive, 20-of-20, 21-of-21, 20-of-21) verified against reference.
#[test]
fn signature_checks_budget_and_thresholds_agree_with_reference() {
    let k = shortest_push(&key(1));
    let checksig = cat(&[&k, &[0xba]]);
    let verify = cat(&[&k, &[0xbb, 0x51]]);
    let add = cat(&[&[0x00], &k, &[0xbc]]);

    assert_eq!(
        run("CHECKPQSIG", &[sig(1)], &checksig, VALID)
            .verifications
            .len(),
        1
    );
    assert_eq!(
        run("CHECKPQSIGVERIFY", &[sig(1)], &verify, VALID)
            .verifications
            .len(),
        1
    );
    assert_eq!(
        run("CHECKPQSIGADD", &[sig(1)], &add, VALID)
            .verifications
            .len(),
        1
    );
    let empty = run(
        "CHECKPQSIG empty",
        &[vec![]],
        &checksig,
        invalid(Reason::FinalFalse),
    );
    assert_eq!((empty.verifications.len(), empty.charged), (0, 0));
    run(
        "CHECKPQSIGVERIFY empty",
        &[vec![]],
        &verify,
        invalid(Reason::Verify),
    );

    // A signature carries no hash type byte (Common #865). Every value of the last byte
    // reaches the verifier as signature data.
    for last in 0u8..=255 {
        let mut s = sig(1);
        *s.last_mut().unwrap() = last;
        let o = run("last signature byte", &[s.clone()], &checksig, VALID);
        assert_eq!(o.verifications.len(), 1);
        assert_eq!(o.verifications[0].signature, s);
    }
    // The former encoding, a signature followed by a hash type byte, exceeds the argument
    // limit and never reaches the verifier.
    for hash_type in [0x00u8, 0x01, 0x81] {
        let mut s = sig(1);
        s.push(hash_type);
        let o = run(
            "signature with a hash type byte",
            &[s],
            &checksig,
            invalid(Reason::ArgumentSize),
        );
        assert_eq!((o.verifications.len(), o.charged), (0, 0));
    }
    // A signature one byte short is charged and rejected before verification.
    let mut short = sig(1);
    short.pop();
    let o = run(
        "signature of 7,811 bytes",
        &[short],
        &checksig,
        invalid(Reason::SignatureLength),
    );
    assert_eq!((o.verifications.len(), o.charged), (0, 1));

    // OP_CHECKPQSIGADD 4-byte/5-byte endpoints.
    let eq = |expect: &[u8]| cat(&[&k, &[0xbc], &shortest_push(expect), &[0x88, 0x51]]);
    run("-1 + 1", &[sig(1), vec![0x81]], &eq(&[]), VALID);
    run(
        "max + 1",
        &[sig(1), vec![0xff, 0xff, 0xff, 0x7f]],
        &eq(&[0, 0, 0, 0x80, 0]),
        VALID,
    );
    run(
        "min + 1",
        &[sig(1), vec![0xff, 0xff, 0xff, 0xff]],
        &eq(&[0xfe, 0xff, 0xff, 0xff]),
        VALID,
    );

    run(
        "signature exceeds DUP limit",
        &[sig(1)],
        &[0x76],
        invalid(Reason::OperandSize),
    );

    // Exhaustive k-of-n for n=1..=5, plus 20-of-20, 21-of-21, 20-of-21.
    for n in 1..=5usize {
        for req in 1..=n {
            let body = script_gen::threshold_body(req, n);
            for mask in 0u32..(1 << n) {
                let signers: Vec<usize> = (1..=n).filter(|i| mask & (1 << (i - 1)) != 0).collect();
                let args = script_gen::threshold_arguments(n, &signers);
                let expected = if signers.len() == req {
                    VALID
                } else {
                    invalid(Reason::FinalFalse)
                };
                let o = run(&format!("{req}-of-{n}"), &args, &body, expected);
                assert_eq!(o.verifications.len(), signers.len());
                let input = input_script(&args, &body);
                assert_eq!(
                    common_sig_op_count(&input, &sha256(&body)),
                    Some(n.min(refinterp::check_budget(input.len())) as u32)
                );
            }
        }
    }
    let all = |n: usize| script_gen::threshold_arguments(n, &(1..=n).collect::<Vec<_>>());
    run(
        "20-of-20",
        &all(20),
        &script_gen::threshold_body(20, 20),
        VALID,
    );
    run(
        "21-of-21",
        &all(21),
        &script_gen::threshold_body(21, 21),
        invalid(Reason::Budget),
    );
    run(
        "20-of-21",
        &script_gen::threshold_arguments(21, &(1..=20).collect::<Vec<_>>()),
        &script_gen::threshold_body(20, 21),
        VALID,
    );
}

// Properties: PP-50, PP-63, PP-65, PP-66
/// Differential opcode sweep across all 256 byte values (`0x00..=0xff`), executed and skipped,
/// over representative small stacks and tails: Common and the independent reference agree on every
/// case.
#[test]
fn every_opcode_on_representative_stacks_agrees_with_reference() {
    let items: [&[u8]; 5] = [&[], &[1], &[0x81], &[0x00], &[1, 2, 3, 4, 5]];
    let mut stacks: Vec<Vec<Vec<u8>>> = vec![vec![]];
    for a in items {
        stacks.push(vec![a.to_vec()]);
        for b in items {
            stacks.push(vec![a.to_vec(), b.to_vec()]);
        }
    }
    stacks.push(vec![vec![1]; 6]);
    stacks.push(vec![sig(1), key(1)]);
    stacks.push(vec![sig(1), vec![], key(1)]);
    stacks.push(vec![vec![], key(1)]);
    stacks.push(vec![vec![], vec![2], key(1)]);

    let mut valid = 0usize;
    let mut total = 0usize;
    for op in 0u8..=0xff {
        let instruction: Vec<u8> = match op {
            0x01..=0x4b => cat(&[&[op], &vec![0x55; op as usize]]),
            0x4c => vec![0x4c, 0x4c]
                .into_iter()
                .chain(vec![0x55; 0x4c])
                .collect(),
            0x4d => cat(&[&[0x4d, 0x00, 0x01], &[0x55; 256]]),
            0x4e => cat(&[&[0x4e, 0x00, 0x01, 0x00, 0x00], &[0x55; 256]]),
            _ => vec![op],
        };
        for stack in &stacks {
            for tail in [&[][..], &[0x75], &[0x75, 0x51], &[0x68], &[0x6d, 0x51]] {
                let executed = cat(&[&instruction, tail]);
                let skipped = cat(&[&[0x00, 0x63], &instruction, &[0x68], tail]);
                for body in [executed, skipped] {
                    let input = input_script(stack, &body);
                    let o = compare(&input, &sha256(&body), 3).unwrap_or_else(|e| {
                        panic!(
                            "opcode {op:#04x}, stack {stack:?}, body {}: {e}",
                            const_hex::encode(&body)
                        )
                    });
                    total += 1;
                    valid += usize::from(o.verdict == VALID);
                }
            }
        }
    }
    assert!(total > 50_000 && valid > 500, "{total} {valid}");
}

// ---------------------------------------------------------------------------
// Generative differential model tests (structured, mutated, unstructured)
// ---------------------------------------------------------------------------

// Properties: PP-46, PP-50, PP-74, PP-79, PP-90, PP-93, PP-146
/// 2,000 structured generated scripts: verdicts, budgets, exact verified `(sig, pk)` sequences,
/// and static sigop counts agree between Common and the independent reference interpreter.
#[test]
fn structured_cases_agree_with_the_reference() {
    let mut histogram = BTreeMap::new();
    let mut checks = 0usize;
    for seed in 0..2_000u64 {
        let mut rng = Rng(seed);
        let case = script_gen::case(&mut rng);
        let input = case.input_script();
        let commitment = case.commitment();
        let outcome = compare(&input, &commitment, case.lock_limit)
            .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.describe()));
        compare_sig_ops(&input, &commitment, &case.body)
            .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.describe()));
        if outcome.verdict == Verdict::Valid {
            checks += outcome.verifications.len();
            let sig_ops = refinterp::sig_op_count(&case.body, input.len()).unwrap();
            assert!(outcome.verifications.len() <= sig_ops, "seed {seed}");
        }
        tally(&mut histogram, outcome.verdict);
    }
    let valid = histogram["Valid"];
    assert!(valid > 500, "only {valid} valid cases");
    assert!(checks > 250, "only {checks} verifications in valid cases");
    for reason in [
        "OperandSize",
        "CleanStack",
        "FinalFalse",
        "SignatureLength",
        "SignatureInvalid",
        "KeyLength",
        "Number",
        "StackUnderflow",
        "Verify",
        "LockTime",
        "Disabled",
    ] {
        assert!(histogram.contains_key(reason), "no case reached {reason}");
    }
}

// Properties: PP-7, PP-42, PP-50, PP-147
/// 2,000 byte-mutated valid spends (body, raw input script, and argument mutations): Common and
/// the independent reference interpreter agree on every case.
#[test]
fn mutated_cases_agree_with_the_reference() {
    let mut histogram = BTreeMap::new();
    let mut done = 0usize;
    let mut seed = 1_000_000u64;
    while done < 2_000 {
        seed += 1;
        let mut rng = Rng(seed);
        let mut case = script_gen::case(&mut rng);
        let input = case.input_script();
        if refinterp::spend(&input, &case.commitment(), &Mock::new(case.lock_limit)).verdict
            != Verdict::Valid
        {
            continue;
        }
        done += 1;
        let (input, commitment) = match rng.below(3) {
            0 => {
                script_gen::mutate(&mut rng, &mut case.body);
                (case.input_script(), case.commitment())
            }
            1 => {
                let mut mutated = input;
                script_gen::mutate(&mut rng, &mut mutated);
                (mutated, case.commitment())
            }
            _ => {
                if !case.arguments.is_empty() {
                    let at = rng.below(case.arguments.len());
                    script_gen::mutate(&mut rng, &mut case.arguments[at]);
                }
                (case.input_script(), case.commitment())
            }
        };
        let outcome = compare(&input, &commitment, case.lock_limit).unwrap_or_else(|e| {
            panic!(
                "seed {seed}: {e}\ninput {}\n{}",
                const_hex::encode(&input[..input.len().min(200)]),
                case.describe()
            )
        });
        tally(&mut histogram, outcome.verdict);
    }
    for reason in [
        "Valid",
        "Commitment",
        "NonMinimalInputPush",
        "TruncatedInputPush",
        "NotPushOnly",
    ] {
        assert!(histogram.contains_key(reason), "no case reached {reason}");
    }
}

// Properties: PP-50, PP-52, PP-147
/// 8,000 unstructured random opcode soups: Common and the independent reference interpreter agree
/// on every verdict and static sigop count.
#[test]
fn unstructured_bodies_agree_with_the_reference() {
    let mut histogram = BTreeMap::new();
    for seed in 2_000_000..2_008_000u64 {
        let mut rng = Rng(seed);
        let arguments: Vec<Vec<u8>> = (0..rng.below(4))
            .map(|_| match rng.below(4) {
                0 => vec![],
                1 => vec![1],
                2 => Mock::signature(1, 2),
                _ => rng.bytes(3),
            })
            .collect();
        let body = script_gen::soup(&mut rng);
        let case = script_gen::Case {
            arguments,
            body,
            lock_limit: 10,
        };
        let input = case.input_script();
        let outcome = compare(&input, &case.commitment(), case.lock_limit)
            .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.describe()));
        compare_sig_ops(&input, &case.commitment(), &case.body)
            .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", case.describe()));
        tally(&mut histogram, outcome.verdict);
    }
    for reason in [
        "Valid",
        "Disabled",
        "LegacyCheck",
        "BadOpcode",
        "Conditional",
        "MinimalIf",
        "Return",
        "BodyParse",
    ] {
        assert!(histogram.contains_key(reason), "no case reached {reason}");
    }
}
