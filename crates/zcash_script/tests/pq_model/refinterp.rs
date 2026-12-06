//! Independent reference interpreter for post-quantum transparent output spends,
//! written directly from zcash/zips#1518 and the base transparent script rules.
//!
//! This module shares no code with the interpreter under test (verified by the
//! import-guard test in `pq_model.rs`). It takes a serialized input script and
//! the 32-byte commitment of the spent coin, and returns a verdict together with
//! the exact sequence of signature checks it performed.

use sha2::Digest as _;

pub const PUBLIC_KEY_BYTES: usize = 40;
pub const SIGNATURE_BYTES: usize = 7_812;
pub const MAX_INPUT_CHECKS: usize = 20;
pub const MAX_ARGUMENT_BYTES: usize = 7_813;
/// Tightened 170 KiB cap (Common #822, matching `zcash/zips#1518` HEAD).
pub const MAX_INPUT_SCRIPT_BYTES: usize = 174_080;
pub const MAX_BODY_BYTES: usize = 10_000;
pub const MAX_STACK_BYTES: usize = 1_048_576;
pub const MAX_PUSHES: usize = 1_000;
pub const MAX_BODY_PUSH: usize = 520;
pub const MAX_STACK_ITEMS: usize = 1_000;
pub const MAX_OPERATIONS: usize = 201;

pub const OP_CHECKPQSIG: u8 = 0xba;
pub const OP_CHECKPQSIGVERIFY: u8 = 0xbb;
pub const OP_CHECKPQSIGADD: u8 = 0xbc;

/// Why a spend is invalid. The specification fixes the verdict, not the reason:
/// a spend that breaks two rules may report either.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    InputScriptSize,
    NotPushOnly,
    NonMinimalInputPush,
    TruncatedInputPush,
    NoPush,
    TooManyPushes,
    ArgumentSize,
    BodySize,
    Commitment,
    BodyParse,
    BodyPushSize,
    OpCount,
    Disabled,
    LegacyCheck,
    BadOpcode,
    NonMinimalBodyPush,
    Number,
    MinimalIf,
    Conditional,
    StackUnderflow,
    Verify,
    Return,
    StackItems,
    StackBytes,
    LockTime,
    KeyLength,
    Budget,
    HashType,
    SignatureLength,
    SignatureInvalid,
    CleanStack,
    FinalFalse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Valid,
    Invalid(Reason),
}

/// One evaluated check with a non-empty signature that reached the verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verification {
    pub signature: Vec<u8>,
    pub public_key: Vec<u8>,
}

/// Transaction-supplied verification and lock-time callbacks.
pub trait Oracle {
    /// Whether `signature` (7,812 bytes, hash type removed) verifies under `public_key` (40 bytes).
    fn verify(&self, signature: &[u8], public_key: &[u8]) -> bool;
    /// Whether the transaction satisfies `OP_CHECKLOCKTIMEVERIFY` with operand `n >= 0`.
    fn lock_time(&self, n: i64) -> bool;
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub verdict: Verdict,
    /// Non-empty signatures verified, in evaluation order.
    pub verifications: Vec<Verification>,
    /// Checks with a non-empty signature charged to the budget.
    pub charged: usize,
    /// Check budget of the input script.
    pub budget: usize,
}

// ---------------------------------------------------------------------------
// Pushes
// ---------------------------------------------------------------------------

struct Push<'a> {
    opcode: u8,
    item: std::borrow::Cow<'a, [u8]>,
}

enum Decoded<'a> {
    Push(Push<'a>, &'a [u8]),
    Other(u8, &'a [u8]),
    Truncated,
}

fn decode(script: &[u8]) -> Decoded<'_> {
    let (&op, rest) = script.split_first().expect("non-empty script");
    match op {
        0x00 => Decoded::Push(
            Push {
                opcode: op,
                item: (&[][..]).into(),
            },
            rest,
        ),
        0x01..=0x4b => {
            let n = usize::from(op);
            if rest.len() < n {
                return Decoded::Truncated;
            }
            Decoded::Push(
                Push {
                    opcode: op,
                    item: (&rest[..n]).into(),
                },
                &rest[n..],
            )
        }
        0x4c..=0x4e => {
            let width = match op {
                0x4c => 1,
                0x4d => 2,
                _ => 4,
            };
            if rest.len() < width {
                return Decoded::Truncated;
            }
            let mut le = [0u8; 8];
            le[..width].copy_from_slice(&rest[..width]);
            let n = u64::from_le_bytes(le) as usize;
            let rest = &rest[width..];
            if rest.len() < n {
                return Decoded::Truncated;
            }
            Decoded::Push(
                Push {
                    opcode: op,
                    item: (&rest[..n]).into(),
                },
                &rest[n..],
            )
        }
        0x4f => Decoded::Push(
            Push {
                opcode: op,
                item: vec![0x81].into(),
            },
            rest,
        ),
        0x51..=0x60 => Decoded::Push(
            Push {
                opcode: op,
                item: vec![op - 0x50].into(),
            },
            rest,
        ),
        _ => Decoded::Other(op, rest),
    }
}

fn is_shortest(push: &Push<'_>) -> bool {
    let item = &push.item;
    let shortest_opcode = match item.len() {
        0 => 0x00,
        1 if (1..=16).contains(&item[0]) => 0x50 + item[0],
        1 if item[0] == 0x81 => 0x4f,
        n @ 1..=75 => n as u8,
        76..=255 => 0x4c,
        256..=65_535 => 0x4d,
        _ => 0x4e,
    };
    push.opcode == shortest_opcode
}

// ---------------------------------------------------------------------------
// Numbers and truth
// ---------------------------------------------------------------------------

fn read_number(item: &[u8], max_bytes: usize) -> Result<i64, Reason> {
    if item.len() > max_bytes {
        return Err(Reason::Number);
    }
    if let Some(&last) = item.last()
        && last & 0x7f == 0
        && (item.len() == 1 || item[item.len() - 2] & 0x80 == 0)
    {
        return Err(Reason::Number);
    }
    let mut magnitude: i64 = 0;
    for (i, &b) in item.iter().enumerate() {
        let b = if i == item.len() - 1 { b & 0x7f } else { b };
        magnitude |= i64::from(b) << (8 * i);
    }
    let negative = item.last().is_some_and(|b| b & 0x80 != 0);
    Ok(if negative { -magnitude } else { magnitude })
}

fn write_number(n: i64) -> Vec<u8> {
    if n == 0 {
        return vec![];
    }
    let mut magnitude = n.unsigned_abs();
    let mut out = Vec::new();
    while magnitude > 0 {
        out.push((magnitude & 0xff) as u8);
        magnitude >>= 8;
    }
    if out.last().unwrap() & 0x80 != 0 {
        out.push(if n < 0 { 0x80 } else { 0x00 });
    } else if n < 0 {
        *out.last_mut().unwrap() |= 0x80;
    }
    out
}

pub fn is_true(item: &[u8]) -> bool {
    match item.split_last() {
        None => false,
        Some((&last, rest)) => rest.iter().any(|&b| b != 0) || (last != 0 && last != 0x80),
    }
}

fn boolean(b: bool) -> Vec<u8> {
    if b { vec![1] } else { vec![] }
}

// ---------------------------------------------------------------------------
// Spend evaluation
// ---------------------------------------------------------------------------

pub fn check_budget(input_script_len: usize) -> usize {
    (input_script_len / SIGNATURE_BYTES).min(MAX_INPUT_CHECKS)
}

pub fn count_pq_opcodes(mut body: &[u8]) -> Option<usize> {
    let mut count = 0;
    while !body.is_empty() {
        match decode(body) {
            Decoded::Truncated => return None,
            Decoded::Push(_, rest) => body = rest,
            Decoded::Other(op, rest) => {
                if (OP_CHECKPQSIG..=OP_CHECKPQSIGADD).contains(&op) {
                    count += 1;
                }
                body = rest;
            }
        }
    }
    Some(count)
}

pub fn sig_op_count(body: &[u8], input_script_len: usize) -> Option<usize> {
    count_pq_opcodes(body).map(|n| n.min(check_budget(input_script_len)))
}

pub fn split_input_script(input_script: &[u8]) -> Result<(Vec<Vec<u8>>, Vec<u8>), Reason> {
    if input_script.len() > MAX_INPUT_SCRIPT_BYTES {
        return Err(Reason::InputScriptSize);
    }
    let mut items: Vec<Vec<u8>> = Vec::new();
    let mut rest = input_script;
    while !rest.is_empty() {
        match decode(rest) {
            Decoded::Truncated => return Err(Reason::TruncatedInputPush),
            Decoded::Other(..) => return Err(Reason::NotPushOnly),
            Decoded::Push(push, after) => {
                if !is_shortest(&push) {
                    return Err(Reason::NonMinimalInputPush);
                }
                items.push(push.item.into_owned());
                rest = after;
            }
        }
    }
    if items.len() > MAX_PUSHES {
        return Err(Reason::TooManyPushes);
    }
    let body = items.pop().ok_or(Reason::NoPush)?;
    if items.iter().any(|a| a.len() > MAX_ARGUMENT_BYTES) {
        return Err(Reason::ArgumentSize);
    }
    if body.len() > MAX_BODY_BYTES {
        return Err(Reason::BodySize);
    }
    Ok((items, body))
}

pub fn spend(input_script: &[u8], commitment: &[u8; 32], oracle: &dyn Oracle) -> Outcome {
    let budget = check_budget(input_script.len());
    let mut machine = Machine {
        oracle,
        budget,
        charged: 0,
        verifications: Vec::new(),
    };
    let verdict = match machine.spend(input_script, commitment) {
        Ok(()) => Verdict::Valid,
        Err(reason) => Verdict::Invalid(reason),
    };
    Outcome {
        verdict,
        verifications: machine.verifications,
        charged: machine.charged,
        budget,
    }
}

#[derive(Clone, Debug)]
pub struct State {
    pub stack: Vec<Vec<u8>>,
    pub alt: Vec<Vec<u8>>,
    pub open_conditionals: usize,
    pub executing: bool,
}

pub fn run_prefix(
    arguments: &[Vec<u8>],
    body: &[u8],
    budget: usize,
    oracle: &dyn Oracle,
) -> Result<State, Reason> {
    Machine {
        oracle,
        budget,
        charged: 0,
        verifications: Vec::new(),
    }
    .run(arguments.to_vec(), body)
}

struct Machine<'a> {
    oracle: &'a dyn Oracle,
    budget: usize,
    charged: usize,
    verifications: Vec<Verification>,
}

fn pop(stack: &mut Vec<Vec<u8>>) -> Result<Vec<u8>, Reason> {
    stack.pop().ok_or(Reason::StackUnderflow)
}

fn need(stack: &[Vec<u8>], n: usize) -> Result<(), Reason> {
    if stack.len() < n {
        Err(Reason::StackUnderflow)
    } else {
        Ok(())
    }
}

fn is_disabled(op: u8) -> bool {
    matches!(
        op,
        0x7e | 0x7f
            | 0x80
            | 0x81
            | 0x83
            | 0x84
            | 0x85
            | 0x86
            | 0x8d
            | 0x8e
            | 0x95
            | 0x96
            | 0x97
            | 0x98
            | 0x99
            | 0xab
    )
}

impl Machine<'_> {
    fn spend(&mut self, input_script: &[u8], commitment: &[u8; 32]) -> Result<(), Reason> {
        let (arguments, body) = split_input_script(input_script)?;
        let hash: [u8; 32] = sha2::Sha256::digest(&body).into();
        if &hash != commitment {
            return Err(Reason::Commitment);
        }
        let state = self.run(arguments, &body)?;
        if state.open_conditionals != 0 {
            return Err(Reason::Conditional);
        }
        let stack = state.stack;
        if stack.len() != 1 {
            return Err(Reason::CleanStack);
        }
        if !is_true(&stack[0]) {
            return Err(Reason::FinalFalse);
        }
        Ok(())
    }

    fn check(&mut self, sig: &[u8], pk: &[u8]) -> Result<bool, Reason> {
        if sig.is_empty() {
            return if pk.len() == PUBLIC_KEY_BYTES {
                Ok(false)
            } else {
                Err(Reason::KeyLength)
            };
        }
        if self.charged == self.budget {
            return Err(Reason::Budget);
        }
        self.charged += 1;
        let (&hash_type, signature) = sig.split_last().expect("not empty");
        if hash_type != 0x01 {
            return Err(Reason::HashType);
        }
        if pk.len() != PUBLIC_KEY_BYTES {
            return Err(Reason::KeyLength);
        }
        if signature.len() != SIGNATURE_BYTES {
            return Err(Reason::SignatureLength);
        }
        self.verifications.push(Verification {
            signature: signature.to_vec(),
            public_key: pk.to_vec(),
        });
        if self.oracle.verify(signature, pk) {
            Ok(true)
        } else {
            Err(Reason::SignatureInvalid)
        }
    }

    fn run(&mut self, arguments: Vec<Vec<u8>>, body: &[u8]) -> Result<State, Reason> {
        let mut stack = arguments;
        let mut alt: Vec<Vec<u8>> = Vec::new();
        let mut conditions: Vec<bool> = Vec::new();
        let mut operations = 0usize;

        let limits = |stack: &[Vec<u8>], alt: &[Vec<u8>]| -> Result<(), Reason> {
            if stack.len() + alt.len() > MAX_STACK_ITEMS {
                return Err(Reason::StackItems);
            }
            let bytes: usize = stack.iter().chain(alt).map(Vec::len).sum();
            if bytes > MAX_STACK_BYTES {
                return Err(Reason::StackBytes);
            }
            Ok(())
        };
        limits(&stack, &alt)?;

        let mut rest = body;
        while !rest.is_empty() {
            let executing = conditions.iter().all(|&c| c);
            match decode(rest) {
                Decoded::Truncated => return Err(Reason::BodyParse),
                Decoded::Push(push, after) => {
                    rest = after;
                    if push.item.len() > MAX_BODY_PUSH {
                        return Err(Reason::BodyPushSize);
                    }
                    if executing {
                        if !is_shortest(&push) {
                            return Err(Reason::NonMinimalBodyPush);
                        }
                        stack.push(push.item.into_owned());
                    }
                }
                Decoded::Other(op, after) => {
                    rest = after;
                    if op > 0x60 {
                        operations += 1;
                        if operations > MAX_OPERATIONS {
                            return Err(Reason::OpCount);
                        }
                    }
                    if is_disabled(op) {
                        return Err(Reason::Disabled);
                    }
                    if matches!(op, 0xac..=0xaf) {
                        return Err(Reason::LegacyCheck);
                    }
                    if matches!(op, 0x65 | 0x66) {
                        return Err(Reason::BadOpcode);
                    }
                    self.step(op, executing, &mut stack, &mut alt, &mut conditions)?;
                }
            }
            limits(&stack, &alt)?;
        }
        Ok(State {
            executing: conditions.iter().all(|&c| c),
            open_conditionals: conditions.len(),
            stack,
            alt,
        })
    }

    fn step(
        &mut self,
        op: u8,
        executing: bool,
        stack: &mut Vec<Vec<u8>>,
        alt: &mut Vec<Vec<u8>>,
        conditions: &mut Vec<bool>,
    ) -> Result<(), Reason> {
        match op {
            0x63 | 0x64 => {
                let mut value = false;
                if executing {
                    let item = stack.pop().ok_or(Reason::Conditional)?;
                    value = match item.as_slice() {
                        [] => false,
                        [0x01] => true,
                        _ => return Err(Reason::MinimalIf),
                    };
                    if op == 0x64 {
                        value = !value;
                    }
                }
                conditions.push(value);
                return Ok(());
            }
            0x67 => {
                let top = conditions.last_mut().ok_or(Reason::Conditional)?;
                *top = !*top;
                return Ok(());
            }
            0x68 => {
                conditions.pop().ok_or(Reason::Conditional)?;
                return Ok(());
            }
            _ => {}
        }
        if !executing {
            return Ok(());
        }
        let number = |item: &[u8]| read_number(item, 4);
        match op {
            0x61 | 0xb0 | 0xb2..=0xb9 => {}
            0x69 => {
                need(stack, 1)?;
                if !is_true(stack.last().unwrap()) {
                    return Err(Reason::Verify);
                }
                stack.pop();
            }
            0x6a => return Err(Reason::Return),
            0x6b => alt.push(pop(stack)?),
            0x6c => stack.push(alt.pop().ok_or(Reason::StackUnderflow)?),
            0x6d => {
                need(stack, 2)?;
                stack.truncate(stack.len() - 2);
            }
            0x6e => {
                need(stack, 2)?;
                let n = stack.len();
                stack.extend_from_within(n - 2..);
            }
            0x6f => {
                need(stack, 3)?;
                let n = stack.len();
                stack.extend_from_within(n - 3..);
            }
            0x70 => {
                need(stack, 4)?;
                let n = stack.len();
                stack.extend_from_within(n - 4..n - 2);
            }
            0x71 => {
                need(stack, 6)?;
                let n = stack.len();
                let moved: Vec<_> = stack.drain(n - 6..n - 4).collect();
                stack.extend(moved);
            }
            0x72 => {
                need(stack, 4)?;
                let n = stack.len();
                stack.swap(n - 4, n - 2);
                stack.swap(n - 3, n - 1);
            }
            0x73 => {
                need(stack, 1)?;
                if is_true(stack.last().unwrap()) {
                    stack.push(stack.last().unwrap().clone());
                }
            }
            0x74 => stack.push(write_number(stack.len() as i64)),
            0x75 => {
                pop(stack)?;
            }
            0x76 => {
                need(stack, 1)?;
                stack.push(stack.last().unwrap().clone());
            }
            0x77 => {
                need(stack, 2)?;
                let n = stack.len();
                stack.remove(n - 2);
            }
            0x78 => {
                need(stack, 2)?;
                stack.push(stack[stack.len() - 2].clone());
            }
            0x79 | 0x7a => {
                need(stack, 2)?;
                let n = number(stack.last().unwrap())?;
                stack.pop();
                if n < 0 || n as usize >= stack.len() {
                    return Err(Reason::StackUnderflow);
                }
                let at = stack.len() - 1 - n as usize;
                let item = if op == 0x79 {
                    stack[at].clone()
                } else {
                    stack.remove(at)
                };
                stack.push(item);
            }
            0x7b => {
                need(stack, 3)?;
                let n = stack.len();
                let item = stack.remove(n - 3);
                stack.push(item);
            }
            0x7c => {
                need(stack, 2)?;
                let n = stack.len();
                stack.swap(n - 2, n - 1);
            }
            0x7d => {
                need(stack, 2)?;
                let n = stack.len();
                let top = stack[n - 1].clone();
                stack.insert(n - 2, top);
            }
            0x82 => {
                need(stack, 1)?;
                stack.push(write_number(stack.last().unwrap().len() as i64));
            }
            0x87 | 0x88 => {
                need(stack, 2)?;
                let b = pop(stack)?;
                let a = pop(stack)?;
                if op == 0x87 {
                    stack.push(boolean(a == b));
                } else if a != b {
                    return Err(Reason::Verify);
                }
            }
            0x8b | 0x8c | 0x8f | 0x90 | 0x91 | 0x92 => {
                need(stack, 1)?;
                let n = number(stack.last().unwrap())?;
                stack.pop();
                let result = match op {
                    0x8b => n + 1,
                    0x8c => n - 1,
                    0x8f => -n,
                    0x90 => n.abs(),
                    0x91 => i64::from(n == 0),
                    _ => i64::from(n != 0),
                };
                stack.push(write_number(result));
            }
            0x93 | 0x94 | 0x9a..=0xa4 => {
                need(stack, 2)?;
                let a = number(&stack[stack.len() - 2])?;
                let b = number(&stack[stack.len() - 1])?;
                stack.truncate(stack.len() - 2);
                let result = match op {
                    0x93 => a + b,
                    0x94 => a - b,
                    0x9a => i64::from(a != 0 && b != 0),
                    0x9b => i64::from(a != 0 || b != 0),
                    0x9c | 0x9d => i64::from(a == b),
                    0x9e => i64::from(a != b),
                    0x9f => i64::from(a < b),
                    0xa0 => i64::from(a > b),
                    0xa1 => i64::from(a <= b),
                    0xa2 => i64::from(a >= b),
                    0xa3 => a.min(b),
                    _ => a.max(b),
                };
                if op == 0x9d {
                    if result == 0 {
                        return Err(Reason::Verify);
                    }
                } else {
                    stack.push(write_number(result));
                }
            }
            0xa5 => {
                need(stack, 3)?;
                let x = number(&stack[stack.len() - 3])?;
                let min = number(&stack[stack.len() - 2])?;
                let max = number(&stack[stack.len() - 1])?;
                stack.truncate(stack.len() - 3);
                stack.push(boolean(min <= x && x < max));
            }
            0xa6..=0xaa => {
                let item = pop(stack)?;
                let sha256 = |d: &[u8]| -> Vec<u8> { sha2::Sha256::digest(d).to_vec() };
                let ripemd = |d: &[u8]| -> Vec<u8> { ripemd::Ripemd160::digest(d).to_vec() };
                stack.push(match op {
                    0xa6 => ripemd(&item),
                    0xa7 => sha1::Sha1::digest(&item).to_vec(),
                    0xa8 => sha256(&item),
                    0xa9 => ripemd(&sha256(&item)),
                    _ => sha256(&sha256(&item)),
                });
            }
            0xb1 => {
                need(stack, 1)?;
                let n = read_number(stack.last().unwrap(), 5)?;
                if n < 0 || !self.oracle.lock_time(n) {
                    return Err(Reason::LockTime);
                }
            }
            OP_CHECKPQSIG | OP_CHECKPQSIGVERIFY => {
                need(stack, 2)?;
                let pk = pop(stack)?;
                let sig = pop(stack)?;
                let result = self.check(&sig, &pk)?;
                if op == OP_CHECKPQSIG {
                    stack.push(boolean(result));
                } else if !result {
                    return Err(Reason::Verify);
                }
            }
            OP_CHECKPQSIGADD => {
                need(stack, 3)?;
                let pk = pop(stack)?;
                let n_raw = pop(stack)?;
                let sig = pop(stack)?;
                let n = read_number(&n_raw, 4)?;
                let result = self.check(&sig, &pk)?;
                stack.push(write_number(n + i64::from(result)));
            }
            _ => return Err(Reason::BadOpcode),
        }
        Ok(())
    }
}
