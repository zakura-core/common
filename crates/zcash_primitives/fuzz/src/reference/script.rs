//! The spend rules of ZIP 273 ("Input script", "Spending a PQ output", "Evaluation",
//! "Legacy item size", "Signature checks", "Check budget", "Signature operation count"),
//! written from the specification text and Bitcoin's script semantics, not from the
//! interpreter in `zcash_script`.
//!
//! The only shared code is the Bonsai check itself (`zpq_blake2_160::verify`), which has its
//! own audit and differential fuzzing.

use sha2::{Digest, Sha256};

use crate::planted::{self, Plant};

pub const PUBLIC_KEY_BYTES: usize = 40;
pub const SIGNATURE_BYTES: usize = 7_812;
pub const MAX_INPUT_CHECKS: usize = 20;
pub const MAX_ARGUMENT_BYTES: usize = 7_812;
pub const MAX_INPUT_SCRIPT_BYTES: usize = 174_080;
pub const MAX_BODY_BYTES: usize = 10_000;
pub const MAX_STACK_BYTES: usize = 1_048_576;
pub const MAX_PUSHES: usize = 1_000;
pub const MAX_STACK_ITEMS: usize = 1_000;
pub const MAX_OPS: usize = 201;
pub const MAX_LITERAL_BYTES: usize = 520;
pub const MAX_OPERAND_BYTES: usize = 520;
/// The signing context of every PQ spend ("Signed message").
pub const CONTEXT: &[u8] = b"ZcashT";
/// Commitment personalization ("PQ outputs").
pub const COMMITMENT_PERSONALIZATION: &[u8; 16] = b"ZcashIP273Script";

pub const OP_CHECKPQSIG: u8 = 0xba;
pub const OP_CHECKPQSIGVERIFY: u8 = 0xbb;
pub const OP_CHECKPQSIGADD: u8 = 0xbc;

/// The signing context the reference uses (a planted bug can empty it).
pub fn context() -> &'static [u8] {
    if planted::is(Plant::ContextEmpty) {
        b""
    } else {
        CONTEXT
    }
}

fn max_argument_bytes() -> usize {
    MAX_ARGUMENT_BYTES + usize::from(planted::is(Plant::ArgumentLimitPlusOne))
}

fn max_input_script_bytes() -> usize {
    MAX_INPUT_SCRIPT_BYTES + usize::from(planted::is(Plant::InputLimitPlusOne))
}

fn max_ops() -> usize {
    MAX_OPS + usize::from(planted::is(Plant::OperationLimitPlusOne))
}

/// Why the reference refused a spend. Only for the case dump: the specification fixes
/// which spends are valid, not which rule a validator reports first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    InputTooLong,
    InputNotPushOnly,
    InputPushNotShortest,
    InputTruncated,
    InputNoPushes,
    InputTooManyPushes,
    ArgumentTooLong,
    BodyTooLong,
    UndefinedCoinKind,
    CommitmentMismatch,
    BodyUnparsable,
    BodyLiteralTooLong,
    BodyRefusedOpcode(u8),
    BodyDisabledOpcode(u8),
    TooManyOperations,
    StackItems,
    StackBytes,
    /// An executed opcode failed: the opcode and what went wrong.
    Exec(u8, &'static str),
    UnbalancedConditional,
    FinalStackNotOne(usize),
    FinalFalse,
}

/// The reference's verdict on one PQ input.
#[derive(Clone, Debug)]
pub struct SpendVerdict {
    pub result: Result<(), Reason>,
    /// Checks run with a non-empty signature, each of which verified.
    pub signature_checks: usize,
}

impl SpendVerdict {
    pub fn accepted(&self) -> bool {
        self.result.is_ok()
    }
}

/// What a body's signature checks are checked against.
pub struct SpendContext<'a> {
    pub digest: &'a [u8; 32],
    pub lock_time: u32,
    pub sequence: u32,
}

/// The coin a PQ input spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coin {
    pub value: i64,
    pub format: u8,
    pub scheme: u8,
    pub commitment: [u8; 32],
}

/// `BLAKE2b-256("ZcashIP273Script", body)`.
pub fn commitment(body: &[u8]) -> [u8; 32] {
    blake2b_simd::Params::new()
        .hash_length(32)
        .personal(COMMITMENT_PERSONALIZATION)
        .hash(body)
        .as_bytes()
        .try_into()
        .unwrap()
}

/// "Single-key body": a push of the 40-byte key, then `OP_CHECKPQSIG`.
pub fn single_key_body(public_key: &[u8]) -> Option<Vec<u8>> {
    if public_key.len() != PUBLIC_KEY_BYTES {
        return None;
    }
    let mut body = vec![0x28];
    body.extend_from_slice(public_key);
    body.push(OP_CHECKPQSIG);
    Some(body)
}

/// The shortest push of `data`, as a script must write it.
pub fn shortest_push(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len() + 5);
    match data {
        [] => out.push(0x00),
        [0x81] => out.push(0x4f),
        [n @ 1..=16] => out.push(0x50 + n),
        _ if data.len() <= 75 => out.push(data.len() as u8),
        _ if data.len() <= 0xff => out.extend_from_slice(&[0x4c, data.len() as u8]),
        _ if data.len() <= 0xffff => {
            out.push(0x4d);
            out.extend_from_slice(&(data.len() as u16).to_le_bytes());
        }
        _ => {
            out.push(0x4e);
            out.extend_from_slice(&(data.len() as u32).to_le_bytes());
        }
    }
    if !matches!(data, [] | [0x81] | [1..=16]) {
        out.extend_from_slice(data);
    }
    out
}

/// One opcode of a script: a push (with whether its encoding is the shortest one for what it
/// pushes) or any other opcode byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Push {
        opcode: u8,
        data: Vec<u8>,
        shortest: bool,
    },
    Other(u8),
}

/// Reads one opcode at the start of `script`, returning it and the rest, or `None` if a push
/// runs past the end.
pub fn read_op(script: &[u8]) -> Option<(Op, &[u8])> {
    let (&opcode, rest) = script.split_first()?;
    let (len, rest) = match opcode {
        0x01..=0x4b => (usize::from(opcode), rest),
        0x4c => {
            let (&n, rest) = rest.split_first()?;
            (usize::from(n), rest)
        }
        0x4d => {
            let (n, rest) = rest.split_at_checked(2)?;
            (usize::from(u16::from_le_bytes([n[0], n[1]])), rest)
        }
        0x4e => {
            let (n, rest) = rest.split_at_checked(4)?;
            (u32::from_le_bytes([n[0], n[1], n[2], n[3]]) as usize, rest)
        }
        0x00 => {
            return Some((
                Op::Push {
                    opcode,
                    data: vec![],
                    shortest: true,
                },
                rest,
            ));
        }
        0x4f => {
            return Some((
                Op::Push {
                    opcode,
                    data: vec![0x81],
                    shortest: true,
                },
                rest,
            ));
        }
        0x51..=0x60 => {
            return Some((
                Op::Push {
                    opcode,
                    data: vec![opcode - 0x50],
                    shortest: true,
                },
                rest,
            ));
        }
        _ => return Some((Op::Other(opcode), rest)),
    };
    let (data, rest) = rest.split_at_checked(len)?;
    let shortest = shortest_push(data)[0] == opcode;
    Some((
        Op::Push {
            opcode,
            data: data.to_vec(),
            shortest,
        },
        rest,
    ))
}

/// "Input script": 1 to 1,000 pushes, each the shortest encoding of its item, at most
/// `MaxInputScriptBytes` in all, arguments of at most `MaxArgumentBytes` and a body of at
/// most `MaxBodyBytes`. Returns the arguments, bottom first, and the body.
pub fn parse_input_script(script: &[u8]) -> Result<(Vec<Vec<u8>>, Vec<u8>), Reason> {
    if script.len() > max_input_script_bytes() {
        return Err(Reason::InputTooLong);
    }
    let mut items = Vec::new();
    let mut rest = script;
    while !rest.is_empty() {
        if items.len() == MAX_PUSHES {
            return Err(Reason::InputTooManyPushes);
        }
        let (op, after) = read_op(rest).ok_or(Reason::InputTruncated)?;
        match op {
            // `OP_RESERVED` and every non-push opcode.
            Op::Other(_) => return Err(Reason::InputNotPushOnly),
            Op::Push {
                shortest: false, ..
            } => return Err(Reason::InputPushNotShortest),
            Op::Push { data, .. } => items.push(data),
        }
        rest = after;
    }
    let body = items.pop().ok_or(Reason::InputNoPushes)?;
    if items.iter().any(|a| a.len() > max_argument_bytes()) {
        return Err(Reason::ArgumentTooLong);
    }
    if body.len() > MAX_BODY_BYTES {
        return Err(Reason::BodyTooLong);
    }
    Ok((items, body))
}

/// Opcodes that are invalid anywhere in a PQ body (rule 2 of "Evaluation").
pub fn is_refused(op: u8) -> bool {
    matches!(
        op,
        0xac | 0xad | 0xae | 0xaf // CHECKSIG, CHECKSIGVERIFY, CHECKMULTISIG(VERIFY)
            | 0xa6 | 0xa7 | 0xa9 // RIPEMD160, SHA1, HASH160
            | 0x6e | 0x6f | 0x78 | 0x70 | 0x79 | 0x7d // 2DUP 3DUP OVER 2OVER PICK TUCK
    )
}

/// Opcodes that Zcash's script rules disable, invalid wherever they appear: Bitcoin's
/// disabled splice, bit-logic and arithmetic opcodes, and `OP_CODESEPARATOR`, which Zcash
/// disabled as well.
pub fn is_disabled(op: u8) -> bool {
    matches!(
        op,
        0x7e..=0x81 | 0x83..=0x86 | 0x8d | 0x8e | 0x95..=0x99 | 0xab
    )
}

fn cast_to_bool(item: &[u8]) -> bool {
    for (i, &b) in item.iter().enumerate() {
        if b != 0 {
            // Negative zero is false.
            return !(i == item.len() - 1 && b == 0x80);
        }
    }
    false
}

/// Reads a minimally encoded script number of at most `max_len` bytes.
fn read_num(item: &[u8], max_len: usize) -> Option<i64> {
    if item.len() > max_len {
        return None;
    }
    if let Some(&last) = item.last() {
        if last & 0x7f == 0 && (item.len() == 1 || item[item.len() - 2] & 0x80 == 0) {
            return None;
        }
    }
    let mut value: i64 = 0;
    for (i, &b) in item.iter().enumerate() {
        value |= i64::from(b) << (8 * i);
    }
    if let Some(&last) = item.last() {
        if last & 0x80 != 0 {
            let magnitude = value & !(0x80_i64 << (8 * (item.len() - 1)));
            return Some(-magnitude);
        }
    }
    Some(value)
}

fn write_num(value: i64) -> Vec<u8> {
    if value == 0 {
        return vec![];
    }
    let negative = value < 0;
    let mut abs = value.unsigned_abs();
    let mut out = Vec::new();
    while abs > 0 {
        out.push((abs & 0xff) as u8);
        abs >>= 8;
    }
    if out.last().unwrap() & 0x80 != 0 {
        out.push(if negative { 0x80 } else { 0 });
    } else if negative {
        *out.last_mut().unwrap() |= 0x80;
    }
    out
}

/// The number of PQ checking opcodes in a body, counting unexecuted ones and not bytes
/// inside pushed data, or `None` if the body does not parse.
pub fn checking_opcodes(body: &[u8]) -> Option<usize> {
    let mut count = 0;
    let mut rest = body;
    while !rest.is_empty() {
        let (op, after) = read_op(rest)?;
        if let Op::Other(OP_CHECKPQSIG..=OP_CHECKPQSIGADD) = op {
            count += 1;
        }
        rest = after;
    }
    Some(count)
}

/// "Check budget": `min(floor(L / SignatureBytes), MaxInputChecks)`.
pub fn check_budget(input_script_len: usize) -> usize {
    let budget = (input_script_len / SIGNATURE_BYTES).min(MAX_INPUT_CHECKS);
    budget + usize::from(planted::is(Plant::BudgetPlusOne))
}

/// "Signature operation count" of a PQ input, if its body parses.
pub fn sig_op_count(input_script_len: usize, body: &[u8]) -> Option<usize> {
    Some(checking_opcodes(body)?.min((input_script_len / SIGNATURE_BYTES).min(MAX_INPUT_CHECKS)))
}

/// The checks of a body that fail every spend, whatever its arguments: its length, an
/// opcode that does not parse, a literal over 520 bytes, and a refused or disabled opcode.
pub fn check_body_static(body: &[u8]) -> Result<Vec<Op>, Reason> {
    if body.len() > MAX_BODY_BYTES {
        return Err(Reason::BodyTooLong);
    }
    let mut ops = Vec::new();
    let mut rest = body;
    while !rest.is_empty() {
        let (op, after) = read_op(rest).ok_or(Reason::BodyUnparsable)?;
        match &op {
            Op::Push { data, .. } if data.len() > MAX_LITERAL_BYTES => {
                return Err(Reason::BodyLiteralTooLong);
            }
            Op::Other(b) if is_refused(*b) => return Err(Reason::BodyRefusedOpcode(*b)),
            _ => {}
        }
        ops.push(op);
        rest = after;
    }
    Ok(ops)
}

struct Machine<'a> {
    stack: Vec<Vec<u8>>,
    alt: Vec<Vec<u8>>,
    ctx: &'a SpendContext<'a>,
    budget: usize,
    checks: usize,
}

type Exec<T> = Result<T, &'static str>;

impl Machine<'_> {
    fn pop(&mut self) -> Exec<Vec<u8>> {
        self.stack.pop().ok_or("stack underflow")
    }

    fn top(&self, i: usize) -> Exec<&Vec<u8>> {
        self.stack
            .len()
            .checked_sub(1 + i)
            .map(|j| &self.stack[j])
            .ok_or("stack underflow")
    }

    fn need(&self, n: usize) -> Exec<()> {
        if self.stack.len() < n {
            Err("stack underflow")
        } else {
            Ok(())
        }
    }

    /// Rule 6: the top `n` items an opcode takes are at most 520 bytes each.
    fn bounded(&self, n: usize) -> Exec<()> {
        self.need(n)?;
        if (0..n).any(|i| self.top(i).unwrap().len() > MAX_OPERAND_BYTES) {
            return Err("operand over 520 bytes");
        }
        Ok(())
    }

    fn num(&mut self) -> Exec<i64> {
        let item = self.pop()?;
        read_num(&item, 4).ok_or("bad number")
    }

    fn stack_ok(&self) -> Result<(), Reason> {
        if self.stack.len() + self.alt.len() > MAX_STACK_ITEMS {
            return Err(Reason::StackItems);
        }
        let bytes: usize = self.stack.iter().chain(&self.alt).map(Vec::len).sum();
        if bytes > MAX_STACK_BYTES {
            return Err(Reason::StackBytes);
        }
        Ok(())
    }

    /// "Signature checks": the check every PQ checking opcode starts with.
    fn check(&mut self, sig: &[u8], pk: &[u8]) -> Exec<bool> {
        if sig.is_empty() {
            return if pk.len() == PUBLIC_KEY_BYTES {
                Ok(false)
            } else {
                Err("empty signature with a malformed key")
            };
        }
        if self.checks == self.budget {
            return Err("over the check budget");
        }
        self.checks += 1;
        if pk.len() != PUBLIC_KEY_BYTES {
            return Err("public key length");
        }
        if sig.len() != SIGNATURE_BYTES {
            return Err("signature length");
        }
        if zpq_blake2_160::verify(pk, self.ctx.digest, context(), sig) {
            Ok(true)
        } else {
            Err("signature does not verify")
        }
    }

    fn exec(&mut self, op: u8) -> Exec<()> {
        match op {
            // OP_1NEGATE and OP_1..OP_16 are pushes, handled by the caller.
            0x50 | 0x62 | 0x89 | 0x8a => Err("reserved opcode"),
            0x61 | 0xb0 | 0xb2..=0xb9 => Ok(()), // NOPs
            0x69 => {
                // VERIFY
                self.bounded(1)?;
                if cast_to_bool(&self.pop()?) {
                    Ok(())
                } else {
                    Err("VERIFY false")
                }
            }
            0x6a => Err("RETURN"),
            0x6b => {
                let x = self.pop()?;
                self.alt.push(x);
                Ok(())
            }
            0x6c => {
                let x = self.alt.pop().ok_or("alt stack underflow")?;
                self.stack.push(x);
                Ok(())
            }
            0x6d => {
                // 2DROP
                self.need(2)?;
                self.stack.truncate(self.stack.len() - 2);
                Ok(())
            }
            0x72 => {
                // 2SWAP
                self.bounded(4)?;
                let n = self.stack.len();
                self.stack[n - 4..].rotate_left(2);
                Ok(())
            }
            0x71 => {
                // 2ROT
                self.bounded(6)?;
                let n = self.stack.len();
                self.stack[n - 6..].rotate_left(2);
                Ok(())
            }
            0x73 => {
                // IFDUP
                self.bounded(1)?;
                let top = self.top(0)?.clone();
                if cast_to_bool(&top) {
                    self.stack.push(top);
                }
                Ok(())
            }
            0x74 => {
                // DEPTH
                self.stack.push(write_num(self.stack.len() as i64));
                Ok(())
            }
            0x75 => self.pop().map(drop),
            0x76 => {
                self.bounded(1)?;
                let top = self.top(0)?.clone();
                self.stack.push(top);
                Ok(())
            }
            0x77 => {
                // NIP
                self.need(2)?;
                let n = self.stack.len();
                self.stack.remove(n - 2);
                Ok(())
            }
            0x7a => {
                // ROLL
                self.need(1)?;
                let n = read_num(self.top(0)?, 4).ok_or("bad number")?;
                let depth = self.stack.len() - 1;
                if n < 0 || n as usize >= depth {
                    return Err("ROLL out of range");
                }
                let n = n as usize;
                if n > 0 && (1..=n + 1).any(|i| self.top(i).unwrap().len() > MAX_OPERAND_BYTES) {
                    return Err("operand over 520 bytes");
                }
                self.pop()?;
                let at = self.stack.len() - 1 - n;
                let item = self.stack.remove(at);
                self.stack.push(item);
                Ok(())
            }
            0x7b => {
                // ROT
                self.bounded(3)?;
                let n = self.stack.len();
                self.stack[n - 3..].rotate_left(1);
                Ok(())
            }
            0x7c => {
                // SWAP
                self.bounded(2)?;
                let n = self.stack.len();
                self.stack.swap(n - 1, n - 2);
                Ok(())
            }
            0x82 => {
                // SIZE
                let len = self.top(0)?.len();
                self.stack.push(write_num(len as i64));
                Ok(())
            }
            0x87 | 0x88 => {
                self.bounded(2)?;
                let a = self.pop()?;
                let b = self.pop()?;
                if op == 0x87 {
                    self.stack.push(if a == b { vec![1] } else { vec![] });
                    Ok(())
                } else if a == b {
                    Ok(())
                } else {
                    Err("EQUALVERIFY false")
                }
            }
            0x8b..=0x8c | 0x8f..=0x92 => {
                let a = self.num()?;
                let r = match op {
                    0x8b => a + 1,
                    0x8c => a - 1,
                    0x8f => -a,
                    0x90 => a.abs(),
                    0x91 => i64::from(a == 0),
                    _ => i64::from(a != 0),
                };
                self.stack.push(write_num(r));
                Ok(())
            }
            0x93..=0x94 | 0x9a..=0xa4 => {
                let b = self.num()?;
                let a = self.num()?;
                let r = match op {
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
                    return if r == 1 {
                        Ok(())
                    } else {
                        Err("NUMEQUALVERIFY false")
                    };
                }
                self.stack.push(write_num(r));
                Ok(())
            }
            0xa5 => {
                // WITHIN
                let max = self.num()?;
                let min = self.num()?;
                let x = self.num()?;
                self.stack.push(write_num(i64::from(min <= x && x < max)));
                Ok(())
            }
            0xa8 | 0xaa => {
                self.bounded(1)?;
                let x = self.pop()?;
                let mut h = Sha256::digest(&x).to_vec();
                if op == 0xaa {
                    h = Sha256::digest(&h).to_vec();
                }
                self.stack.push(h);
                Ok(())
            }
            0xb1 => {
                // CHECKLOCKTIMEVERIFY (BIP 65): reads a 5-byte number and leaves it.
                let n = read_num(self.top(0)?, 5).ok_or("bad number")?;
                if n < 0 {
                    return Err("negative lock time");
                }
                let threshold = 500_000_000_i64;
                let lock_time = i64::from(self.ctx.lock_time);
                if (lock_time < threshold) != (n < threshold) {
                    return Err("lock time kind");
                }
                if n > lock_time {
                    return Err("lock time not reached");
                }
                if self.ctx.sequence == u32::MAX {
                    return Err("input is final");
                }
                Ok(())
            }
            OP_CHECKPQSIG | OP_CHECKPQSIGVERIFY => {
                let pk = self.pop()?;
                let sig = self.pop()?;
                let signed = self.check(&sig, &pk)?;
                if op == OP_CHECKPQSIG {
                    self.stack.push(if signed { vec![1] } else { vec![] });
                    Ok(())
                } else if signed {
                    Ok(())
                } else {
                    Err("CHECKPQSIGVERIFY false")
                }
            }
            OP_CHECKPQSIGADD => {
                self.need(3)?;
                let pk = self.pop()?;
                let n = self.num()?;
                let sig = self.pop()?;
                let signed = self.check(&sig, &pk)?;
                self.stack.push(write_num(n + i64::from(signed)));
                Ok(())
            }
            _ => Err("undefined opcode"),
        }
    }
}

/// Runs a body on its arguments under "Evaluation", after the static checks passed.
fn evaluate(
    ops: &[Op],
    arguments: Vec<Vec<u8>>,
    ctx: &SpendContext<'_>,
    budget: usize,
) -> SpendVerdict {
    let mut m = Machine {
        stack: arguments,
        alt: Vec::new(),
        ctx,
        budget,
        checks: 0,
    };
    let result = (|| {
        m.stack_ok()?;
        let mut cond: Vec<bool> = Vec::new();
        let mut op_count = 0;
        for op in ops {
            let executing = cond.iter().all(|&c| c);
            match op {
                Op::Push {
                    opcode,
                    data,
                    shortest,
                } => {
                    if executing {
                        if !shortest {
                            return Err(Reason::Exec(*opcode, "push not shortest"));
                        }
                        m.stack.push(data.clone());
                    }
                }
                Op::Other(b) => {
                    let b = *b;
                    // Every opcode above OP_16 counts, executed or not; OP_RESERVED does not.
                    if b > 0x60 {
                        op_count += 1;
                    }
                    if op_count > max_ops() {
                        return Err(Reason::TooManyOperations);
                    }
                    if is_disabled(b) {
                        return Err(Reason::BodyDisabledOpcode(b));
                    }
                    match b {
                        // VERIF and VERNOTIF fail even in an unexecuted branch.
                        0x65 | 0x66 => return Err(Reason::Exec(b, "VERIF")),
                        0x63 | 0x64 => {
                            let mut value = false;
                            if executing {
                                let item = m.pop().map_err(|e| Reason::Exec(b, e))?;
                                if !planted::is(Plant::LaxMinimalIf)
                                    && !matches!(item[..], [] | [1])
                                {
                                    return Err(Reason::Exec(b, "IF argument not minimal"));
                                }
                                value = cast_to_bool(&item) == (b == 0x63);
                            }
                            cond.push(value);
                        }
                        0x67 => {
                            let last = cond.last_mut().ok_or(Reason::UnbalancedConditional)?;
                            *last = !*last;
                        }
                        0x68 => {
                            cond.pop().ok_or(Reason::UnbalancedConditional)?;
                        }
                        _ if executing => m.exec(b).map_err(|e| Reason::Exec(b, e))?,
                        _ => {}
                    }
                }
            }
            m.stack_ok()?;
        }
        if !cond.is_empty() {
            return Err(Reason::UnbalancedConditional);
        }
        if m.stack.len() != 1 {
            return Err(Reason::FinalStackNotOne(m.stack.len()));
        }
        if !cast_to_bool(&m.stack[0]) {
            return Err(Reason::FinalFalse);
        }
        Ok(())
    })();
    SpendVerdict {
        result,
        signature_checks: m.checks,
    }
}

/// "Spending a PQ output": whether `input_script` spends `coin`.
pub fn verify_spend(input_script: &[u8], coin: &Coin, ctx: &SpendContext<'_>) -> SpendVerdict {
    let fail = |reason| SpendVerdict {
        result: Err(reason),
        signature_checks: 0,
    };
    let (arguments, body) = match parse_input_script(input_script) {
        Ok(parts) => parts,
        Err(reason) => return fail(reason),
    };
    if (coin.format, coin.scheme) != (0, 1) {
        return fail(Reason::UndefinedCoinKind);
    }
    if commitment(&body) != coin.commitment {
        return fail(Reason::CommitmentMismatch);
    }
    let ops = match check_body_static(&body) {
        Ok(ops) => ops,
        Err(reason) => return fail(reason),
    };
    evaluate(&ops, arguments, ctx, check_budget(input_script.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_round_trip() {
        for v in [
            -70000, -129, -128, -127, -1, 0, 1, 16, 127, 128, 255, 256, 32767, 65536,
        ] {
            assert_eq!(read_num(&write_num(v), 4), Some(v), "{v}");
        }
        assert_eq!(read_num(&[0x00], 4), None);
        assert_eq!(read_num(&[0x80], 4), None);
        assert_eq!(read_num(&[0x01, 0x00], 4), None);
        assert_eq!(read_num(&[0x80, 0x00], 4), Some(128));
    }

    #[test]
    fn shortest_pushes_read_back_as_shortest() {
        for len in [0, 1, 2, 75, 76, 255, 256, 7812, 70000] {
            let data = vec![0x42; len];
            let encoded = shortest_push(&data);
            let (op, rest) = read_op(&encoded).unwrap();
            assert!(rest.is_empty());
            assert!(matches!(op, Op::Push { shortest: true, data: d, .. } if d == data));
        }
    }
}
