//! Turns fuzzer bytes into PQ bodies and input scripts.
//!
//! A case starts from a body that some key set can spend (single-key, threshold, branch,
//! lock time, hash lock) or from free-form opcodes, with arguments that name signatures
//! symbolically. The signatures are made once the digest is known, then the script is
//! encoded with a chosen push encoding per item and raw edits on top.

use crate::input::Input;
use crate::keys;
use crate::reference::script::{
    self, MAX_ARGUMENT_BYTES, MAX_BODY_BYTES, MAX_INPUT_SCRIPT_BYTES, MAX_LITERAL_BYTES,
    OP_CHECKPQSIG, OP_CHECKPQSIGADD, OP_CHECKPQSIGVERIFY, SIGNATURE_BYTES,
};

/// What a signature argument holds, resolved once the digest is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigKind {
    /// The key's signature of the input's digest under the signing context.
    Good,
    /// A valid signature by the key of a different, fixed message.
    OtherMessage,
    /// The key's signature of a fixed message under the empty context.
    EmptyContext,
    /// A good signature with one byte changed.
    Flipped(u16),
    /// A good signature one byte short.
    Short,
    /// A good signature with one byte appended.
    Long,
    Empty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    Sig { key: usize, kind: SigKind },
    Bytes(Vec<u8>),
}

/// How one push is encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushEncoding {
    Shortest,
    /// A length-prefixed push with this opcode (a direct push, 0x4c, 0x4d or 0x4e), even if a
    /// shorter one exists. A length that does not fit the opcode falls back to the shortest.
    With(u8),
}

/// A raw edit applied to the encoded input script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Edit {
    Truncate(usize),
    Insert(usize, u8),
    Append(Vec<u8>),
    Overwrite(usize, u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InputSpec {
    pub args: Vec<(Arg, PushEncoding)>,
    pub body_encoding: PushEncoding,
    pub edits: Vec<Edit>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spend {
    pub body: Vec<u8>,
    pub input: InputSpec,
}

pub fn push(data: &[u8], encoding: PushEncoding) -> Vec<u8> {
    let PushEncoding::With(op) = encoding else {
        return script::shortest_push(data);
    };
    let len = data.len();
    let mut out = Vec::with_capacity(len + 5);
    match op {
        0x01..=0x4b if len == usize::from(op) => out.push(op),
        0x4c if len <= 0xff => out.extend_from_slice(&[0x4c, len as u8]),
        0x4d if len <= 0xffff => {
            out.push(0x4d);
            out.extend_from_slice(&(len as u16).to_le_bytes());
        }
        0x4e => {
            out.push(0x4e);
            out.extend_from_slice(&(len as u32).to_le_bytes());
        }
        _ => return script::shortest_push(data),
    }
    out.extend_from_slice(data);
    out
}

fn push_encoding(input: &mut Input<'_>) -> PushEncoding {
    match input.u8() % 16 {
        0 => PushEncoding::With(0x4c),
        1 => PushEncoding::With(0x4d),
        2 => PushEncoding::With(0x4e),
        // A direct push of a one-byte item that OP_1..OP_16 or OP_1NEGATE would push.
        3 => PushEncoding::With(1),
        _ => PushEncoding::Shortest,
    }
}

fn sig_kind(input: &mut Input<'_>) -> SigKind {
    match input.u8() % 16 {
        0 => SigKind::OtherMessage,
        1 => SigKind::EmptyContext,
        2 => SigKind::Flipped(input.u16()),
        3 => SigKind::Short,
        4 => SigKind::Long,
        5 | 6 => SigKind::Empty,
        _ => SigKind::Good,
    }
}

fn pk_push(body: &mut Vec<u8>, key: usize) {
    body.extend_from_slice(&script::shortest_push(&keys::public_key(key)));
}

fn number_push(body: &mut Vec<u8>, n: i64) {
    let data = match n {
        0 => vec![],
        1..=16 => vec![n as u8],
        _ => {
            let mut v = n.to_le_bytes().to_vec();
            while v.len() > 1 && v[v.len() - 1] == 0 && v[v.len() - 2] & 0x80 == 0 {
                v.pop();
            }
            v
        }
    };
    body.extend_from_slice(&script::shortest_push(&data));
}

/// Opcodes a free-form body draws from, weighted toward the ones PQ rules touch.
const OPCODES: &[u8] = &[
    OP_CHECKPQSIG,
    OP_CHECKPQSIGVERIFY,
    OP_CHECKPQSIGADD,
    0x63,
    0x64,
    0x67,
    0x68, // IF NOTIF ELSE ENDIF
    0x69,
    0x6a,
    0x6b,
    0x6c,
    0x6d,
    0x71,
    0x72,
    0x73,
    0x74,
    0x75,
    0x76,
    0x77,
    0x7a,
    0x7b,
    0x7c,
    0x82,
    0x87,
    0x88,
    0x8b,
    0x8c,
    0x91,
    0x93,
    0x94,
    0x9a,
    0x9c,
    0x9d,
    0x9f,
    0xa5,
    0xa8,
    0xaa,
    0xb1,
    0x61,
    0xb0,
    0xb2,
    0xab,
    // Refused anywhere in a PQ body.
    0xac,
    0xad,
    0xae,
    0xaf,
    0xa6,
    0xa7,
    0xa9,
    0x6e,
    0x6f,
    0x70,
    0x78,
    0x79,
    0x7d,
    // Disabled, reserved, VERIF, unknown.
    0x7e,
    0x95,
    0x50,
    0x62,
    0x65,
    0x66,
    0x89,
    0xbd,
    0xff,
    0x51,
    0x52,
    0x00,
    0x4f,
];

/// A body of free-form opcodes and pushes, with the arguments it might want.
fn free_body(input: &mut Input<'_>, args: &mut Vec<(Arg, PushEncoding)>) -> Vec<u8> {
    let mut body = Vec::new();
    let n = input.below(24);
    for _ in 0..n {
        match input.u8() % 12 {
            0 | 1 => pk_push(&mut body, input.below(keys::KEY_COUNT)),
            2 => {
                let len = input.length_near(&[MAX_LITERAL_BYTES, 75, 255, 40]);
                let fill = input.u8();
                let enc = push_encoding(input);
                body.extend_from_slice(&push(&vec![fill; len], enc));
            }
            3 => number_push(&mut body, i64::from(input.u16() as i16)),
            4 => {
                // A run of NOPs toward the operation limit.
                let count = input.length_near(&[201, 200, 180]);
                body.extend(std::iter::repeat_n(0x61, count));
            }
            5 => body.push(input.u8()),
            _ => body.push(OPCODES[input.below(OPCODES.len())]),
        }
    }
    let extra = input.below(4);
    for _ in 0..extra {
        args.push((arg(input), push_encoding(input)));
    }
    body
}

fn arg(input: &mut Input<'_>) -> Arg {
    match input.u8() % 6 {
        0..=2 => Arg::Sig {
            key: input.below(keys::KEY_COUNT),
            kind: sig_kind(input),
        },
        3 => Arg::Bytes(vec![]),
        4 => Arg::Bytes(vec![1]),
        _ => {
            let len =
                input.length_near(&[MAX_ARGUMENT_BYTES, MAX_LITERAL_BYTES, 40, MAX_BODY_BYTES]);
            Arg::Bytes(vec![input.u8(); len])
        }
    }
}

/// Builds a body and its arguments from the fuzzer's bytes.
pub fn spend(input: &mut Input<'_>) -> Spend {
    let mut body = Vec::new();
    let mut args: Vec<(Arg, PushEncoding)> = Vec::new();
    let sig = |input: &mut Input<'_>, key| {
        (
            Arg::Sig {
                key,
                kind: sig_kind(input),
            },
            push_encoding(input),
        )
    };
    match input.u8() % 8 {
        0 | 1 => {
            let key = input.below(keys::KEY_COUNT);
            pk_push(&mut body, key);
            body.push(OP_CHECKPQSIG);
            args.push(sig(input, key));
        }
        2 => {
            // k-of-n: <A> CHECKPQSIG <B> CHECKPQSIGADD ... <k> NUMEQUAL, arguments in
            // reverse key order.
            let n = 1 + input.below(4);
            let k = input.below(n + 2);
            for i in 0..n {
                pk_push(&mut body, i);
                body.push(if i == 0 {
                    OP_CHECKPQSIG
                } else {
                    OP_CHECKPQSIGADD
                });
            }
            number_push(&mut body, k as i64);
            body.push(0x9c);
            for i in (0..n).rev() {
                args.push(sig(input, i));
            }
        }
        3 => {
            // <A> CHECKPQSIGVERIFY <B> CHECKPQSIG
            pk_push(&mut body, 0);
            body.push(OP_CHECKPQSIGVERIFY);
            pk_push(&mut body, 1);
            body.push(OP_CHECKPQSIG);
            args.push(sig(input, 1));
            args.push(sig(input, 0));
        }
        4 => {
            // IF <A> CHECKPQSIG ELSE <B> CHECKPQSIG ENDIF
            body.push(0x63);
            pk_push(&mut body, 2);
            body.push(OP_CHECKPQSIG);
            body.push(0x67);
            pk_push(&mut body, 3);
            body.push(OP_CHECKPQSIG);
            body.push(0x68);
            let branch = input.u8();
            let key = if branch & 1 == 1 { 2 } else { 3 };
            args.push(sig(input, key));
            let selector = match branch >> 1 & 3 {
                0 => vec![],
                1 => vec![1],
                2 => vec![2],
                _ => vec![0],
            };
            args.push((Arg::Bytes(selector), push_encoding(input)));
        }
        5 => {
            // <n> CHECKLOCKTIMEVERIFY DROP <A> CHECKPQSIG
            let n = match input.u8() % 4 {
                0 => i64::from(input.u32() % 500_000_000),
                1 => 500_000_000 + i64::from(input.u32() % 500_000_000),
                2 => i64::from(input.u16()),
                _ => -1,
            };
            number_push(&mut body, n);
            body.extend_from_slice(&[0xb1, 0x75]);
            pk_push(&mut body, 0);
            body.push(OP_CHECKPQSIG);
            args.push(sig(input, 0));
        }
        6 => {
            // SHA256 <h> EQUALVERIFY <A> CHECKPQSIG, with the preimage on top.
            let preimage = vec![input.u8(); input.length_near(&[MAX_LITERAL_BYTES, 32])];
            body.push(0xa8);
            let hash = <sha2::Sha256 as sha2::Digest>::digest(&preimage);
            body.extend_from_slice(&script::shortest_push(&hash));
            body.push(0x88);
            pk_push(&mut body, 1);
            body.push(OP_CHECKPQSIG);
            args.push(sig(input, 1));
            args.push((Arg::Bytes(preimage), push_encoding(input)));
        }
        _ => body = free_body(input, &mut args),
    }

    // Edits to the body and the arguments.
    let edits = input.below(4);
    for _ in 0..edits {
        match input.u8() % 10 {
            0 if !body.is_empty() => {
                let at = input.below(body.len());
                body[at] = OPCODES[input.below(OPCODES.len())];
            }
            1 => {
                let at = input.below(body.len() + 1);
                body.insert(at, OPCODES[input.below(OPCODES.len())]);
            }
            2 if !body.is_empty() => {
                body.remove(input.below(body.len()));
            }
            3 => {
                // Pad the body toward its size limit with a dropped literal.
                let len = input.length_near(&[MAX_LITERAL_BYTES]);
                let mut pad = push(&vec![0x5a; len], PushEncoding::Shortest);
                pad.push(0x75);
                let fill = input
                    .length_near(&[MAX_BODY_BYTES])
                    .saturating_sub(body.len());
                while pad.len() < fill && body.len() + pad.len() <= MAX_BODY_BYTES + 600 {
                    body.extend_from_slice(&pad);
                }
            }
            4 => {
                // Raise the check budget with a large argument on top, which the body first moves
                // to the alternate stack.
                let len = input.length_near(&[MAX_ARGUMENT_BYTES, SIGNATURE_BYTES]);
                args.push((Arg::Bytes(vec![0x33; len]), push_encoding(input)));
                body.insert(0, 0x6b); // TOALTSTACK keeps it out of the way.
            }
            5 => {
                args.push((arg(input), push_encoding(input)));
            }
            6 if !args.is_empty() => {
                args.remove(input.below(args.len()));
            }
            7 if !args.is_empty() => {
                let at = input.below(args.len());
                args[at].1 = push_encoding(input);
            }
            8 => {
                // Fill the input toward its size limit with signature-size arguments
                // moved to the alternate stack.
                let count = input.length_near(&[22, 21, 20]);
                for _ in 0..count.min(30) {
                    args.push((
                        Arg::Bytes(vec![0x44; MAX_ARGUMENT_BYTES]),
                        PushEncoding::Shortest,
                    ));
                    body.insert(0, 0x6b);
                }
            }
            _ => {}
        }
    }
    let body_encoding = push_encoding(input);
    let mut raw = Vec::new();
    if input.one_in(6) {
        let n = 1 + input.below(2);
        for _ in 0..n {
            raw.push(match input.u8() % 5 {
                0 => Edit::Truncate(input.below(8)),
                1 => Edit::Insert(input.u16() as usize, OPCODES[input.below(OPCODES.len())]),
                2 => Edit::Append(vec![input.u8(); input.below(3)]),
                3 => Edit::Overwrite(input.u16() as usize, input.u8()),
                _ => Edit::Append(script::shortest_push(&[input.u8()])),
            });
        }
    }
    Spend {
        body,
        input: InputSpec {
            args,
            body_encoding,
            edits: raw,
        },
    }
}

/// A spend that its key set can satisfy, with every signature good: a single-key body, a
/// threshold with exactly enough signatures, or a `CHECKPQSIGVERIFY` chain.
pub fn valid_spend(input: &mut Input<'_>) -> Spend {
    let mut body = Vec::new();
    let mut args = Vec::new();
    let good = |key| {
        (
            Arg::Sig {
                key,
                kind: SigKind::Good,
            },
            PushEncoding::Shortest,
        )
    };
    match input.u8() % 4 {
        0 | 1 => {
            let key = input.below(keys::KEY_COUNT);
            pk_push(&mut body, key);
            body.push(OP_CHECKPQSIG);
            args.push(good(key));
        }
        2 => {
            let n = 2 + input.below(2);
            let k = 1 + input.below(n);
            let signers: Vec<bool> = (0..n).map(|i| i < k).collect();
            for i in 0..n {
                pk_push(&mut body, i);
                body.push(if i == 0 {
                    OP_CHECKPQSIG
                } else {
                    OP_CHECKPQSIGADD
                });
            }
            number_push(&mut body, k as i64);
            body.push(0x9c);
            for i in (0..n).rev() {
                args.push(if signers[i] {
                    good(i)
                } else {
                    (Arg::Bytes(vec![]), PushEncoding::Shortest)
                });
            }
        }
        _ => {
            // A CHECKPQSIGVERIFY chain, sometimes as long as the check budget allows, or one
            // check longer: a script can hold 21 signatures, but no input more than 20 checks.
            let n = if input.one_in(4) {
                input.length_near(&[script::MAX_INPUT_CHECKS]).clamp(2, 22)
            } else {
                2
            };
            for i in 0..n {
                pk_push(&mut body, i % keys::KEY_COUNT);
                body.push(if i + 1 == n {
                    OP_CHECKPQSIG
                } else {
                    OP_CHECKPQSIGVERIFY
                });
            }
            for i in (0..n).rev() {
                args.push(good(i % keys::KEY_COUNT));
            }
        }
    }
    Spend {
        body,
        input: InputSpec {
            args,
            body_encoding: PushEncoding::Shortest,
            edits: vec![],
        },
    }
}

/// Pads `spend`'s body with `OP_NOP`s so that it counts exactly `target` operations, if it
/// counts fewer and parses.
pub fn fit_operations(spend: &mut Spend, target: usize) {
    let mut rest = spend.body.as_slice();
    let mut count = 0;
    while !rest.is_empty() {
        let Some((op, next)) = script::read_op(rest) else {
            return;
        };
        if let script::Op::Other(b) = op
            && b > 0x60
        {
            count += 1;
        }
        rest = next;
    }
    let pad = target.saturating_sub(count);
    spend.body.splice(0..0, std::iter::repeat_n(0x61, pad));
}

/// Adds an argument of `len` bytes that `spend`'s body first moves to the alternate stack.
pub fn add_argument(spend: &mut Spend, len: usize) {
    spend
        .input
        .args
        .push((Arg::Bytes(vec![0x44; len]), PushEncoding::Shortest));
    spend.body.insert(0, 0x6b);
}

/// The length of the input script `render` writes for `spend`, before its raw edits.
fn rendered_len(spend: &Spend) -> usize {
    let data_len = |arg: &Arg| match arg {
        Arg::Bytes(b) => b.len(),
        Arg::Sig { kind, .. } => match kind {
            SigKind::Empty => 0,
            SigKind::Short => SIGNATURE_BYTES - 1,
            SigKind::Long => SIGNATURE_BYTES + 1,
            _ => SIGNATURE_BYTES,
        },
    };
    let push_len = |n: usize, encoding: PushEncoding| push(&vec![0x44; n], encoding).len();
    spend
        .input
        .args
        .iter()
        .map(|(arg, encoding)| push_len(data_len(arg), *encoding))
        .sum::<usize>()
        + push_len(spend.body.len(), spend.input.body_encoding)
}

/// Grows `spend` to an input script of exactly `target` bytes, if it can, with arguments
/// that its body first moves to the alternate stack. Drops its raw edits.
pub fn fit_to_length(spend: &mut Spend, target: usize) {
    spend.input.edits.clear();
    let filler = |spend: &mut Spend, n: usize| {
        spend
            .input
            .args
            .push((Arg::Bytes(vec![0x44; n]), PushEncoding::Shortest));
        spend.body.insert(0, 0x6b);
    };
    while rendered_len(spend) + MAX_ARGUMENT_BYTES + 8 < target {
        filler(spend, MAX_ARGUMENT_BYTES);
    }
    let gap = target.saturating_sub(rendered_len(spend));
    for n in (0..=gap.min(MAX_ARGUMENT_BYTES)).rev().take(8) {
        let mut candidate = spend.clone();
        filler(&mut candidate, n);
        if rendered_len(&candidate) == target {
            *spend = candidate;
            return;
        }
    }
}

/// The fixed message that `SigKind::OtherMessage` and `SigKind::EmptyContext` sign.
pub fn other_message() -> [u8; 32] {
    keys::derive(b"other message")[..32].try_into().unwrap()
}

/// Encodes an input script for `spend`, signing `digest` for its good signatures.
/// `context` is the signing context the harness signs under (the reference's).
pub fn render(spend: &Spend, digest: &[u8; 32], context: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for (arg, encoding) in &spend.input.args {
        let data = match arg {
            Arg::Bytes(b) => b.clone(),
            Arg::Sig { key, kind } => match kind {
                SigKind::Empty => vec![],
                SigKind::OtherMessage => keys::sign(*key, &other_message(), context),
                SigKind::EmptyContext => keys::sign(*key, &other_message(), b""),
                _ => {
                    let mut sig = keys::sign(*key, digest, context);
                    match kind {
                        SigKind::Flipped(at) => {
                            let at = usize::from(*at) % sig.len();
                            sig[at] ^= 1;
                        }
                        SigKind::Short => {
                            sig.pop();
                        }
                        SigKind::Long => sig.push(0),
                        _ => {}
                    }
                    sig
                }
            },
        };
        out.extend_from_slice(&push(&data, *encoding));
    }
    out.extend_from_slice(&push(&spend.body, spend.input.body_encoding));
    for edit in &spend.input.edits {
        match edit {
            Edit::Truncate(n) => out.truncate(out.len().saturating_sub(*n)),
            Edit::Insert(at, b) => {
                let at = at % (out.len() + 1);
                out.insert(at, *b);
            }
            Edit::Append(bytes) => out.extend_from_slice(bytes),
            Edit::Overwrite(at, b) => {
                if !out.is_empty() {
                    let at = at % out.len();
                    out[at] = *b;
                }
            }
        }
    }
    debug_assert!(out.len() < MAX_INPUT_SCRIPT_BYTES * 2);
    out
}

/// The signatures `render` makes for `spend` under a digest it has not seen before.
pub fn good_signers(spend: &Spend) -> Vec<usize> {
    spend
        .input
        .args
        .iter()
        .filter_map(|(arg, _)| match arg {
            Arg::Sig { key, kind }
                if !matches!(
                    kind,
                    SigKind::Empty | SigKind::OtherMessage | SigKind::EmptyContext
                ) =>
            {
                Some(*key)
            }
            _ => None,
        })
        .collect()
}
