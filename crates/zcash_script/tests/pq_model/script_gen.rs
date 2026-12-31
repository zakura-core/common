//! Generators of input-script arguments and bodies for the reference-interpreter model test.

use super::{
    Mock, Rng, input_script,
    refinterp::{self, SIGNATURE_BYTES, State},
    sha256, shortest_push,
};

#[derive(Clone, Debug)]
pub struct Case {
    pub arguments: Vec<Vec<u8>>,
    pub body: Vec<u8>,
    pub lock_limit: i64,
}

impl Case {
    pub fn input_script(&self) -> Vec<u8> {
        input_script(&self.arguments, &self.body)
    }

    pub fn commitment(&self) -> [u8; 32] {
        sha256(&self.body)
    }

    pub fn describe(&self) -> String {
        let args: Vec<String> = self
            .arguments
            .iter()
            .map(|a| {
                if a.len() > 40 {
                    format!(
                        "[{} bytes, first {:02x}, last {:02x}]",
                        a.len(),
                        a[0],
                        a[a.len() - 1]
                    )
                } else {
                    const_hex::encode(a)
                }
            })
            .collect();
        format!(
            "lock_limit {}\narguments: {}\nbody: {}",
            self.lock_limit,
            args.join(" "),
            const_hex::encode(&self.body)
        )
    }
}

fn number(rng: &mut Rng) -> i64 {
    match rng.below(10) {
        0..=4 => rng.below(20) as i64 - 3,
        5 => 0x7f + rng.below(3) as i64 - 1,
        6 => 0x7fff + rng.below(3) as i64 - 1,
        7 => 0x7fff_ffff - rng.below(2) as i64,
        8 => -(0x7fff_ffff - rng.below(2) as i64),
        _ => (rng.next_u64() as i32) as i64,
    }
}

fn encode_number(n: i64) -> Vec<u8> {
    if n == 0 {
        return vec![];
    }
    let mut m = n.unsigned_abs();
    let mut out = Vec::new();
    while m > 0 {
        out.push(m as u8);
        m >>= 8;
    }
    if out.last().unwrap() & 0x80 != 0 {
        out.push(if n < 0 { 0x80 } else { 0 });
    } else if n < 0 {
        *out.last_mut().unwrap() |= 0x80;
    }
    out
}

pub fn arguments(rng: &mut Rng) -> Vec<Vec<u8>> {
    let n = match rng.below(10) {
        0 => 0,
        1..=6 => rng.range(1, 4),
        7..=8 => rng.range(5, 9),
        _ => rng.range(10, 24),
    };
    (0..n)
        .map(|_| match rng.below(20) {
            0..=8 => Mock::signature(rng.range(1, 4) as u8, rng.next_u64() as u8),
            9..=11 => vec![],
            12..=13 => vec![1],
            14 => match rng.below(5) {
                0 => vec![0x80],
                1 => vec![0x00, 0x80],
                2 => [encode_number(rng.range(1, 100) as i64), vec![0x00]].concat(),
                _ => encode_number(number(rng)),
            },
            15 => {
                let n = rng.range(1, 80);
                rng.bytes(n)
            }
            16 => {
                let mut s = Mock::signature(rng.range(1, 4) as u8, 7);
                match rng.below(4) {
                    // The last byte is signature data, so the signature still verifies.
                    0 => *s.last_mut().unwrap() = *rng.pick(&[0x00, 0x02, 0x03, 0x81, 0x41]),
                    1 => {
                        s.remove(1);
                    }
                    2 if rng.chance(30) => s.insert(1, 0),
                    _ => s[0] = 9,
                }
                s
            }
            17 => vec![0x55; SIGNATURE_BYTES - 3],
            18 => vec![1; rng.range(500, 600)],
            _ => vec![rng.next_u64() as u8; rng.range(7_800, 7_812)],
        })
        .collect()
}

const STACK_OPS: &[u8] = &[
    0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x7b, 0x7c,
    0x7d, 0x82,
];
const UNARY: &[u8] = &[0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92];
const BINARY: &[u8] = &[
    0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4,
];
const HASHES: &[u8] = &[0xa6, 0xa7, 0xa8, 0xa9, 0xaa];
const HOSTILE: &[u8] = &[
    0x50, 0x62, 0x65, 0x66, 0x6a, 0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x85, 0x86, 0x89, 0x8a, 0x8d,
    0x8e, 0x95, 0x96, 0x97, 0x98, 0x99, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xbd, 0xbe, 0xc0, 0xfe, 0xff,
];

/// An empty item, a signature, or a signature one byte short. The short one lets a
/// generated body reach the signature length rule.
fn looks_like_signature(item: &[u8]) -> bool {
    item.is_empty() || item.len() >= SIGNATURE_BYTES - 1
}

fn fragment(rng: &mut Rng, state: &State, lock_limit: i64) -> Vec<u8> {
    let top = state.stack.last();
    let second = state.stack.len().checked_sub(2).map(|i| &state.stack[i]);
    if let Some(sig) = top.filter(|t| looks_like_signature(t))
        && rng.chance(70)
    {
        let id = if sig.is_empty() || rng.chance(12) {
            rng.range(1, 4) as u8
        } else {
            sig[0]
        };
        let key = if rng.chance(3) {
            vec![id; *rng.pick(&[39, 41, 0, 1])]
        } else {
            Mock::key(id)
        };
        return match rng.below(10) {
            0..=3 => [shortest_push(&key), vec![0xba]].concat(),
            4..=5 => [shortest_push(&key), vec![0xbb]].concat(),
            _ => {
                let n = encode_number(rng.below(4) as i64);
                [shortest_push(&n), shortest_push(&key), vec![0xbc]].concat()
            }
        };
    }
    if second.is_some_and(|s| looks_like_signature(s))
        && top.is_some_and(|t| t.len() <= 4)
        && rng.chance(70)
    {
        let sig = second.unwrap();
        let id = if sig.is_empty() {
            rng.range(1, 4) as u8
        } else {
            sig[0]
        };
        return [shortest_push(&Mock::key(id)), vec![0xbc]].concat();
    }
    match rng.below(40) {
        0..=5 => shortest_push(&encode_number(rng.below(18) as i64 - 1)),
        6..=7 => shortest_push(&encode_number(number(rng))),
        8 => {
            let n = *rng.pick(&[1, 2, 20, 32, 75, 76, 255, 256, 519, 520]);
            shortest_push(&rng.bytes(n))
        }
        9..=13 => vec![*rng.pick(STACK_OPS)],
        14..=15 => vec![*rng.pick(UNARY)],
        16..=18 => vec![*rng.pick(BINARY)],
        19 => vec![0xa5],
        20..=21 => vec![*rng.pick(HASHES)],
        22 => vec![0x87],
        23 => vec![0x76, 0x88],
        24 => vec![0x51, 0x69],
        25..=27 if !state.stack.is_empty() => {
            let index = rng.below(state.stack.len());
            [
                shortest_push(&encode_number(index as i64)),
                vec![*rng.pick(&[0x79, 0x7a])],
            ]
            .concat()
        }
        28..=29 => {
            let flag = if rng.chance(50) { 0x51 } else { 0x00 };
            vec![flag, *rng.pick(&[0x63, 0x64])]
        }
        30 if state.open_conditionals > 0 => vec![0x67],
        31..=32 if state.open_conditionals > 0 => vec![0x68],
        33 => {
            let operand = match rng.below(4) {
                0 => lock_limit,
                1 => lock_limit + 1,
                2 => rng.below(1_000) as i64,
                _ => 0x7f_ffff_ffff,
            };
            [shortest_push(&encode_number(operand)), vec![0xb1, 0x75]].concat()
        }
        34 => match rng.below(8) {
            0 => vec![*rng.pick(HOSTILE)],
            1 => vec![*rng.pick(&[0x01, 0x4c]), 0x01, 0x05][..if rng.chance(50) { 2 } else { 3 }]
                .to_vec(),
            2 => vec![0x02, 0x05, 0x00, *rng.pick(UNARY)],
            _ => vec![*rng.pick(&[0x61, 0xb0, 0xb2, 0xb5, 0xb9])],
        },
        35 if !state.executing => {
            vec![*rng.pick(&[0x50, 0x62, 0x89, 0x8a, 0xbd, 0xff, 0xba, 0xbb, 0xbc])]
        }
        36 if !state.executing => vec![0x01, 0x05],
        37 if !state.executing => vec![0x4c, 0x02, 0xaa, 0xbb],
        _ => vec![*rng.pick(STACK_OPS)],
    }
}

pub fn body(rng: &mut Rng, arguments: &[Vec<u8>], lock_limit: i64) -> Vec<u8> {
    let oracle = Mock::new(lock_limit);
    let budget = usize::MAX;
    let run = |body: &[u8]| refinterp::run_prefix(arguments, body, budget, &oracle);
    let mut body = Vec::new();
    let mut state = run(&body).expect("an empty body runs");
    let fragments = if rng.chance(3) {
        rng.range(150, 260)
    } else {
        rng.range(0, 40)
    };
    for _ in 0..fragments {
        let mut next = body.clone();
        next.extend(fragment(rng, &state, lock_limit));
        match run(&next) {
            Ok(s) => {
                body = next;
                state = s;
            }
            Err(_) if rng.chance(6) => return next,
            Err(_) => {}
        }
    }
    body.extend(core::iter::repeat_n(0x68, state.open_conditionals));
    let Ok(mut state) = run(&body) else {
        return body;
    };
    if rng.chance(92) {
        while !state.alt.is_empty() && rng.chance(80) {
            body.push(0x6c);
            state.stack.push(state.alt.pop().unwrap());
        }
        while state.stack.len() > 1 {
            if state.stack.len() > 2 && rng.chance(50) {
                body.push(0x6d);
                state.stack.truncate(state.stack.len() - 2);
            } else if rng.chance(50) {
                body.push(0x75);
                state.stack.pop();
            } else {
                body.push(0x77);
                let n = state.stack.len();
                state.stack.remove(n - 2);
            }
        }
        match state.stack.last() {
            None => body.push(0x51),
            Some(top) if !refinterp::is_true(top) && rng.chance(85) => body.extend([0x75, 0x51]),
            _ => {}
        }
    }
    body
}

pub fn case(rng: &mut Rng) -> Case {
    let lock_limit = *rng.pick(&[0, 100, 499_999_999, 500_000_000, 0xffff_ffff]);
    let arguments = arguments(rng);
    let body = body(rng, &arguments, lock_limit);
    Case {
        arguments,
        body,
        lock_limit,
    }
}

pub fn threshold_body(k: usize, n: usize) -> Vec<u8> {
    let mut body = Vec::new();
    for id in 1..=n {
        body.extend(shortest_push(&Mock::key(id as u8)));
        body.push(if id == 1 { 0xba } else { 0xbc });
    }
    body.extend(shortest_push(&encode_number(k as i64)));
    body.push(0x9c);
    body
}

pub fn threshold_arguments(n: usize, signers: &[usize]) -> Vec<Vec<u8>> {
    (1..=n)
        .rev()
        .map(|id| {
            if signers.contains(&id) {
                Mock::signature(id as u8, 0x33)
            } else {
                vec![]
            }
        })
        .collect()
}

pub fn mutate(rng: &mut Rng, bytes: &mut Vec<u8>) {
    if bytes.is_empty() {
        bytes.push(rng.next_u64() as u8);
        return;
    }
    let at = rng.below(bytes.len());
    match rng.below(6) {
        0..=1 => bytes[at] ^= 1 << rng.below(8),
        2 => bytes[at] = rng.next_u64() as u8,
        3 => bytes.insert(at, rng.next_u64() as u8),
        4 => {
            bytes.remove(at);
        }
        _ => bytes.truncate(at),
    }
}

pub fn soup(rng: &mut Rng) -> Vec<u8> {
    let n = rng.range(0, 30);
    let mut body = Vec::new();
    for _ in 0..n {
        match rng.below(12) {
            0..=2 => body.extend(shortest_push(&encode_number(rng.below(18) as i64 - 1))),
            3 => {
                let n = rng.below(6);
                body.extend(shortest_push(&rng.bytes(n)))
            }
            4..=6 => body.push(*rng.pick(STACK_OPS)),
            7 => body.push(*rng.pick(BINARY)),
            8 => body.push(*rng.pick(&[0x63, 0x64, 0x67, 0x68, 0x68])),
            9 => body.push(*rng.pick(HOSTILE)),
            10 => body.push(*rng.pick(&[0xba, 0xbb, 0xbc])),
            _ => body.push(rng.next_u64() as u8),
        }
    }
    body
}
