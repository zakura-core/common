//! The inputs of the checks. LIQUID: see the crate documentation.
//!
//! Everything comes from a cursor over bytes, so that a fuzzer and a random test share one
//! generator, and the bytes replay a case.

mod faults;

pub use faults::{Edit, Fault};

use crate::{
    input::Input as Bytes,
    matrix::{Makes, Shape, Spends},
    spec::*,
};

/// A transaction to check, with the coins that its transparent inputs spend.
#[derive(Clone, Debug)]
pub struct Case {
    pub tx: Tx,
    pub coins: Coins,
    /// A change to the encoding, for what no [`Tx`] stands for.
    pub edit: Option<Edit>,
}

impl Case {
    /// Any case: most have a legal shape and break at most one rule.
    pub fn any(bytes: &mut Bytes<'_>, shapes: &Shapes) -> Self {
        let shapes = match bytes.one_in(8) {
            true => &shapes.all,
            false => &shapes.legal,
        };
        let shape = &shapes[usize::from(bytes.u16()) % shapes.len()];
        let mut case = Self::legal(shape, bytes);
        let faults = [0, 0, 1, 1, 1, 2, 3][bytes.below(7)];
        for _ in 0..faults {
            Fault::ALL[bytes.below(Fault::ALL.len())].apply(&mut case, bytes);
        }
        if bytes.one_in(4) {
            case.edit = Some(Edit::ALL[bytes.below(Edit::ALL.len())]);
        }
        case
    }

    /// A transaction with this shape that breaks no rule, unless the shape does.
    pub fn legal(shape: &Shape, bytes: &mut Bytes<'_>) -> Self {
        let mut fill = Fill::new(bytes);
        let (transparent, mut coins) = transparent(shape, bytes, &mut fill);
        let mut tx = Tx {
            branch: shape.branch,
            expiry: [0, 123, MAX_EXPIRY, MAX_EXPIRY - 1][bytes.below(4)],
            deltas: vec![],
            transparent,
            sapling: shape.sapling.then(|| Sapling {
                root: fill.bytes(),
                nullifiers: [fill.bytes(), fill.bytes()],
                proof: proof(bytes),
            }),
            orchard: (shape.orchard > 0).then(|| Orchard {
                spends: (0..shape.orchard)
                    .map(|_| Spend {
                        nullifiers: std::array::from_fn(|_| fill.element(bytes)),
                        balance: 0,
                    })
                    .collect(),
                anchor: fill.bytes(),
                proofs: (0..shape.orchard).map(|_| proof(bytes)).collect(),
            }),
            ironwood: None,
        };
        // No JoinSplits and no commitment is how a shape says that it has no such bundle.
        if !shape.joinsplits.is_empty() || shape.switch {
            tx.ironwood = Some(Ironwood {
                joinsplits: (shape.joinsplits.iter())
                    .map(|size| joinsplit(*size, bytes, &mut fill))
                    .collect(),
                commitment: shape
                    .switch
                    .then(|| [fill.bytes(), fill.bytes()].concat().try_into().unwrap()),
                anchor: fill.bytes(),
                proofs: shape.joinsplits.iter().map(|_| proof(bytes)).collect(),
                approval: shape.switch.then(|| proof(bytes)),
            });
        }
        if let (Some(orchard), Some(ironwood), true) =
            (&tx.orchard, &mut tx.ironwood, bytes.one_in(4))
        {
            // The pools have nullifier sets of their own, so this is allowed.
            if let Some(nullifier) = (ironwood.joinsplits.first_mut())
                .and_then(|joinsplit| joinsplit.nullifiers.first_mut())
            {
                *nullifier = orchard.spends[0].nullifiers[0];
            }
        }
        // Sometimes the first choice of amounts does not fit, so try smaller ones.
        let scale = [10, 1_000_000, MAX_MONEY / 8, MAX_MONEY][bytes.below(4)];
        for scale in [scale, 1_000_000, 10] {
            amounts(&mut tx, &mut coins, scale, bytes);
            let ironwood = i128::from(tx.delta(IRONWOOD.0)).unsigned_abs();
            let last = tx.ironwood.iter().flat_map(|b| b.joinsplits.last());
            let fits = last
                .map(|js| js.balance.unsigned_abs())
                .chain([ironwood as u64]);
            if fits.max() <= Some(MAX_MONEY as u64) {
                break;
            }
        }
        Self {
            tx,
            coins,
            edit: None,
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        match self.edit {
            Some(edit) => edit.apply(&self.tx),
            None => self.tx.encode(),
        }
    }
}

/// The lists of shapes, which are slow to make for each case.
pub struct Shapes {
    pub all: Vec<Shape>,
    pub legal: Vec<Shape>,
}

impl Default for Shapes {
    fn default() -> Self {
        let all = Shape::all();
        let legal = all.iter().filter(|s| s.is_legal()).cloned().collect();
        Self { all, legal }
    }
}

/// Bytes that never repeat within a transaction, from a few bytes of input.
struct Fill {
    seed: [u8; 8],
    count: u64,
    /// The least and the greatest field element, each until it is used.
    edges: Vec<[u8; 32]>,
}

impl Fill {
    fn new(bytes: &mut Bytes<'_>) -> Self {
        Self {
            seed: bytes.array(),
            count: 0,
            edges: vec![greatest_element(), [0; 32]],
        }
    }

    fn bytes(&mut self) -> [u8; 32] {
        self.count += 1;
        let hash = (blake2b_simd::Params::new().hash_length(32).key(&self.seed))
            .hash(&self.count.to_le_bytes());
        hash.as_bytes().try_into().expect("the hash has 32 bytes")
    }

    /// The encoding of a field element, sometimes the least or the greatest one.
    fn element(&mut self, bytes: &mut Bytes<'_>) -> [u8; 32] {
        let mut element = self.bytes();
        // Below the order of the field, whose top byte is 0x40.
        element[31] &= 0x3f;
        match bytes.one_in(16) {
            true => self.edges.pop().unwrap_or(element),
            false => element,
        }
    }
}

/// The encoding of the order of the field less one.
pub(crate) fn greatest_element() -> [u8; 32] {
    let mut bytes = field_order();
    bytes[0] -= 1;
    bytes
}

/// The least number that is not the encoding of a field element.
pub(crate) fn field_order() -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[..16].copy_from_slice(&0x2246_98fc_094c_f91b_992d_30ed_0000_0001_u128.to_le_bytes());
    bytes[31] = 0x40;
    bytes
}

fn proof(bytes: &mut Bytes<'_>) -> Vec<u8> {
    let length = match bytes.below(16) {
        0 => 0xfc,
        1 => 0xfd,
        n => n,
    };
    vec![bytes.u8(); length]
}

fn joinsplit(
    (inputs, outputs): (usize, usize),
    bytes: &mut Bytes<'_>,
    fill: &mut Fill,
) -> JoinSplit {
    JoinSplit {
        nullifiers: (0..inputs).map(|_| fill.element(bytes)).collect(),
        balance: 0,
        outputs: (0..outputs)
            .map(|_| {
                let pattern = fill.bytes();
                let long = |length, start: usize| {
                    (0..length)
                        .map(|i| pattern[(start + i) % 32] ^ (i / 32) as u8)
                        .collect()
                };
                Output {
                    cmx: fill.element(bytes),
                    epk: fill.bytes(),
                    enc: long(ENC, 0),
                    out: [pattern[0]; OUT],
                    payload: long(PAYLOAD, 7),
                }
            })
            .collect(),
    }
}

fn transparent(
    shape: &Shape,
    bytes: &mut Bytes<'_>,
    fill: &mut Fill,
) -> (Option<Transparent>, Coins) {
    let some = |bytes: &mut Bytes<'_>| [1, 1, 2, 3][bytes.below(4)];
    let (legacy, pq) = match shape.spends {
        Spends::None => (0, 0),
        Spends::Legacy => (some(bytes), 0),
        Spends::Pq => (0, some(bytes)),
        Spends::Shared => (0, 1 + some(bytes)),
        Spends::LegacyAndPq => (some(bytes), some(bytes)),
    };
    let (outputs, pq_outputs) = match shape.makes {
        Makes::None => (0, 0),
        Makes::Legacy => (some(bytes), 0),
        // A withdrawal makes exactly one.
        Makes::Pq if shape.sapling => (0, 1),
        Makes::Pq => (0, some(bytes)),
        Makes::LegacyAndPq => (some(bytes), some(bytes)),
    };
    if legacy + pq + outputs + pq_outputs == 0 {
        return (None, Coins::default());
    }
    let shared = shape.spends == Spends::Shared;
    let sequence = [0, u32::MAX, 5][bytes.below(3)];
    let mut inputs = |count, shared: bool| -> Vec<Input> {
        (0..count)
            .map(|index| {
                let mut prevout = [0; 36];
                prevout[..32].copy_from_slice(&fill.bytes());
                prevout[32] = bytes.u8();
                Input {
                    prevout,
                    sequence: if shared { sequence } else { bytes.u32() },
                    script: match shared {
                        true if index > 0 => vec![],
                        true => push(bytes),
                        false => script(bytes),
                    },
                }
            })
            .collect()
    };
    let (inputs, pq_inputs) = (inputs(legacy, false), inputs(pq, shared));
    let bundle = Transparent {
        inputs,
        pq_inputs,
        outputs: (0..outputs)
            .map(|_| LegacyOutput {
                value: 0,
                script: script(bytes),
            })
            .collect(),
        pq_outputs: (0..pq_outputs)
            .map(|_| PqCoin {
                value: 0,
                commitment: fill.bytes(),
            })
            .collect(),
        lock_time: match legacy + pq {
            0 => 0,
            _ => [0, 0, 1, u32::MAX][bytes.below(4)],
        },
        shared,
    };
    let lock = fill.bytes();
    let coins = Coins {
        legacy: (0..legacy)
            .map(|_| LegacyOutput {
                value: 0,
                script: script(bytes),
            })
            .collect(),
        pq: (0..pq)
            .map(|_| PqCoin {
                value: 0,
                commitment: if shared { lock } else { fill.bytes() },
            })
            .collect(),
    };
    (Some(bundle), coins)
}

/// A script of any bytes, near the lengths where its size prefix or its fee changes.
fn script(bytes: &mut Bytes<'_>) -> Vec<u8> {
    let length = bytes.length_near(&[25, 107, 160, 0xfd, 800, 8000]);
    vec![bytes.u8(); length]
}

/// The script of a PQ input that the interpreter can read: one push of a body.
fn push(bytes: &mut Bytes<'_>) -> Vec<u8> {
    let length = 2 + bytes.below(70);
    let mut script = vec![0x51; length + 1];
    script[0] = length as u8;
    script
}

/// Any amount up to `most`, often at an edge.
fn amount(bytes: &mut Bytes<'_>, most: i64) -> i64 {
    match bytes.below(8) {
        0 | 1 => 0,
        2 => most.min(1),
        3 | 4 => most,
        5 => most / 2,
        _ => (bytes.u64() % (most as u64 + 1)) as i64,
    }
}

/// Sets every amount. The last JoinSplit takes what is left, so it may not fit.
fn amounts(tx: &mut Tx, coins: &mut Coins, scale: i64, bytes: &mut Bytes<'_>) {
    let spent = (coins.legacy.iter_mut().map(|coin| &mut coin.value))
        .chain(coins.pq.iter_mut().map(|coin| &mut coin.value));
    share(spent, scale, bytes);
    let mut transparent = coins.value();
    if let Some(bundle) = &mut tx.transparent {
        let made = (bundle.outputs.iter_mut().map(|out| &mut out.value))
            .chain(bundle.pq_outputs.iter_mut().map(|out| &mut out.value));
        share(made, scale, bytes);
        transparent -= bundle.created();
    }
    if tx.sapling.is_some() {
        let paid = amount(bytes, scale.min(MAX_MONEY - 1)).max(1);
        let fee = amount(bytes, scale.min(MAX_MONEY - paid)).max(1);
        if let Some(output) = (tx.transparent.as_mut()).and_then(|b| b.pq_outputs.first_mut()) {
            output.value = paid;
        }
        tx.deltas = vec![(TRANSPARENT, -paid), (SAPLING, paid + fee), (FEE, -fee)];
        return;
    }
    if let Some(bundle) = &mut tx.orchard {
        let spends = bundle.spends.iter_mut().map(|spend| &mut spend.balance);
        share(spends, scale, bytes);
    }
    if let Some(bundle) = &mut tx.ironwood {
        let count = bundle.joinsplits.len() as i64;
        for joinsplit in &mut bundle.joinsplits {
            joinsplit.balance = amount(bytes, scale / count);
            if bytes.bool() {
                joinsplit.balance *= -1;
            }
        }
    }
    let fee = amount(bytes, scale);
    settle(tx, transparent as i64, fee);
}

/// Divides at most `total` among these.
fn share<'a>(values: impl Iterator<Item = &'a mut i64>, total: i64, bytes: &mut Bytes<'_>) {
    let mut left = total;
    for value in values {
        *value = amount(bytes, left);
        left -= *value;
    }
}

/// Makes the last JoinSplit pay what the others leave of the fee, and states every delta.
pub(crate) fn settle(tx: &mut Tx, transparent: i64, fee: i64) {
    let clamp = |value: i128| value.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
    let spends = tx.orchard.iter().flat_map(|bundle| &bundle.spends);
    let orchard: i128 = spends.map(|spend| i128::from(spend.balance)).sum();
    let mut ironwood = 0;
    if let Some((last, others)) = (tx.ironwood.as_mut()).and_then(|b| b.joinsplits.split_last_mut())
    {
        let others: i128 = others.iter().map(|js| i128::from(js.balance)).sum();
        last.balance = clamp(i128::from(fee) - i128::from(transparent) - orchard - others);
        ironwood = others + i128::from(last.balance);
    }
    tx.deltas = vec![
        (TRANSPARENT, transparent),
        (ORCHARD, clamp(orchard)),
        (IRONWOOD, clamp(ironwood)),
        (FEE, -fee),
    ];
    tx.deltas.retain(|(_, value)| *value != 0);
}
