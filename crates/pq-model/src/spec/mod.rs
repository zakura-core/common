//! The independent model. FROZEN: see the crate documentation.
//!
//! It is written from ZIP 248, ZIP 273, ZIP 317 and the documented wire format of the PQ
//! shielded bundles, over plain integers and bytes. It calls no code of `zcash_primitives`
//! or `orchard`, so a mistake there cannot hide itself here.

pub mod decode;
pub mod digest;
pub mod encode;
pub mod fees;
pub mod rules;

/// The consensus branch of the prototype NU9, the only one with PQ shielded bundles.
pub const NU9: u32 = 0x3d9f_4c21;
/// The branch before it, which has v7 transactions without these bundles.
pub const NU8: u32 = 0x42e1_3092;
pub const V7_HEADER: u32 = 0x8000_0007;
pub const V7_VERSION_GROUP: u32 = 0x8787_a320;
pub const MAX_MONEY: i64 = 21_000_000 * 100_000_000;
pub const MAX_EXPIRY: u32 = 499_999_999;

/// A bundle type and its variant.
pub type Id = (u32, u32);
pub const TRANSPARENT: Id = (0, 0);
pub const SAPLING: Id = (2, 1);
pub const ORCHARD: Id = (3, 1);
pub const IRONWOOD: Id = (4, 1);
pub const FEE: Id = (5, 0);

/// The lengths of an encrypted note and of the ciphertext for its sender.
pub const ENC: usize = 580;
pub const OUT: usize = 80;
/// The length of an output's opaque payload.
pub const PAYLOAD: usize = 1600;
/// The inputs of one Orchard proof.
pub const ORCHARD_INPUTS: usize = 10;

/// A transaction as its fields, whether or not they may appear together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tx {
    pub branch: u32,
    pub expiry: u32,
    /// The value pool deltas in encoding order.
    pub deltas: Vec<(Id, i64)>,
    pub transparent: Option<Transparent>,
    pub sapling: Option<Sapling>,
    pub orchard: Option<Orchard>,
    pub ironwood: Option<Ironwood>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Transparent {
    pub inputs: Vec<Input>,
    pub outputs: Vec<LegacyOutput>,
    pub pq_inputs: Vec<Input>,
    pub pq_outputs: Vec<PqCoin>,
    /// Encoded only if there is an input of either kind.
    pub lock_time: u32,
    /// Whether the PQ inputs share the first one's authorization.
    pub shared: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub prevout: [u8; 36],
    pub sequence: u32,
    pub script: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegacyOutput {
    pub value: i64,
    pub script: Vec<u8>,
}

/// A PQ output. Its format and scheme bytes have one valid value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqCoin {
    pub value: i64,
    pub commitment: [u8; 32],
}

/// The coins that the transparent inputs spend, which the encoding does not have.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Coins {
    pub legacy: Vec<LegacyOutput>,
    pub pq: Vec<PqCoin>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sapling {
    pub root: [u8; 32],
    pub nullifiers: [[u8; 32]; 2],
    pub proof: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Orchard {
    pub spends: Vec<Spend>,
    pub anchor: [u8; 32],
    pub proofs: Vec<Vec<u8>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spend {
    pub nullifiers: [[u8; 32]; ORCHARD_INPUTS],
    pub balance: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ironwood {
    pub joinsplits: Vec<JoinSplit>,
    /// The commitment to the wallet's keys, which marks a key switch.
    pub commitment: Option<[u8; 64]>,
    pub anchor: [u8; 32],
    pub proofs: Vec<Vec<u8>>,
    /// The proof that the owner approved a key switch.
    pub approval: Option<Vec<u8>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinSplit {
    pub nullifiers: Vec<[u8; 32]>,
    pub balance: i64,
    pub outputs: Vec<Output>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Output {
    pub cmx: [u8; 32],
    pub epk: [u8; 32],
    pub enc: Vec<u8>,
    pub out: [u8; OUT],
    pub payload: Vec<u8>,
}

/// What a valid transaction does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Withdrawal,
    KeySwitch,
    Payment,
}

impl Tx {
    pub fn delta(&self, bundle_type: u32) -> i64 {
        (self.deltas.iter())
            .find(|((kind, _), _)| *kind == bundle_type)
            .map_or(0, |(_, value)| *value)
    }

    /// The kind that the bundles name, valid or not.
    pub fn kind(&self) -> Kind {
        match &self.ironwood {
            None => Kind::Withdrawal,
            Some(ironwood) if ironwood.commitment.is_some() => Kind::KeySwitch,
            Some(_) => Kind::Payment,
        }
    }
}

impl Transparent {
    pub fn has_inputs(&self) -> bool {
        !self.inputs.is_empty() || !self.pq_inputs.is_empty()
    }

    /// The value of the outputs.
    pub fn created(&self) -> i128 {
        (self.outputs.iter().map(|out| out.value))
            .chain(self.pq_outputs.iter().map(|out| out.value))
            .map(i128::from)
            .sum()
    }
}

impl Coins {
    pub fn value(&self) -> i128 {
        (self.legacy.iter().map(|coin| coin.value))
            .chain(self.pq.iter().map(|coin| coin.value))
            .map(i128::from)
            .sum()
    }
}

/// Whether these bytes are the one encoding of an element of the Pallas base field.
pub fn canonical(bytes: &[u8; 32]) -> bool {
    /// The order of the field, most significant byte first.
    const ORDER: [u8; 32] = [
        0x40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x22, 0x46, 0x98, 0xfc, 0x09, 0x4c,
        0xf9, 0x1b, 0x99, 0x2d, 0x30, 0xed, 0, 0, 0, 1,
    ];
    bytes.iter().rev().lt(ORDER.iter())
}
