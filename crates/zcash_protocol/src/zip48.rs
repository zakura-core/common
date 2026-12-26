//! ZIP 48 revision 1 public exchanges. Decoding validates structure, never
//! the source of a contribution or the signer's control of a key.
use crate::consensus::{NetworkConstants, NetworkType};
use alloc::{collections::BTreeSet, vec, vec::Vec};

const BATCH: &[u8; 8] = b"Z48B\x01\0\0\0";
const POLICY: &[u8; 8] = b"Z48P\x01\0\0\0";
pub type PublicKey = [u8; 40];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    Header,
    Truncated,
    TrailingBytes,
    InvalidInteger,
    InvalidOrigin,
    InvalidOriginTag,
    MissingOrigin,
    WrongNetwork,
    UnsupportedParameters,
    InvalidThreshold,
    InvalidRange,
    DuplicateKey,
    DuplicateOrigin,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "invalid ZIP 48 exchange ({self:?})")
    }
}
impl core::error::Error for Error {}

/// Origin fields that remain constant across a cosigner's external children.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Origin {
    pub fingerprint: [u8; 32],
    pub account: u32,
    pub mode: u8,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KeyList<'a> {
    pub origin: Option<Origin>,
    pub keys: &'a [PublicKey],
}

/// A standalone contribution. Redaction is permitted for viewing.
#[derive(Clone, PartialEq, Eq)]
pub struct Batch<'a> {
    pub network: NetworkType,
    pub start: u32,
    pub list: KeyList<'a>,
}
/// One contiguous range. Incomplete tails belong to their original cosigner.
#[derive(Clone, PartialEq, Eq)]
pub struct Policy<'a> {
    pub network: NetworkType,
    pub threshold: u8,
    pub start: u32,
    pub lists: Vec<KeyList<'a>>,
}

fn net(n: NetworkType) -> u8 {
    match n {
        NetworkType::Main => 0,
        NetworkType::Test | NetworkType::Regtest => 1,
    }
}
fn range(start: u32, len: usize) -> Result<(), Error> {
    if len == 0 || start >= 1 << 31 || len > ((1u32 << 31) - start) as usize {
        Err(Error::InvalidRange)
    } else {
        Ok(())
    }
}
fn threshold(k: u8, n: usize) -> Result<(), Error> {
    if !(2..=20).contains(&n) || k == 0 || k as usize > n {
        Err(Error::InvalidThreshold)
    } else {
        Ok(())
    }
}
fn validate(start: u32, lists: &[KeyList<'_>]) -> Result<(), Error> {
    let mut origins = BTreeSet::new();
    let mut keys = BTreeSet::new();
    for list in lists {
        range(start, list.keys.len())?;
        if let Some(o) = list.origin {
            if o.account >= 1 << 31 || o.mode > 1 {
                return Err(Error::InvalidOrigin);
            }
            if !origins.insert(o) {
                return Err(Error::DuplicateOrigin);
            }
        }
        for k in list.keys {
            if !keys.insert(k) {
                return Err(Error::DuplicateKey);
            }
        }
    }
    Ok(())
}

// ZIP 374 unsigned varints, distinct from CompactSize in the enclosing UFVK.
fn put(mut x: u32, out: &mut Vec<u8>) {
    while x >= 128 {
        out.push(x as u8 | 128);
        x >>= 7;
    }
    out.push(x as u8)
}
impl Origin {
    fn write(self, n: NetworkType, start: u32, out: &mut Vec<u8>) {
        out.extend(self.fingerprint);
        for x in [48, 5, n.coin_type(), self.account, 133273, 0, start] {
            put(x, out)
        }
        out.extend([1, self.mode]);
    }
}
impl KeyList<'_> {
    fn write(&self, n: NetworkType, start: u32, out: &mut Vec<u8>) {
        out.push(self.origin.is_some().into());
        if let Some(o) = self.origin {
            o.write(n, start, out)
        }
        put(self.keys.len() as u32, out);
        out.extend_from_slice(self.keys.as_flattened());
    }
}
impl<'a> Batch<'a> {
    pub fn decode(network: NetworkType, bytes: &'a [u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes, BATCH, network)?;
        let start = r.integer()?;
        let list = r.list(network, start)?;
        r.finish()?;
        validate(start, &[list])?;
        Ok(Self {
            network,
            start,
            list,
        })
    }
    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        validate(self.start, &[self.list])?;
        let mut out = BATCH.to_vec();
        out.extend([net(self.network), 0, 1]);
        put(self.start, &mut out);
        self.list.write(self.network, self.start, &mut out);
        Ok(out)
    }
}
impl<'a> Policy<'a> {
    pub fn decode(network: NetworkType, bytes: &'a [u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes, POLICY, network)?;
        let k = r.byte()?;
        let start = r.integer()?;
        let count = r.integer()? as usize;
        threshold(k, count)?;
        let mut lists = Vec::with_capacity(count);
        for _ in 0..count {
            lists.push(r.list(network, start)?)
        }
        r.finish()?;
        validate(start, &lists)?;
        Ok(Self {
            network,
            threshold: k,
            start,
            lists,
        })
    }
    pub fn validate(&self) -> Result<(), Error> {
        threshold(self.threshold, self.lists.len())?;
        validate(self.start, &self.lists)
    }
    pub fn complete_len(&self) -> usize {
        self.lists.iter().map(|l| l.keys.len()).min().unwrap_or(0)
    }
    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        self.validate()?;
        let mut out = POLICY.to_vec();
        out.extend([net(self.network), 0, 1, self.threshold]);
        put(self.start, &mut out);
        put(self.lists.len() as u32, &mut out);
        for list in &self.lists {
            list.write(self.network, self.start, &mut out)
        }
        Ok(out)
    }
    /// Identifies agreed metadata only. Authenticate actual keys separately.
    pub fn identifier(&self) -> Result<[u8; 32], Error> {
        self.validate()?;
        let mut data = vec![
            net(self.network),
            0,
            1,
            self.threshold,
            self.lists.len() as u8,
        ];
        for list in &self.lists {
            list.origin
                .ok_or(Error::MissingOrigin)?
                .write(self.network, 0, &mut data)
        }
        let hash = blake2b_simd::Params::new()
            .hash_length(32)
            .personal(b"ZcashZIP48PolID1")
            .hash(&data);
        Ok(hash
            .as_bytes()
            .try_into()
            .expect("configured digest length"))
    }
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], header: &[u8; 8], network: NetworkType) -> Result<Self, Error> {
        let mut r = Self(bytes.strip_prefix(header).ok_or(Error::Header)?);
        if r.byte()? != net(network) {
            return Err(Error::WrongNetwork);
        }
        if r.byte()? != 0 || r.byte()? != 1 {
            return Err(Error::UnsupportedParameters);
        }
        Ok(r)
    }
    fn finish(self) -> Result<(), Error> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(Error::TrailingBytes)
        }
    }
    fn byte(&mut self) -> Result<u8, Error> {
        self.0.split_off_first().copied().ok_or(Error::Truncated)
    }
    fn integer(&mut self) -> Result<u32, Error> {
        let mut x = 0;
        for shift in (0..=28).step_by(7) {
            let b = self.byte()?;
            if (shift == 28 && b > 15) || (shift != 0 && b == 0) {
                return Err(Error::InvalidInteger);
            }
            x |= u32::from(b & 127) << shift;
            if b < 128 {
                return Ok(x);
            }
        }
        Err(Error::InvalidInteger)
    }
    fn list(&mut self, network: NetworkType, start: u32) -> Result<KeyList<'a>, Error> {
        let origin = match self.byte()? {
            0 => None,
            1 => {
                let (fp, rest) = self.0.split_first_chunk::<32>().ok_or(Error::Truncated)?;
                self.0 = rest;
                if self.integer()? != 48
                    || self.integer()? != 5
                    || self.integer()? != network.coin_type()
                {
                    return Err(Error::InvalidOrigin);
                }
                let account = self.integer()?;
                if self.integer()? != 133273
                    || self.integer()? != 0
                    || self.integer()? != start
                    || self.byte()? != 1
                {
                    return Err(Error::InvalidOrigin);
                }
                Some(Origin {
                    fingerprint: *fp,
                    account,
                    mode: self.byte()?,
                })
            }
            _ => return Err(Error::InvalidOriginTag),
        };
        let len = self.integer()? as usize;
        range(start, len)?;
        let keys = self
            .0
            .as_chunks::<40>()
            .0
            .get(..len)
            .ok_or(Error::Truncated)?;
        self.0 = &self.0[keys.as_flattened().len()..];
        Ok(KeyList { origin, keys })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use NetworkType::{Main, Test};
    const FULL: &str = "5a34385001000000010001010002010707070707070707070707070707070707070707070707070707070707070707300501039991080000010002030303030303030303030303030303030303030303030303030303030303030303030303030303030202020202020202020202020202020202020202020202020202020202020202020202020202020201060606060606060606060606060606060606060606060606060606060606060630050103999108000001010101010101010101010101010101010101010101010101010101010101010101010101010101010101";
    #[test]
    fn zip48_testnet_examples() {
        for s in [
            "5a34384201000000010001090109090909090909090909090909090909090909090909090909090909090909093005010399910800090100020a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
            "5a343842010000000100010900020a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
        ] {
            let raw = hex::decode(s).unwrap();
            let b = Batch::decode(Test, &raw).unwrap();
            assert_eq!(b.start, 9);
            assert_eq!(b.encode().unwrap(), raw);
        }
        for s in [
            FULL,
            "5a343850010000000100010100020107070707070707070707070707070707070707070707070707070707070707073005010399910800000100020303030303030303030303030303030303030303030303030303030303030303030303030303030302020202020202020202020202020202020202020202020202020202020202020202020202020202000101010101010101010101010101010101010101010101010101010101010101010101010101010101",
            "5a3438500100000001000101090201080808080808080808080808080808080808080808080808080808080808080830050103999108000901000104040404040404040404040404040404040404040404040404040404040404040404040404040404000105050505050505050505050505050505050505050505050505050505050505050505050505050505",
        ] {
            let raw = hex::decode(s).unwrap();
            let mut p = Policy::decode(Test, &raw).unwrap();
            assert_eq!(p.encode().unwrap(), raw);
            assert_eq!(p.complete_len(), 1);
            if s == FULL {
                let id = p.identifier().unwrap();
                assert_eq!(
                    hex::encode(id),
                    "7ce6fa5db1c6b54ef9df056002ffdd33cc351947905100da1e05af74e7dbec38"
                );
                p.start = 9;
                p.lists[1].keys = &[[11; 40], [12; 40]];
                assert_eq!(p.identifier().unwrap(), id);
                p.lists.swap(0, 1);
                assert_ne!(p.identifier().unwrap(), id);
            } else {
                assert_eq!(p.identifier(), Err(Error::MissingOrigin))
            }
        }
    }
    #[test]
    fn reject_invalid_policy() {
        let raw = hex::decode(FULL).unwrap();
        for i in 0..raw.len() {
            assert!(Policy::decode(Test, &raw[..i]).is_err())
        }
        assert!(matches!(
            Policy::decode(Main, &raw),
            Err(Error::WrongNetwork)
        ));
        for (i, b) in [
            (0, 0),
            (9, 1),
            (11, 3),
            (12, 1),
            (13, 21),
            (14, 2),
            (57, 2),
            (58, 0),
        ] {
            let mut bad = raw.clone();
            bad[i] = b;
            assert!(Policy::decode(Test, &bad).is_err(), "byte {i}");
        }
        let mut bad = raw.clone();
        bad.splice(12..13, [128, 0]);
        assert!(matches!(
            Policy::decode(Test, &bad),
            Err(Error::InvalidInteger)
        ));
        let mut p = Policy::decode(Test, &raw).unwrap();
        p.start = 0x7fffffff;
        assert_eq!(p.encode(), Err(Error::InvalidRange));
        p.start = 0;
        p.lists[1].keys = p.lists[0].keys;
        assert_eq!(p.encode(), Err(Error::DuplicateKey));
        p.lists[1].origin = p.lists[0].origin;
        assert_eq!(p.encode(), Err(Error::DuplicateOrigin));
        let mut extra = raw;
        extra.push(0);
        assert!(matches!(
            Policy::decode(Test, &extra),
            Err(Error::TrailingBytes)
        ));
    }
}
