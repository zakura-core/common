//! ZIP 316 Revision 2 PQ transparent viewing items. The public container
//! retains the original bytes, including unsupported future patterns.
use super::{Container, DataTypecode, MetadataItem, ParseError, SealedItem, Ufvk, Uitem, Uivk};
use alloc::{collections::BTreeSet, vec::Vec};
use zcash_protocol::{consensus::NetworkType, encoding::CompactSize, zip48::Policy};
pub const MAPPING: u32 = 0xe2;
fn invalid() -> ParseError {
    ParseError::InvalidEncoding("invalid PQ viewing key or index mapping".into())
}

#[derive(Clone, PartialEq, Eq)]
pub enum Full<'a> {
    Single(&'a [[u8; 40]]),
    Threshold(Policy<'a>),
    Unsupported {
        scheme: u8,
        pattern: u8,
        count: u32,
        payload: &'a [u8],
    },
}
impl<'a> Full<'a> {
    pub fn parse(data: &'a [u8], network: Option<NetworkType>) -> Result<Self, ParseError> {
        let (&[scheme, pattern], mut tail) = data.split_first_chunk::<2>().ok_or_else(invalid)?;
        // Counts in opaque items can exceed the protocol crate's byte-length limit.
        let count = if let [254, a, b, c, d, rest @ ..] = tail {
            let n = u32::from_le_bytes([*a, *b, *c, *d]);
            if !(65536..=1 << 31).contains(&n) {
                return Err(invalid());
            }
            tail = rest;
            n
        } else {
            CompactSize::read_t::<_, u32>(&mut tail).map_err(|_| invalid())?
        };
        if count == 0 || tail.is_empty() {
            return Err(invalid());
        }
        match (scheme, pattern) {
            (1, 0) => {
                let (keys, rem) = tail.as_chunks::<40>();
                if !rem.is_empty() || keys.len() != count as usize {
                    return Err(invalid());
                }
                Ok(Self::Single(keys))
            }
            (1, 1) => {
                let network = network.unwrap_or_else(|| {
                    if tail.get(8) == Some(&0) {
                        NetworkType::Main
                    } else {
                        NetworkType::Test
                    }
                });
                let p = Policy::decode(network, tail).map_err(|_| invalid())?;
                if p.complete_len() != count as usize {
                    return Err(invalid());
                }
                Ok(Self::Threshold(p))
            }
            _ => Ok(Self::Unsupported {
                scheme,
                pattern,
                count,
                payload: tail,
            }),
        }
    }
    pub fn count(&self) -> u32 {
        match self {
            Self::Single(keys) => keys.len() as u32,
            Self::Threshold(p) => p.complete_len() as u32,
            Self::Unsupported { count, .. } => *count,
        }
    }
    pub fn encode(&self) -> Result<Vec<u8>, ParseError> {
        let mut out = match self {
            Self::Single(_) => alloc::vec![1, 0],
            Self::Threshold(_) => alloc::vec![1, 1],
            Self::Unsupported { .. } => return Err(invalid()),
        };
        if self.count() == 0 || self.count() > 1 << 31 {
            return Err(invalid());
        }
        CompactSize::write(&mut out, self.count() as usize).map_err(|_| invalid())?;
        match self {
            Self::Single(keys) => out.extend_from_slice(keys.as_flattened()),
            Self::Threshold(p) => out.extend(p.encode().map_err(|_| invalid())?),
            Self::Unsupported { .. } => return Err(invalid()),
        }
        Ok(out)
    }
}

/// Missing means identity. A present empty item grants no issuance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mapping<'a> {
    bytes: Option<&'a [u8]>,
    count: u32,
}
fn record(b: &[u8; 8]) -> (u32, u32) {
    let (j, i) = b.split_at(4);
    (
        u32::from_le_bytes(j.try_into().expect("four bytes")),
        u32::from_le_bytes(i.try_into().expect("four bytes")),
    )
}
impl<'a> Mapping<'a> {
    pub fn parse(bytes: Option<&'a [u8]>, count: u32) -> Result<Self, ParseError> {
        if count == 0 || count > 1 << 31 {
            return Err(invalid());
        }
        if let Some(data) = bytes {
            let (pairs, rem) = data.as_chunks::<8>();
            if !rem.is_empty() {
                return Err(invalid());
            }
            let mut previous = None;
            let mut positions = BTreeSet::new();
            for (j, i) in pairs.iter().map(record) {
                if j >= 1 << 31 || i >= count || previous >= Some(j) || !positions.insert(i) {
                    return Err(invalid());
                }
                previous = Some(j)
            }
        }
        Ok(Self { bytes, count })
    }
    pub fn entries(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        let n = if self.bytes.is_none() { self.count } else { 0 };
        (0..n).map(|i| (i, i)).chain(
            self.bytes
                .unwrap_or_default()
                .as_chunks::<8>()
                .0
                .iter()
                .map(record),
        )
    }
    pub fn position(&self, index: u128) -> Option<usize> {
        if index >= 1 << 31 {
            return None;
        }
        let j = index as u32;
        match self.bytes {
            None => (j < self.count).then_some(j as usize),
            Some(b) => {
                let a = b.as_chunks::<8>().0;
                a.binary_search_by_key(&j, |r| record(r).0)
                    .ok()
                    .map(|k| record(&a[k]).1 as usize)
            }
        }
    }
    pub fn explicit(pairs: impl IntoIterator<Item = (u32, u32)>) -> MetadataItem {
        let mut data = Vec::new();
        for (j, i) in pairs {
            data.extend(j.to_le_bytes());
            data.extend(i.to_le_bytes())
        }
        MetadataItem::Unknown {
            typecode: MAPPING,
            data,
        }
    }
    pub fn raw(&self) -> Option<&'a [u8]> {
        self.bytes
    }
}
fn parts<T: SealedItem>(items: &[Uitem<T>]) -> (Option<&[u8]>, Option<&[u8]>) {
    let (mut key, mut mapping) = (None, None);
    for item in items {
        match item {
            Uitem::Data(d) if u32::from(d.typecode()) == 4 => key = Some(d.data()),
            Uitem::Metadata(MetadataItem::Unknown {
                typecode: MAPPING,
                data,
            }) => mapping = Some(data.as_slice()),
            _ => (),
        }
    }
    (key, mapping)
}
pub(super) fn check<T: SealedItem>(
    items: &[Uitem<T>],
    address: bool,
    full: bool,
) -> Result<(), ParseError> {
    let (key, bytes) = parts(items);
    if address || key.is_none() {
        return if bytes.is_some() {
            Err(ParseError::NotUnderstood(MAPPING))
        } else {
            Ok(())
        };
    }
    let data = key.ok_or_else(invalid)?;
    let f = full.then(|| Full::parse(data, None)).transpose()?;
    for item in items {
        if let Uitem::Data(d) = item {
            match d.typecode() {
                DataTypecode::P2pkh | DataTypecode::P2sh if bytes.is_none() => {
                    return Err(ParseError::InvalidPqCompanion(d.typecode()));
                }
                DataTypecode::Orchard if matches!(f, Some(Full::Threshold(_))) => {
                    return Err(ParseError::InvalidPqCompanion(d.typecode()));
                }
                _ => (),
            }
        }
    }
    let n = f.as_ref().map_or((data.len() / 33) as u32, Full::count);
    let map = Mapping::parse(bytes, n)?;
    match f {
        Some(Full::Single(_)) if map.entries().any(|(j, _)| j != 0) => Err(invalid()),
        Some(Full::Threshold(p)) if map.entries().any(|(j, i)| j != 0 || j != p.start + i) => {
            Err(invalid())
        }
        _ => Ok(()),
    }
}
impl Ufvk {
    pub fn pq_full(
        &self,
        network: NetworkType,
    ) -> Result<Option<(Full<'_>, Mapping<'_>)>, ParseError> {
        let (key, bytes) = parts(self.items_as_parsed());
        key.map(|data| {
            let f = Full::parse(data, Some(network))?;
            let m = Mapping::parse(bytes, f.count())?;
            Ok((f, m))
        })
        .transpose()
    }
}
impl Uivk {
    pub fn pq_incoming(&self) -> Option<(&[[u8; 33]], Mapping<'_>)> {
        let (key, bytes) = parts(self.items_as_parsed());
        let receivers = key?.as_chunks::<33>().0;
        Some((
            receivers,
            Mapping {
                bytes,
                count: receivers.len() as u32,
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unified::{Encoding, Fvk, Ivk, Revision::R2};
    use NetworkType::{Main, Test};
    use alloc::vec;
    #[test]
    fn legacy_requires_explicit_mapping() {
        let f = Full::Single(&[[7; 40]]).encode().unwrap();
        let mut fv = vec![
            Uitem::Data(Fvk::P2pkh([1; 65])),
            Uitem::Data(Fvk::Unknown {
                typecode: 4,
                data: f,
            }),
        ];
        let mut iv = vec![
            Uitem::Data(Ivk::P2pkh([1; 65])),
            Uitem::Data(Ivk::Unknown {
                typecode: 4,
                data: vec![1; 33],
            }),
        ];
        assert!(Ufvk::try_from_items(R2, fv.clone()).is_err());
        assert!(Uivk::try_from_items(R2, iv.clone()).is_err());
        fv.push(Uitem::Metadata(Mapping::explicit([(0, 0)])));
        iv.push(Uitem::Metadata(Mapping::explicit([])));
        let f = Ufvk::try_from_items(R2, fv).unwrap();
        let i = Uivk::try_from_items(R2, iv).unwrap();
        assert_eq!(Ufvk::decode(&f.encode(&Main)).unwrap().2, f);
        assert_eq!(
            Uivk::decode(&i.encode(&Main))
                .unwrap()
                .2
                .pq_incoming()
                .unwrap()
                .1
                .position(0),
            None
        );
    }
    #[test]
    fn partial_policy_and_unknown_pattern() {
        let mut data = vec![1, 1, 1];
        data.extend(hex::decode("5a3438500100000001000101090201080808080808080808080808080808080808080808080808080808080808080830050103999108000901000104040404040404040404040404040404040404040404040404040404040404040404040404040404000105050505050505050505050505050505050505050505050505050505050505050505050505050505").unwrap());
        let mut items = vec![Uitem::Data(Fvk::Unknown { typecode: 4, data })];
        assert!(Ufvk::try_from_items(R2, items.clone()).is_err());
        items.push(Uitem::Metadata(Mapping::explicit([])));
        let f = Ufvk::try_from_items(R2, items).unwrap();
        assert!(Ufvk::decode(&f.encode(&Main)).is_err());
        assert!(Ufvk::decode(&f.encode(&Test)).is_ok());
        let other = [99, 3, 254, 0, 0, 0, 128, 1];
        assert_eq!(Full::parse(&other, None).unwrap().count(), 1 << 31);
        for b in [
            &[1, 0, 0, 1][..],
            &[1, 0, 1],
            &[2, 0, 253, 1, 0, 1],
            &[1, 0, 1, 2],
        ] {
            assert!(Full::parse(b, None).is_err())
        }
    }
    #[test]
    fn indices_are_canonical() {
        for pairs in [
            [(0, 1), (1, 1)],
            [(1, 0), (0, 1)],
            [(0, 0), (0, 1)],
            [(0, 0), (1, 2)],
            [(0, 0), (1 << 31, 1)],
        ] {
            assert!(Mapping::parse(Some(&Mapping::explicit(pairs).data()), 2).is_err())
        }
        assert!(Mapping::parse(Some(&[0; 7]), 1).is_err());
        assert_eq!(Mapping::parse(None, 2).unwrap().position(1u128 << 64), None);
    }
}
