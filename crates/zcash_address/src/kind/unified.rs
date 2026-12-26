//! Implementation of [ZIP 316](https://zips.z.cash/zip-0316) Unified Addresses and Viewing Keys.

use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::cmp;
use core::convert::{TryFrom, TryInto};
use core::fmt;
use core::num::TryFromIntError;

#[cfg(feature = "std")]
use std::error::Error;

use bech32::{Bech32m, Checksum, Hrp, primitives::decode::CheckedHrpstring};

use zcash_protocol::consensus::NetworkType;

mod f4jumble;

pub(crate) mod address;
pub(crate) mod fvk;
pub(crate) mod ivk;
pub mod pq_lookup;
mod revision;

pub use address::{Address, Receiver};
pub use fvk::{Fvk, Ufvk};
pub use ivk::{Ivk, Uivk};
pub use revision::Revision;

#[cfg(feature = "test-dependencies")]
pub use address::testing;

const PADDING_LEN: usize = 16;

/// Provisional typecode of a post-quantum transparent receiver of output format 0
/// ("post-quantum pay-to-script-hash, format 0" in the draft post-quantum transparent ZIP).
///
/// The typecode fixes the output format; the receiver's data names the signature scheme. A
/// sender that selects this receiver writes a format 0 post-quantum output and copies the
/// receiver's scheme and commitment into it unchanged:
///
/// ```text
/// Decoded UA receiver item   04 | 21 | scheme | commitment[32]
/// Serialized PQ output       value[8, little-endian] | 00 | scheme | commitment[32]
/// ```
///
/// A scheme defined later in format 0 uses this typecode too; a later format, which changes
/// the output a sender writes, takes a typecode of its own.
///
/// Permanent typecodes are requested through the ZIP process, so an address issued under this
/// code is not durable, and moving to the assigned code is a change to this constant alone.
///
/// The `0xFFFA..=0xFFFF` range reserved for experiments would be the natural place to park a
/// provisional code, but it cannot hold a *known* one: the shared ZIP 316 test vectors use
/// those values for their unknown-receiver cases, so claiming one turns those vectors into
/// malformed PQ receivers. This is the next unassigned code instead, which also keeps the
/// receiver's typecode a single byte on the wire.
pub const PQ_FORMAT_0_TYPECODE: u32 = 0x04;

/// The output format byte a payment to a [`PQ_FORMAT_0_TYPECODE`] receiver carries.
pub const PQ_FORMAT_0: u8 = 0;

/// The length of a format 0 commitment: a SHA-256 hash of the spending script.
pub const PQ_COMMITMENT_BYTES: usize = 32;

/// The length of a post-quantum receiver's data: the scheme byte, then the commitment.
pub const PQ_RECEIVER_BYTES: usize = 1 + PQ_COMMITMENT_BYTES;

/// The data items that a container with a [`PQ_FORMAT_0_TYPECODE`] item must not hold: the
/// receivers and viewing keys of P2PKH, P2SH and Sapling.
const PQ_FORBIDDEN_COMPANIONS: [DataTypecode; 3] = [
    DataTypecode::P2pkh,
    DataTypecode::P2sh,
    DataTypecode::Sapling,
];

/// The post-quantum signature scheme that a post-quantum receiver names, within format 0.
///
/// A consumer must not reject a receiver because it does not know its scheme, so a scheme
/// byte this crate does not define parses as [`PqScheme::Unknown`]. Whether the pair of
/// format 0 and the scheme is defined is a consensus question: an output naming an
/// undefined pair is invalid in the transaction that creates it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PqScheme {
    /// Bonsai (ZPQ-SHA2-160), scheme byte `0x01`.
    Bonsai,
    /// A scheme byte this crate does not define. It never holds a defined scheme's byte.
    Unknown(u8),
}

impl PqScheme {
    /// The scheme a scheme byte names.
    pub const fn from_byte(byte: u8) -> Self {
        match byte {
            1 => Self::Bonsai,
            other => Self::Unknown(other),
        }
    }

    /// The literal scheme byte, which a sender writes after the format byte of the output.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Bonsai => 1,
            Self::Unknown(byte) => byte,
        }
    }
}

/// A post-quantum transparent receiver of format 0: a scheme and the 32-byte commitment that
/// the output paying it carries, held as the 33 bytes of the receiver's data.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PqReceiver([u8; PQ_RECEIVER_BYTES]);

impl PqReceiver {
    /// The receiver naming `scheme` and `commitment`.
    pub fn new(scheme: PqScheme, commitment: [u8; PQ_COMMITMENT_BYTES]) -> Self {
        let mut bytes = [0; PQ_RECEIVER_BYTES];
        bytes[0] = scheme.byte();
        bytes[1..].copy_from_slice(&commitment);
        Self(bytes)
    }

    /// The receiver whose data is `bytes`: the scheme byte, then the commitment.
    pub const fn from_bytes(bytes: [u8; PQ_RECEIVER_BYTES]) -> Self {
        Self(bytes)
    }

    /// The signature scheme the receiver names.
    pub fn scheme(&self) -> PqScheme {
        PqScheme::from_byte(self.0[0])
    }

    /// The commitment the output paying this receiver carries.
    pub fn commitment(&self) -> &[u8; PQ_COMMITMENT_BYTES] {
        self.0[1..]
            .try_into()
            .expect("the receiver holds a commitment after its scheme byte")
    }

    /// The receiver's data, as a Unified Address carries it.
    pub fn as_bytes(&self) -> &[u8; PQ_RECEIVER_BYTES] {
        &self.0
    }
}

impl fmt::Debug for PqReceiver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PqReceiver")
            .field("scheme", &self.scheme())
            .field("commitment", self.commitment())
            .finish()
    }
}

/// The most receivers a [`PqReceivers`] list may hold.
///
/// The cap bounds the item at 2,162,688 bytes, so a list stays well below the longest
/// unified container that the Bech32m encoder writes. A container that also holds other
/// large items needs its own length check.
pub const PQ_RECEIVERS_MAX: usize = 1 << 16;

/// The post-quantum receivers a Revision 2 Unified Incoming Viewing Key carries, in the order
/// of the diversifier indices that select them: from 1 to [`PQ_RECEIVERS_MAX`] distinct
/// receivers.
///
/// A hash-based public key cannot be derived without its secret, so there is no extended
/// public key a watch-only wallet could derive receivers from. The holder of the keys
/// exports the receivers themselves, and a later export appends to the list.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct PqReceivers(Vec<u8>);

impl PqReceivers {
    /// The list holding `receivers` in order, or `None` if it breaks a rule of the list.
    pub fn new(receivers: &[PqReceiver]) -> Option<Self> {
        // Refuse an oversized list before copying it.
        if receivers.len() > PQ_RECEIVERS_MAX {
            return None;
        }
        let data: Vec<u8> = receivers
            .iter()
            .flat_map(|receiver| receiver.as_bytes().iter().copied())
            .collect();
        Self::is_valid(&data).then_some(Self(data))
    }

    /// The list whose item data is `data`, or `None` if it breaks a rule of the list.
    pub fn from_bytes(data: &[u8]) -> Option<Self> {
        Self::is_valid(data).then(|| Self(data.to_vec()))
    }

    /// Whether `data` is the data of a list: from 1 to [`PQ_RECEIVERS_MAX`] concatenated
    /// 33-byte receivers, no two of them equal. Both constructors enforce these rules, so
    /// every list satisfies them.
    ///
    /// A repeated receiver would give one destination two diversifier indices, so a
    /// watch-only wallet could not tell which index a payment went to.
    fn is_valid(data: &[u8]) -> bool {
        if data.is_empty()
            || !data.len().is_multiple_of(PQ_RECEIVER_BYTES)
            || data.len() / PQ_RECEIVER_BYTES > PQ_RECEIVERS_MAX
        {
            return false;
        }
        let mut seen = alloc::collections::BTreeSet::new();
        data.chunks_exact(PQ_RECEIVER_BYTES)
            .all(|receiver| seen.insert(receiver))
    }

    /// The number of receivers. Never zero.
    pub fn len(&self) -> usize {
        self.0.len() / PQ_RECEIVER_BYTES
    }

    /// Always false: a list holds at least one receiver.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// The receiver at diversifier index `index`, or `None` once the list is exhausted.
    pub fn get(&self, index: usize) -> Option<PqReceiver> {
        self.0
            .chunks_exact(PQ_RECEIVER_BYTES)
            .nth(index)
            .map(|bytes| PqReceiver::from_bytes(bytes.try_into().expect("exact chunk")))
    }

    /// The receivers, in index order.
    pub fn iter(&self) -> impl Iterator<Item = PqReceiver> + '_ {
        self.0
            .chunks_exact(PQ_RECEIVER_BYTES)
            .map(|bytes| PqReceiver::from_bytes(bytes.try_into().expect("exact chunk")))
    }

    /// Whether `other` keeps every receiver of this list at its index, as a later export
    /// for the same account must.
    pub fn is_extended_by(&self, other: &Self) -> bool {
        other.0.starts_with(&self.0)
    }

    /// Compares `imported` with this list, which a wallet already holds for an account, as
    /// the wallet must when it imports a list for that account again.
    ///
    /// The comparison covers every index the two lists share, so an equal entry 0 alone
    /// never makes two lists match. An imported list that is a prefix of this one changes
    /// nothing: the wallet keeps every receiver it already watches.
    ///
    /// A matching entry 0 can point the caller to a candidate account, but it proves
    /// nothing. Before it applies [`PqReceiversUpdate::Extended`], the caller must know
    /// from its own account records that both lists belong to one account, and must
    /// authorize the import.
    pub fn import_update(&self, imported: &Self) -> PqReceiversUpdate {
        let held = self.0.chunks_exact(PQ_RECEIVER_BYTES);
        let new = imported.0.chunks_exact(PQ_RECEIVER_BYTES);
        match held.zip(new).position(|(held, new)| held != new) {
            Some(index) => PqReceiversUpdate::Conflict { index },
            None if imported.len() <= self.len() => PqReceiversUpdate::Unchanged,
            None => PqReceiversUpdate::Extended {
                added: imported.len() - self.len(),
            },
        }
    }

    /// The item's data, as a viewing key carries it.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for PqReceivers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// How an imported [`PqReceivers`] list relates to the list a wallet holds for the same
/// account, as [`PqReceivers::import_update`] reports it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqReceiversUpdate {
    /// The imported list equals the held list or is a prefix of it. The wallet keeps the
    /// held list as it is.
    Unchanged,
    /// The imported list holds every held receiver at its index, then `added` more.
    Extended {
        /// The number of receivers the imported list appends.
        added: usize,
    },
    /// The two lists hold different receivers at `index`, the first such index. The
    /// wallet must reject the import.
    Conflict {
        /// The first index at which the lists differ.
        index: usize,
    },
}

/// Typecodes for data items (receivers / viewing keys).
///
/// The derived ordering coincides with ascending typecode value order (the canonical
/// encoding order of the corresponding items) for all values constructible by this
/// crate's parsers, as an `Unknown` typecode never holds a known code's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DataTypecode {
    /// A transparent P2PKH address, FVK, or IVK encoding as specified in [ZIP 316].
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    P2pkh,
    /// In an address, a transparent P2SH address as specified in [ZIP 316].
    ///
    /// In a Revision 2 viewing key, a P2SH viewing key item: the encoding of a [BIP 388]
    /// wallet policy, whose descriptor template and key information vector together
    /// determine the redeem script a P2SH receiver is derived from. Revision 0 assigns
    /// this typecode no meaning in a viewing key.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    /// [BIP 388]: https://github.com/bitcoin/bips/blob/master/bip-0388.mediawiki
    P2sh,
    /// A Sapling raw address, FVK, or IVK encoding as specified in [ZIP 316].
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    Sapling,
    /// An Orchard raw address, FVK, or IVK encoding as specified in [ZIP 316].
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    Orchard,
    /// A post-quantum transparent receiver of output format 0: a scheme byte and a 32-byte
    /// commitment to the script that may spend the output.
    ///
    /// In a Revision 2 incoming viewing key, a list of such receivers. A full viewing key may
    /// not carry this typecode.
    PqTransparent,
    /// An unknown data typecode.
    Unknown(u32),
}

impl DataTypecode {
    pub fn is_transparent(&self) -> bool {
        // A PQ receiver is transparent: it has the on-chain visibility of any transparent
        // output, so an address offering nothing else is still a transparent-only address and
        // is rejected as one under Revision 0. That is what makes `ParseError::OnlyTransparent`
        // reachable for a PQ-only Revision 0 address.
        matches!(
            self,
            DataTypecode::P2pkh | DataTypecode::P2sh | DataTypecode::PqTransparent
        )
    }

    pub fn preference_order(a: &Self, b: &Self) -> cmp::Ordering {
        use DataTypecode::*;
        match (a, b) {
            (Orchard, Orchard)
            | (Sapling, Sapling)
            | (PqTransparent, PqTransparent)
            | (P2sh, P2sh)
            | (P2pkh, P2pkh) => cmp::Ordering::Equal,

            (Unknown(a), Unknown(b)) => b.cmp(a),

            (Orchard, _) => cmp::Ordering::Less,
            (_, Orchard) => cmp::Ordering::Greater,

            (Sapling, _) => cmp::Ordering::Less,
            (_, Sapling) => cmp::Ordering::Greater,

            // A PQ receiver outranks legacy transparent, being strictly stronger
            // authorization, and ranks below both shielded pools, being transparent. The PQ
            // companion rule forbids P2PKH, P2SH and Sapling beside it, so in an address the
            // order is Orchard, then this receiver, then any unknown receivers.
            (PqTransparent, _) => cmp::Ordering::Less,
            (_, PqTransparent) => cmp::Ordering::Greater,

            (P2sh, _) => cmp::Ordering::Less,
            (_, P2sh) => cmp::Ordering::Greater,

            (P2pkh, _) => cmp::Ordering::Less,
            (_, P2pkh) => cmp::Ordering::Greater,
        }
    }
}

impl From<DataTypecode> for u32 {
    fn from(t: DataTypecode) -> Self {
        match t {
            DataTypecode::P2pkh => 0x00,
            DataTypecode::P2sh => 0x01,
            DataTypecode::Sapling => 0x02,
            DataTypecode::Orchard => 0x03,
            DataTypecode::PqTransparent => PQ_FORMAT_0_TYPECODE,
            DataTypecode::Unknown(tc) => tc,
        }
    }
}

/// Typecodes for metadata items (0xC0..=0xFC).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MetadataTypecode {
    /// Expiry height (typecode 0xE0). 4-byte little-endian block height.
    ExpiryHeight,
    /// Expiry time (typecode 0xE1). 8-byte little-endian Unix timestamp.
    ExpiryTime,
    /// An unknown metadata typecode.
    Unknown(u32),
}

impl MetadataTypecode {
    /// Returns whether [ZIP 316] requires a reader to understand a metadata item of this
    /// type. A reader that does not understand such an item must reject the container
    /// that holds it, so the item cannot be dropped without changing the meaning of the
    /// container.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn is_must_understand(&self) -> bool {
        u32::from(*self) >= MUST_UNDERSTAND_METADATA_MIN
    }
}

impl From<MetadataTypecode> for u32 {
    fn from(t: MetadataTypecode) -> Self {
        match t {
            MetadataTypecode::ExpiryHeight => 0xE0,
            MetadataTypecode::ExpiryTime => 0xE1,
            MetadataTypecode::Unknown(tc) => tc,
        }
    }
}

/// The known Receiver and Viewing Key types.
///
/// This typecode covers both data items (receivers, viewing keys) and metadata items
/// as defined in [ZIP 316](https://zips.z.cash/zip-0316).
///
/// The typecodes `0xFFFA..=0xFFFF` reserved for experiments are currently not
/// distinguished from unknown values, and will be parsed as [`Typecode::Data`]`(`[`DataTypecode::Unknown`]`)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Typecode {
    /// A data item (receiver or viewing key).
    Data(DataTypecode),
    /// A metadata item.
    Metadata(MetadataTypecode),
}

// Convenience associated constants for backward compatibility.
impl Typecode {
    /// P2PKH data typecode.
    pub const P2PKH: Typecode = Typecode::Data(DataTypecode::P2pkh);
    /// P2SH data typecode.
    pub const P2SH: Typecode = Typecode::Data(DataTypecode::P2sh);
    /// Sapling data typecode.
    pub const SAPLING: Typecode = Typecode::Data(DataTypecode::Sapling);
    /// Orchard data typecode.
    pub const ORCHARD: Typecode = Typecode::Data(DataTypecode::Orchard);
}

impl From<DataTypecode> for Typecode {
    fn from(tc: DataTypecode) -> Self {
        Typecode::Data(tc)
    }
}

impl From<MetadataTypecode> for Typecode {
    fn from(tc: MetadataTypecode) -> Self {
        Typecode::Metadata(tc)
    }
}

/// Boundary between "SHOULD-understand" (unknown) metadata and "MUST-understand" metadata.
const MUST_UNDERSTAND_METADATA_MIN: u32 = 0xE0;
/// Maximum metadata typecode value. Values >= 0xFD are reserved.
const METADATA_TYPECODE_MAX: u32 = 0xFC;
/// Minimum metadata typecode value.
const METADATA_TYPECODE_MIN: u32 = 0xC0;

impl Typecode {
    /// Returns the numeric typecode value.
    pub fn typecode_value(&self) -> u32 {
        match self {
            Typecode::Data(tc) => u32::from(*tc),
            Typecode::Metadata(tc) => u32::from(*tc),
        }
    }

    pub fn preference_order(a: &Self, b: &Self) -> cmp::Ordering {
        match (a, b) {
            // Data items always have preference over metadata.
            (Typecode::Data(_), Typecode::Metadata(_)) => cmp::Ordering::Less,
            (Typecode::Metadata(_), Typecode::Data(_)) => cmp::Ordering::Greater,

            // Metadata items: order by typecode.
            (Typecode::Metadata(a), Typecode::Metadata(b)) => u32::from(*a).cmp(&u32::from(*b)),

            // Data items: known items in priority order.
            (Typecode::Data(a), Typecode::Data(b)) => DataTypecode::preference_order(a, b),
        }
    }

    pub fn encoding_order(a: &Self, b: &Self) -> cmp::Ordering {
        a.typecode_value().cmp(&b.typecode_value())
    }

    pub fn is_transparent_data(&self) -> bool {
        match self {
            Typecode::Data(tc) => tc.is_transparent(),
            Typecode::Metadata(_) => false,
        }
    }
}

impl TryFrom<u32> for Typecode {
    type Error = ParseError;

    fn try_from(typecode: u32) -> Result<Self, Self::Error> {
        match typecode {
            0x00 => Ok(Typecode::Data(DataTypecode::P2pkh)),
            0x01 => Ok(Typecode::Data(DataTypecode::P2sh)),
            0x02 => Ok(Typecode::Data(DataTypecode::Sapling)),
            0x03 => Ok(Typecode::Data(DataTypecode::Orchard)),
            PQ_FORMAT_0_TYPECODE => Ok(Typecode::Data(DataTypecode::PqTransparent)),
            0x05..=0xBF => Ok(Typecode::Data(DataTypecode::Unknown(typecode))),
            tc @ METADATA_TYPECODE_MIN..=METADATA_TYPECODE_MAX => {
                match tc {
                    0xE0 => Ok(Typecode::Metadata(MetadataTypecode::ExpiryHeight)),
                    0xE1 => Ok(Typecode::Metadata(MetadataTypecode::ExpiryTime)),
                    // 0xC0..=0xDF: unknown SHOULD-understand metadata
                    // 0xE2..=0xFC: unknown MUST-understand metadata
                    _ => Ok(Typecode::Metadata(MetadataTypecode::Unknown(tc))),
                }
            }
            0xFD..=0x02000000 => Ok(Typecode::Data(DataTypecode::Unknown(typecode))),
            0x02000001..=u32::MAX => Err(ParseError::InvalidTypecodeValue(u64::from(typecode))),
        }
    }
}

impl From<Typecode> for u32 {
    fn from(t: Typecode) -> Self {
        t.typecode_value()
    }
}

impl TryFrom<Typecode> for usize {
    type Error = TryFromIntError;
    fn try_from(t: Typecode) -> Result<Self, Self::Error> {
        u32::from(t).try_into()
    }
}

/// A parsed metadata item.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MetadataItem {
    /// An expiry height, encoded as a 4-byte little-endian block height.
    ExpiryHeight(u32),
    /// An expiry time, encoded as an 8-byte little-endian Unix timestamp.
    ExpiryTime(u64),
    /// An unknown metadata item.
    Unknown { typecode: u32, data: Vec<u8> },
}

impl MetadataItem {
    /// Returns the typecode for this metadata item.
    pub fn typecode(&self) -> MetadataTypecode {
        match self {
            MetadataItem::ExpiryHeight(_) => MetadataTypecode::ExpiryHeight,
            MetadataItem::ExpiryTime(_) => MetadataTypecode::ExpiryTime,
            MetadataItem::Unknown { typecode, .. } => MetadataTypecode::Unknown(*typecode),
        }
    }

    /// Returns the raw data bytes for this metadata item.
    pub fn data(&self) -> Vec<u8> {
        match self {
            MetadataItem::ExpiryHeight(h) => h.to_le_bytes().to_vec(),
            MetadataItem::ExpiryTime(t) => t.to_le_bytes().to_vec(),
            MetadataItem::Unknown { data, .. } => data.clone(),
        }
    }

    /// Returns the combined typecode for this metadata item.
    pub fn combined_typecode(&self) -> Typecode {
        Typecode::Metadata(self.typecode())
    }
}

/// An item within a unified container, which can be either a data item or a metadata item.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Uitem<T> {
    /// A data item (receiver or viewing key).
    Data(T),
    /// A metadata item.
    Metadata(MetadataItem),
}

impl<T: private::SealedItem> Uitem<T> {
    /// Compares items by the canonical encoding order of a unified container:
    /// ascending typecode value, with ties broken by the raw item data.
    pub(crate) fn encoding_order(a: &Self, b: &Self) -> cmp::Ordering {
        fn typecode_value<T: private::SealedItem>(item: &Uitem<T>) -> u32 {
            match item {
                Uitem::Data(d) => u32::from(d.typecode()),
                Uitem::Metadata(m) => u32::from(m.typecode()),
            }
        }

        typecode_value(a)
            .cmp(&typecode_value(b))
            .then_with(|| match (a, b) {
                (Uitem::Data(a), Uitem::Data(b)) => a.data().cmp(b.data()),
                (Uitem::Metadata(a), Uitem::Metadata(b)) => a.data().cmp(&b.data()),
                // The typecode ranges for data and metadata items are disjoint, so
                // items with equal typecodes are of the same kind.
                _ => cmp::Ordering::Equal,
            })
    }
}

/// The kinds of unified viewing key container in which a P2SH viewing key item can
/// occur, determining the multipath notation its descriptor template must use.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum P2shItemKind {
    /// An item in a Unified Full Viewing Key, whose descriptor template must use the
    /// `/**` multipath notation for each key placeholder.
    FullViewing,
    /// An item in a Unified Incoming Viewing Key, whose descriptor template must use the
    /// `/*` notation for each key placeholder.
    IncomingViewing,
}

/// Errors in the structure of a ZIP 316 Revision 2 P2SH viewing key item.
///
/// The item payload encodes a [BIP 388] wallet policy: a descriptor template followed by
/// a vector of key information entries. Only the structure of the payload is validated;
/// full validation of the descriptor template against the BIP 388 grammar is the
/// responsibility of consumers that interpret the policy.
///
/// [BIP 388]: https://github.com/bitcoin/bips/blob/master/bip-0388.mediawiki
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum P2shItemError {
    /// The item payload is not a well-formed encoding of a descriptor template and key
    /// information vector.
    Malformed,
    /// The descriptor template is not US-ASCII.
    TemplateEncoding,
    /// The key placeholders in the descriptor template do not correspond one-to-one
    /// with the entries of the key information vector.
    PlaceholderCount {
        /// The number of `@N` key placeholders in the descriptor template.
        placeholders: usize,
        /// The number of entries in the key information vector.
        keys: usize,
    },
    /// A key placeholder is not followed by the multipath notation required for the
    /// containing key kind (`/**` in a UFVK, `/*` in a UIVK).
    Multipath,
}

impl fmt::Display for P2shItemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            P2shItemError::Malformed => {
                write!(f, "malformed wallet policy container encoding")
            }
            P2shItemError::TemplateEncoding => {
                write!(f, "descriptor template is not US-ASCII")
            }
            P2shItemError::PlaceholderCount { placeholders, keys } => {
                write!(
                    f,
                    "template has {placeholders} key placeholders but {keys} key entries"
                )
            }
            P2shItemError::Multipath => {
                write!(
                    f,
                    "a key placeholder does not use the required multipath notation"
                )
            }
        }
    }
}

#[cfg(feature = "std")]
impl Error for P2shItemError {}

/// An error while attempting to parse a string as a Zcash address.
#[derive(Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The unified container contains both P2PKH and P2SH items.
    BothP2phkAndP2sh,
    /// A unified container with a post-quantum item (`0x04`) contains a P2PKH (`0x00`),
    /// P2SH (`0x01`) or Sapling (`0x02`) item.
    InvalidPqCompanion(DataTypecode),
    /// A Unified Full Viewing Key contains a post-quantum item (`0x04`), which no full
    /// viewing key may carry.
    PqItemInFullViewingKey,
    /// The unified container contains a duplicated typecode.
    DuplicateTypecode(Typecode),
    /// The parsed typecode exceeds the maximum allowed CompactSize value.
    InvalidTypecodeValue(u64),
    /// The string is an invalid encoding.
    InvalidEncoding(String),
    /// The items in the unified container are not in typecode order.
    InvalidTypecodeOrder,
    /// The unified container only contains transparent items.
    OnlyTransparent,
    /// The string is not Bech32m encoded, and so cannot be a unified address.
    NotUnified,
    /// The Bech32m string has an unrecognized human-readable prefix.
    UnknownPrefix(String),
    /// A MUST-understand metadata typecode was encountered that this implementation
    /// does not recognize.
    NotUnderstood(u32),
    /// A transparent receiver was found in a Revision 2 Unified Address.
    TransparentReceiverInR2Address,
    /// The unified container has no data items.
    NoDataItems,
    /// A metadata item has an invalid length.
    InvalidMetadataLength {
        typecode: u32,
        expected: usize,
        actual: usize,
    },
    /// A P2SH viewing key item is structurally invalid.
    InvalidP2shItem(P2shItemError),
    /// An item has a typecode that the container's revision does not define.
    NotDefinedInRevision {
        typecode: Typecode,
        revision: Revision,
    },
    /// The raw encoding of the container plus its 16 bytes of padding has this length in
    /// bytes, which is outside the range F4Jumble accepts (38 to 4,194,368 bytes).
    InvalidEncodedLength(usize),
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::BothP2phkAndP2sh => write!(f, "UA contains both P2PKH and P2SH items"),
            ParseError::InvalidPqCompanion(dt) => write!(
                f,
                "unified container with a post-quantum item cannot contain data typecode 0x{:02X}",
                u32::from(*dt)
            ),
            ParseError::PqItemInFullViewingKey => write!(
                f,
                "a unified full viewing key cannot contain a post-quantum item"
            ),
            ParseError::DuplicateTypecode(c) => write!(f, "Duplicate typecode {}", u32::from(*c)),
            ParseError::InvalidTypecodeValue(v) => write!(f, "Typecode value out of range {v}"),
            ParseError::InvalidEncoding(msg) => write!(f, "Invalid encoding: {msg}"),
            ParseError::InvalidTypecodeOrder => write!(f, "Items are out of order."),
            ParseError::OnlyTransparent => write!(f, "UA only contains transparent items"),
            ParseError::NotUnified => write!(f, "Address is not Bech32m encoded"),
            ParseError::UnknownPrefix(s) => {
                write!(f, "Unrecognized Bech32m human-readable prefix: {s}")
            }
            ParseError::NotUnderstood(tc) => {
                write!(
                    f,
                    "MUST-understand metadata typecode 0x{tc:02X} not recognized"
                )
            }
            ParseError::TransparentReceiverInR2Address => {
                write!(
                    f,
                    "Transparent receivers are not permitted in Revision 2 Unified Addresses"
                )
            }
            ParseError::NoDataItems => {
                write!(f, "Unified container has no data items")
            }
            ParseError::InvalidMetadataLength {
                typecode,
                expected,
                actual,
            } => {
                write!(
                    f,
                    "Metadata typecode 0x{typecode:02X} has invalid length: expected {expected}, got {actual}"
                )
            }
            ParseError::InvalidP2shItem(e) => {
                write!(f, "Invalid P2SH viewing key item: {e}")
            }
            ParseError::InvalidEncodedLength(length) => {
                write!(
                    f,
                    "Padded unified encoding of {length} bytes is outside the range {}..={} that F4Jumble accepts",
                    f4jumble::VALID_LENGTH.start(),
                    f4jumble::VALID_LENGTH.end()
                )
            }
            ParseError::NotDefinedInRevision { typecode, revision } => {
                write!(
                    f,
                    "Typecode 0x{:02X} is not defined in unified container revision {revision:?}",
                    typecode.typecode_value()
                )
            }
        }
    }
}

#[cfg(feature = "std")]
impl Error for ParseError {}

pub(crate) mod private {
    use alloc::borrow::ToOwned;
    use alloc::vec::Vec;
    use core::cmp;
    use core::convert::{TryFrom, TryInto};
    use corez::io::Write;

    use super::{
        METADATA_TYPECODE_MAX, METADATA_TYPECODE_MIN, MUST_UNDERSTAND_METADATA_MIN, MetadataItem,
        MetadataTypecode, PADDING_LEN, PQ_FORBIDDEN_COMPANIONS, ParseError, Typecode, Uitem,
        f4jumble,
    };
    use crate::unified::Revision;
    use zcash_protocol::consensus::NetworkType;
    use zcash_protocol::encoding::{CompactSize, MAX_COMPACT_SIZE};

    /// A raw address or viewing key (data item).
    pub trait SealedItem: Clone {
        fn parse(typecode: super::DataTypecode, data: &[u8]) -> Result<Self, ParseError>;
        fn typecode(&self) -> super::DataTypecode;
        fn data(&self) -> &[u8];

        fn preference_order(a: &Self, b: &Self) -> cmp::Ordering {
            match super::DataTypecode::preference_order(&a.typecode(), &b.typecode()) {
                cmp::Ordering::Equal => a.data().cmp(b.data()),
                res => res,
            }
        }

        fn encoding_order(a: &Self, b: &Self) -> cmp::Ordering {
            match u32::from(a.typecode()).cmp(&u32::from(b.typecode())) {
                cmp::Ordering::Equal => a.data().cmp(b.data()),
                res => res,
            }
        }

        fn write_raw_encoding<W: Write>(&self, mut writer: W) -> corez::io::Result<()> {
            let data = self.data();
            CompactSize::write(
                &mut writer,
                <u32>::from(self.typecode())
                    .try_into()
                    .expect("a typecode fits in a usize"),
            )?;
            CompactSize::write(&mut writer, data.len())?;
            writer.write_all(data)
        }
    }

    /// Write a metadata item's raw encoding.
    fn write_metadata_raw_encoding<W: Write>(
        item: &MetadataItem,
        mut writer: W,
    ) -> corez::io::Result<()> {
        let tc_val: u32 = item.typecode().into();
        let data = item.data();
        CompactSize::write(
            &mut writer,
            tc_val.try_into().expect("a typecode fits in a usize"),
        )?;
        CompactSize::write(&mut writer, data.len())?;
        writer.write_all(&data)
    }

    /// A Unified Container containing addresses or viewing keys.
    pub trait SealedContainer: super::Container + core::marker::Sized {
        const MAINNET: &'static str;
        const TESTNET: &'static str;
        const REGTEST: &'static str;

        const MAINNET_R2: &'static str;
        const TESTNET_R2: &'static str;
        const REGTEST_R2: &'static str;

        /// HRP constants for transparent-including R2 addresses.
        /// For non-address containers (UVKs), these are set to the same values as
        /// the R2 constants since the distinction does not apply.
        const MAINNET_R2_TI: &'static str;
        const TESTNET_R2_TI: &'static str;
        const REGTEST_R2_TI: &'static str;

        /// Whether this container type is an Address container (as opposed to a viewing key).
        const IS_ADDRESS: bool;

        /// Implementations of this method should act as unchecked constructors
        /// of the container type; the caller is guaranteed to check the
        /// general invariants that apply to all unified containers.
        fn from_inner(revision: Revision, items: Vec<Uitem<Self::Item>>) -> Self;

        fn network_hrp(
            network: &NetworkType,
            revision: Revision,
            has_transparent: bool,
        ) -> &'static str {
            match (network, revision) {
                (NetworkType::Main, Revision::R0) => Self::MAINNET,
                (NetworkType::Test, Revision::R0) => Self::TESTNET,
                (NetworkType::Regtest, Revision::R0) => Self::REGTEST,
                (NetworkType::Main, Revision::R2) => {
                    if Self::IS_ADDRESS && has_transparent {
                        Self::MAINNET_R2_TI
                    } else {
                        Self::MAINNET_R2
                    }
                }
                (NetworkType::Test, Revision::R2) => {
                    if Self::IS_ADDRESS && has_transparent {
                        Self::TESTNET_R2_TI
                    } else {
                        Self::TESTNET_R2
                    }
                }
                (NetworkType::Regtest, Revision::R2) => {
                    if Self::IS_ADDRESS && has_transparent {
                        Self::REGTEST_R2_TI
                    } else {
                        Self::REGTEST_R2
                    }
                }
            }
        }

        fn hrp_network(hrp: &str) -> Option<(NetworkType, Revision)> {
            if hrp == Self::MAINNET {
                Some((NetworkType::Main, Revision::R0))
            } else if hrp == Self::TESTNET {
                Some((NetworkType::Test, Revision::R0))
            } else if hrp == Self::REGTEST {
                Some((NetworkType::Regtest, Revision::R0))
            } else if hrp == Self::MAINNET_R2 {
                Some((NetworkType::Main, Revision::R2))
            } else if hrp == Self::TESTNET_R2 {
                Some((NetworkType::Test, Revision::R2))
            } else if hrp == Self::REGTEST_R2 {
                Some((NetworkType::Regtest, Revision::R2))
            } else if hrp == Self::MAINNET_R2_TI {
                Some((NetworkType::Main, Revision::R2))
            } else if hrp == Self::TESTNET_R2_TI {
                Some((NetworkType::Test, Revision::R2))
            } else if hrp == Self::REGTEST_R2_TI {
                Some((NetworkType::Regtest, Revision::R2))
            } else {
                None
            }
        }

        fn write_raw_encoding<W: Write>(&self, mut writer: W) -> corez::io::Result<()> {
            for item in self.items_as_parsed() {
                match item {
                    Uitem::Data(data_item) => data_item.write_raw_encoding(&mut writer)?,
                    Uitem::Metadata(meta_item) => {
                        write_metadata_raw_encoding(meta_item, &mut writer)?;
                    }
                }
            }
            Ok(())
        }

        /// Returns the jumbled padded raw encoding of this Unified Address or viewing key.
        fn to_jumbled_bytes(&self, hrp: &str) -> Vec<u8> {
            assert!(hrp.len() <= PADDING_LEN);

            let mut padded = Vec::new();
            self.write_raw_encoding(&mut padded)
                .expect("writing to a Vec cannot fail");

            let mut padding = [0u8; PADDING_LEN];
            padding[0..hrp.len()].copy_from_slice(hrp.as_bytes());
            padded
                .write_all(&padding)
                .expect("writing to a Vec cannot fail");

            // `try_from_items_internal` rejects every container whose padded encoding is
            // outside `f4jumble::VALID_LENGTH`.
            f4jumble::f4jumble(&padded)
                .expect("the padded encoding of a unified container has a valid F4Jumble length")
        }

        /// Parse the items of the unified container, returning both data and metadata items.
        fn parse_items<T: Into<Vec<u8>>>(
            hrp: &str,
            buf: T,
            revision: Revision,
        ) -> Result<Vec<Uitem<Self::Item>>, ParseError> {
            fn read_raw_item(
                mut cursor: &mut corez::io::Cursor<&[u8]>,
            ) -> Result<(u32, Vec<u8>), ParseError> {
                let typecode = CompactSize::read(&mut cursor)
                    .map(|v| u32::try_from(v).expect("CompactSize::read enforces MAX_SIZE limit"))
                    .map_err(|e| {
                        ParseError::InvalidEncoding(format!(
                            "Failed to deserialize CompactSize-encoded typecode {e}"
                        ))
                    })?;
                let length = CompactSize::read(&mut cursor).map_err(|e| {
                    ParseError::InvalidEncoding(format!(
                        "Failed to deserialize CompactSize-encoded length {e}"
                    ))
                })?;
                let addr_end = cursor.position().checked_add(length).ok_or_else(|| {
                    ParseError::InvalidEncoding(format!(
                        "Length value {length} caused an overflow error"
                    ))
                })?;
                let buf = cursor.get_ref();
                if (buf.len() as u64) < addr_end {
                    return Err(ParseError::InvalidEncoding(format!(
                        "Truncated: unable to read {length} bytes of item data"
                    )));
                }
                let data = buf[cursor.position() as usize..addr_end as usize].to_vec();
                cursor.set_position(addr_end);
                Ok((typecode, data))
            }

            // Here we allocate if necessary to get a mutable Vec<u8> to unjumble.
            let mut encoded = buf.into();
            f4jumble::f4jumble_inv_mut(&mut encoded[..]).map_err(|e| {
                ParseError::InvalidEncoding(format!("F4Jumble decoding failed: {e}"))
            })?;

            // Validate and strip trailing padding bytes.
            if hrp.len() > 16 {
                return Err(ParseError::InvalidEncoding(
                    "Invalid human-readable part".to_owned(),
                ));
            }
            let mut expected_padding = [0; PADDING_LEN];
            expected_padding[0..hrp.len()].copy_from_slice(hrp.as_bytes());
            let encoded = match encoded.split_at(encoded.len() - PADDING_LEN) {
                (encoded, tail) if tail == expected_padding => Ok(encoded),
                _ => Err(ParseError::InvalidEncoding(
                    "Invalid padding bytes".to_owned(),
                )),
            }?;

            let mut cursor = corez::io::Cursor::new(encoded);
            let mut result = vec![];
            while cursor.position() < encoded.len().try_into().unwrap() {
                let (tc_val, data) = read_raw_item(&mut cursor)?;

                match Typecode::try_from(tc_val)? {
                    Typecode::Data(dtc) => {
                        // ZIP 316 gives Typecode 0x01 no meaning in a Revision 0 viewing
                        // key, so a consumer must treat it as unrecognised instead of as
                        // a P2SH viewing key item. In an address, 0x01 is a P2SH receiver
                        // in every revision.
                        let dtc = if revision == Revision::R0
                            && !Self::IS_ADDRESS
                            && dtc == super::DataTypecode::P2sh
                        {
                            super::DataTypecode::Unknown(u32::from(dtc))
                        } else {
                            dtc
                        };
                        result.push(Uitem::Data(Self::Item::parse(dtc, &data)?));
                    }
                    Typecode::Metadata(mtc) => {
                        result.push(Uitem::Metadata(parse_metadata_item(revision, mtc, data)?));
                    }
                }
            }
            assert_eq!(cursor.position(), u64::try_from(encoded.len()).unwrap());

            Ok(result)
        }

        /// A private function that constructs a unified container with the
        /// specified items, which must be in ascending typecode order.
        fn try_from_items_internal(
            revision: Revision,
            items: Vec<Uitem<Self::Item>>,
        ) -> Result<Self, ParseError> {
            assert!(u32::from(Typecode::P2SH) == u32::from(Typecode::P2PKH) + 1);

            let mut has_data_item = false;
            let mut only_transparent = true;
            let mut prev_code: Option<u32> = None;
            for item in &items {
                let t = match item {
                    Uitem::Data(d) => Typecode::Data(d.typecode()),
                    Uitem::Metadata(m) => m.combined_typecode(),
                };
                // A typecode is encoded as a CompactSize, so it cannot exceed the
                // CompactSize bound.
                if t.typecode_value() > MAX_COMPACT_SIZE {
                    return Err(ParseError::InvalidTypecodeValue(u64::from(
                        t.typecode_value(),
                    )));
                }

                let t_code = Some(t.typecode_value());

                match item {
                    Uitem::Data(d) => {
                        // A decoder classifies a typecode in the metadata range as a
                        // metadata item. A data item with such a typecode would carry
                        // metadata bytes past the metadata rules, so no caller may
                        // construct one.
                        if (METADATA_TYPECODE_MIN..=METADATA_TYPECODE_MAX)
                            .contains(&t.typecode_value())
                        {
                            return Err(ParseError::InvalidEncoding(format!(
                                "Data item typecode {:#x} is inside the metadata range",
                                t.typecode_value()
                            )));
                        }
                        // Revision 0 assigns no meaning to a P2SH viewing key item.
                        if revision == Revision::R0
                            && !Self::IS_ADDRESS
                            && d.typecode() == super::DataTypecode::P2sh
                        {
                            return Err(ParseError::NotDefinedInRevision {
                                typecode: t,
                                revision,
                            });
                        }
                    }
                    Uitem::Metadata(m) => match m.typecode() {
                        // No revision permits a MUST-understand item that this
                        // implementation does not recognize.
                        MetadataTypecode::Unknown(tc) if tc >= MUST_UNDERSTAND_METADATA_MIN => {
                            return Err(ParseError::NotUnderstood(tc));
                        }
                        // Revision 0 defines no MUST-understand metadata items.
                        _ if revision == Revision::R0
                            && t.typecode_value() >= MUST_UNDERSTAND_METADATA_MIN =>
                        {
                            return Err(ParseError::NotDefinedInRevision {
                                typecode: t,
                                revision,
                            });
                        }
                        _ => {}
                    },
                }

                if t_code < prev_code {
                    return Err(ParseError::InvalidTypecodeOrder);
                } else if t_code == prev_code {
                    return Err(ParseError::DuplicateTypecode(t));
                }

                if let Uitem::Data(d) = item {
                    has_data_item = true;
                    let dt = d.typecode();
                    if dt == super::DataTypecode::P2sh
                        && prev_code == Some(u32::from(super::DataTypecode::P2pkh))
                    {
                        return Err(ParseError::BothP2phkAndP2sh);
                    }

                    if !dt.is_transparent() {
                        only_transparent = false;
                    }
                }

                prev_code = t_code;
            }

            // A container of any revision must contain at least one data item; one that
            // holds only metadata items is rejected.
            if !has_data_item {
                return Err(ParseError::NoDataItems);
            }

            // A container with a post-quantum item (0x04) must not hold a P2PKH (0x00),
            // P2SH (0x01) or Sapling (0x02) item. A sender that does not know 0x04 would
            // pay one of those instead, and its funds would lack post-quantum protection.
            // An Orchard item (0x03) is a safe fallback and stays allowed. An item whose
            // typecode this crate does not recognise is ignored, as ZIP 316 requires, so
            // a container that pairs 0x04 with an item defined later still parses. The
            // typecodes are compared by value, because a consumer built without support
            // for a pool carries that pool's item as an opaque item. Metadata is checked
            // independently.
            let has_pq = items.iter().any(|item| {
                matches!(
                    item,
                    Uitem::Data(d) if d.typecode() == super::DataTypecode::PqTransparent
                )
            });
            if has_pq {
                // The post-quantum viewing key item is defined for Revision 2 alone.
                if !Self::IS_ADDRESS && revision == Revision::R0 {
                    return Err(ParseError::NotDefinedInRevision {
                        typecode: Typecode::Data(super::DataTypecode::PqTransparent),
                        revision,
                    });
                }
                for item in &items {
                    if let Uitem::Data(d) = item {
                        let dt = d.typecode();
                        if PQ_FORBIDDEN_COMPANIONS
                            .iter()
                            .any(|forbidden| u32::from(*forbidden) == u32::from(dt))
                        {
                            return Err(ParseError::InvalidPqCompanion(dt));
                        }
                    }
                }
            }

            // A Revision 0 container must also contain at least one shielded item. This
            // requirement is dropped for Revision 2, where the `zu`/`tu` HRP-content
            // rules apply instead; those are enforced in `parse_internal` for decoding,
            // and in `encode` for encoding.
            if revision == Revision::R0 && only_transparent {
                return Err(ParseError::OnlyTransparent);
            }

            let container = Self::from_inner(revision, items);

            // F4Jumble accepts only inputs in `VALID_LENGTH`, and its input is the raw
            // encoding followed by the padding.
            let mut raw = Vec::new();
            container
                .write_raw_encoding(&mut raw)
                .expect("writing to a Vec cannot fail");
            let padded_length = raw.len() + PADDING_LEN;
            if !f4jumble::VALID_LENGTH.contains(&padded_length) {
                return Err(ParseError::InvalidEncodedLength(padded_length));
            }

            Ok(container)
        }

        fn parse_internal<T: Into<Vec<u8>>>(
            hrp: &str,
            buf: T,
            revision: Revision,
        ) -> Result<Self, ParseError> {
            let result = Self::parse_items(hrp, buf, revision)
                .and_then(|items| Self::try_from_items_internal(revision, items))?;

            // Enforce HRP-content consistency for R2 addresses.
            if revision == Revision::R2 && Self::IS_ADDRESS {
                let is_ti_hrp = hrp == Self::MAINNET_R2_TI
                    || hrp == Self::TESTNET_R2_TI
                    || hrp == Self::REGTEST_R2_TI;

                let has_transparent = result
                    .items_as_parsed()
                    .iter()
                    .any(|item| matches!(item, Uitem::Data(d) if d.typecode().is_transparent()));

                // A `zu` address must not contain any transparent receiver. ZIP 316
                // imposes no further constraint on its contents: a `zu` address whose
                // only data item is of an unrecognised type is well-formed. A `tu`
                // address has no additional constraints beyond those enforced by
                // `try_from_items_internal`.
                if !is_ti_hrp && has_transparent {
                    return Err(ParseError::TransparentReceiverInR2Address);
                }
            }

            Ok(result)
        }
    }

    /// Validates the structure of a ZIP 316 Revision 2 P2SH viewing key item payload: a
    /// [BIP 388] wallet policy consisting of a descriptor template and a key information
    /// vector.
    ///
    /// This checks the container framing, that the template is US-ASCII, that the `@N`
    /// key placeholders correspond one-to-one with the key information entries, and that
    /// each placeholder is followed by the multipath prefix `kind` requires (`/**` for a
    /// UFVK, `/*` for a UIVK). Only that prefix is checked; what follows it is not
    /// validated as a BIP 388 path component. This function does not validate the
    /// template against the full BIP 388 descriptor grammar, nor the key material
    /// itself; that is the responsibility of consumers that interpret the policy.
    ///
    /// [BIP 388]: https://github.com/bitcoin/bips/blob/master/bip-0388.mediawiki
    pub(crate) fn validate_p2sh_item(
        kind: super::P2shItemKind,
        data: &[u8],
    ) -> Result<(), super::P2shItemError> {
        use super::{P2shItemError, P2shItemKind};

        /// The length of one key information entry: a 32-byte BIP 32 chain code followed
        /// by a 33-byte SEC1 compressed public key.
        const KEY_INFO_LEN: usize = 65;

        let mut cursor = corez::io::Cursor::new(data);
        let template_len = CompactSize::read(&mut cursor)
            .ok()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(P2shItemError::Malformed)?;
        let template_start = usize::try_from(cursor.position()).expect("cursor fits in usize");
        let template_end = template_start
            .checked_add(template_len)
            .filter(|end| *end <= data.len())
            .ok_or(P2shItemError::Malformed)?;
        let template = &data[template_start..template_end];
        cursor.set_position(template_end as u64);

        let n_keys = CompactSize::read(&mut cursor)
            .ok()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(P2shItemError::Malformed)?;
        let keys_start = usize::try_from(cursor.position()).expect("cursor fits in usize");
        if n_keys
            .checked_mul(KEY_INFO_LEN)
            .and_then(|len| keys_start.checked_add(len))
            != Some(data.len())
        {
            return Err(P2shItemError::Malformed);
        }

        if !template.is_ascii() {
            return Err(P2shItemError::TemplateEncoding);
        }

        // Check that the `@N` key placeholders reference each key information entry
        // exactly once, and that each uses the required multipath notation.
        let mut placeholders = 0usize;
        let mut seen = alloc::vec![false; n_keys];
        let mut i = 0;
        while i < template.len() {
            if template[i] != b'@' {
                i += 1;
                continue;
            }
            let digits_start = i + 1;
            let digits_end = template[digits_start..]
                .iter()
                .position(|b| !b.is_ascii_digit())
                .map(|n| digits_start + n)
                .unwrap_or(template.len());
            let index: usize = core::str::from_utf8(&template[digits_start..digits_end])
                .ok()
                .filter(|s| !s.is_empty())
                .and_then(|s| s.parse().ok())
                .ok_or(P2shItemError::Malformed)?;
            if index >= n_keys || seen[index] {
                return Err(P2shItemError::PlaceholderCount {
                    placeholders: placeholders + 1,
                    keys: n_keys,
                });
            }
            seen[index] = true;
            placeholders += 1;

            let suffix = &template[digits_end..];
            let multipath_ok = match kind {
                P2shItemKind::FullViewing => suffix.starts_with(b"/**"),
                P2shItemKind::IncomingViewing => {
                    suffix.starts_with(b"/*") && !suffix.starts_with(b"/**")
                }
            };
            if !multipath_ok {
                return Err(P2shItemError::Multipath);
            }
            i = digits_end;
        }
        if placeholders != n_keys {
            return Err(P2shItemError::PlaceholderCount {
                placeholders,
                keys: n_keys,
            });
        }

        Ok(())
    }

    /// Parses a metadata item, enforcing the MUST-understand rules for the container's
    /// revision.
    fn parse_metadata_item(
        revision: Revision,
        typecode: MetadataTypecode,
        data: Vec<u8>,
    ) -> Result<MetadataItem, ParseError> {
        let tc_val = u32::from(typecode);
        // A Revision 0 container must not contain any metadata item in the
        // MUST-understand range.
        if revision == Revision::R0 && tc_val >= MUST_UNDERSTAND_METADATA_MIN {
            return Err(ParseError::NotUnderstood(tc_val));
        }
        match typecode {
            MetadataTypecode::ExpiryHeight => {
                let data: [u8; 4] =
                    data.as_slice()
                        .try_into()
                        .map_err(|_| ParseError::InvalidMetadataLength {
                            typecode: tc_val,
                            expected: 4,
                            actual: data.len(),
                        })?;
                Ok(MetadataItem::ExpiryHeight(u32::from_le_bytes(data)))
            }
            MetadataTypecode::ExpiryTime => {
                let data: [u8; 8] =
                    data.as_slice()
                        .try_into()
                        .map_err(|_| ParseError::InvalidMetadataLength {
                            typecode: tc_val,
                            expected: 8,
                            actual: data.len(),
                        })?;
                Ok(MetadataItem::ExpiryTime(u64::from_le_bytes(data)))
            }
            MetadataTypecode::Unknown(tc) if tc >= MUST_UNDERSTAND_METADATA_MIN => {
                // An item in the MUST-understand range that this implementation does not
                // recognize renders the whole container unsupported.
                Err(ParseError::NotUnderstood(tc))
            }
            MetadataTypecode::Unknown(tc) => Ok(MetadataItem::Unknown { typecode: tc, data }),
        }
    }
}

use private::SealedItem;

/// The bech32m checksum algorithm, defined in [BIP-350], extended to allow all lengths
/// supported by [ZIP 316].
///
/// [BIP-350]: https://github.com/bitcoin/bips/blob/master/bip-0350.mediawiki
/// [ZIP 316]: https://zips.z.cash/zip-0316#solution
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Bech32mZip316 {}
impl Checksum for Bech32mZip316 {
    type MidstateRepr = <Bech32m as Checksum>::MidstateRepr;
    // l^MAX from ZIP 316.
    const CODE_LENGTH: usize = 4194368;
    const CHECKSUM_LENGTH: usize = Bech32m::CHECKSUM_LENGTH;
    const GENERATOR_SH: [u32; 5] = Bech32m::GENERATOR_SH;
    const TARGET_RESIDUE: u32 = Bech32m::TARGET_RESIDUE;
}

/// Trait providing common encoding and decoding logic for Unified containers.
pub trait Encoding: private::SealedContainer {
    /// Constructs a value of a unified container type from a vector of items,
    /// sorted according to typecode as specified in ZIP 316.
    ///
    /// A caller may preserve a post-quantum data item as opaque bytes. Its numeric
    /// typecode determines how to parse and validate it, just as it does on the wire.
    /// A data item whose numeric typecode is in the metadata range (`0xC0..=0xFC`) is
    /// rejected, because a decoder reads that typecode as a metadata item.
    /// This function will return an error if ZIP 316 invariants are violated.
    fn try_from_items(
        revision: Revision,
        mut items: Vec<Uitem<Self::Item>>,
    ) -> Result<Self, ParseError> {
        for item in &mut items {
            match item {
                Uitem::Data(d) if d.typecode() == DataTypecode::Unknown(PQ_FORMAT_0_TYPECODE) => {
                    *d = Self::Item::parse(DataTypecode::PqTransparent, d.data())?;
                }
                Uitem::Metadata(MetadataItem::Unknown { typecode, .. })
                    if !(METADATA_TYPECODE_MIN..=METADATA_TYPECODE_MAX).contains(typecode) =>
                {
                    return Err(ParseError::InvalidEncoding(format!(
                        "Typecode {typecode:#x} is outside the metadata range"
                    )));
                }
                _ => {}
            }
        }
        items.sort_unstable_by(Uitem::encoding_order);
        Self::try_from_items_internal(revision, items)
    }

    /// Decodes a unified container from its string representation, preserving
    /// the order of its components so that it correctly obeys round-trip
    /// serialization invariants.
    fn decode(s: &str) -> Result<(NetworkType, Revision, Self), ParseError> {
        if let Ok(parsed) = CheckedHrpstring::new::<Bech32mZip316>(s) {
            let hrp = parsed.hrp();
            let hrp = hrp.as_str();
            // validate that the HRP corresponds to a known network.
            let (net, revision) =
                Self::hrp_network(hrp).ok_or_else(|| ParseError::UnknownPrefix(hrp.to_string()))?;

            let data = parsed.byte_iter().collect::<Vec<_>>();

            Self::parse_internal(hrp, data, revision).map(|value| (net, revision, value))
        } else {
            Err(ParseError::NotUnified)
        }
    }

    /// Encodes the contents of the unified container to its string representation
    /// using the correct constants for the specified network, preserving the
    /// ordering of the contained items such that it correctly obeys round-trip
    /// serialization invariants.
    fn encode(&self, network: &NetworkType) -> String {
        let has_transparent = Self::IS_ADDRESS
            && self
                .items_as_parsed()
                .iter()
                .any(|item| matches!(item, Uitem::Data(d) if d.typecode().is_transparent()));
        let hrp = Self::network_hrp(network, self.revision(), has_transparent);
        bech32::encode::<Bech32mZip316>(Hrp::parse_unchecked(hrp), &self.to_jumbled_bytes(hrp))
            .expect("F4Jumble ensures length is short enough by construction")
    }
}

/// Trait for Unified containers, that exposes the items within them.
pub trait Container {
    /// The type of data item in this unified container.
    type Item: Item;

    /// Returns the revision of the unified encoding.
    fn revision(&self) -> Revision;

    /// Returns the data items contained within this container, sorted in preference order.
    fn items(&self) -> Vec<Self::Item> {
        let mut items: Vec<_> = self
            .items_as_parsed()
            .iter()
            .filter_map(|item| match item {
                Uitem::Data(d) => Some(d.clone()),
                Uitem::Metadata(_) => None,
            })
            .collect();
        items.sort_unstable_by(Self::Item::preference_order);
        items
    }

    /// Returns all items (data and metadata) in the order they were parsed from the
    /// string encoding.
    fn items_as_parsed(&self) -> &[Uitem<Self::Item>];

    /// Returns just the metadata items from this container.
    fn metadata_items(&self) -> Vec<&MetadataItem> {
        self.items_as_parsed()
            .iter()
            .filter_map(|item| match item {
                Uitem::Metadata(m) => Some(m),
                Uitem::Data(_) => None,
            })
            .collect()
    }
}

/// Trait for unified items, exposing specific methods on them.
pub trait Item: SealedItem {
    /// Returns the opaque typed encoding of this item.
    ///
    /// This is the same encoding used internally by [`Encoding::encode`].
    /// This API is for advanced usage; in most cases you should not depend
    /// on the typed encoding of items.
    fn typed_encoding(&self) -> Vec<u8> {
        let mut ret = vec![];
        self.write_raw_encoding(&mut ret)
            .expect("writing to a Vec cannot fail");
        ret
    }
}

impl<T: SealedItem> Item for T {}

#[cfg(test)]
mod tests {
    use super::{
        METADATA_TYPECODE_MAX, METADATA_TYPECODE_MIN, MUST_UNDERSTAND_METADATA_MIN,
        MetadataTypecode, Typecode,
    };

    /// A PQ receiver makes an address transparent-including, so it encodes as `tu`.
    #[test]
    fn pq_receiver_is_transparent() {
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, PqReceiver, PqScheme, Revision, Uitem};
        use crate::unified::{Address, address::Receiver};

        let pq = Address::try_from_items(
            Revision::R2,
            vec![Uitem::Data(Receiver::PqTransparent(PqReceiver::new(
                PqScheme::Bonsai,
                [2; 32],
            )))],
        )
        .unwrap();
        let encoded = pq.encode(&NetworkType::Main);
        assert!(encoded.starts_with("tu1"), "{encoded}");
        assert_eq!(
            Address::decode(&encoded),
            Ok((NetworkType::Main, Revision::R2, pq))
        );
    }

    #[test]
    fn opaque_pq_address_items_follow_receiver_rules() {
        use super::{
            Address, DataTypecode, Encoding, PQ_FORMAT_0_TYPECODE, ParseError, PqReceiver,
            Receiver, Revision, Uitem,
        };
        use alloc::vec;

        let opaque = |bytes| {
            Uitem::Data(Receiver::Unknown {
                typecode: PQ_FORMAT_0_TYPECODE,
                data: bytes,
            })
        };
        let receiver = PqReceiver::from_bytes([7; 33]);
        assert_eq!(
            Address::try_from_items(Revision::R2, vec![opaque(receiver.as_bytes().to_vec())]),
            Address::try_from_items(
                Revision::R2,
                vec![Uitem::Data(Receiver::PqTransparent(receiver))]
            ),
        );
        assert!(matches!(
            Address::try_from_items(Revision::R2, vec![opaque(vec![1; 32])]),
            Err(ParseError::InvalidEncoding(_))
        ));
        assert_eq!(
            Address::try_from_items(
                Revision::R2,
                vec![
                    Uitem::Data(Receiver::Sapling([3; 43])),
                    opaque(receiver.as_bytes().to_vec()),
                ]
            ),
            Err(ParseError::InvalidPqCompanion(DataTypecode::Sapling))
        );
    }

    #[test]
    fn data_typecodes_cannot_be_supplied_as_metadata() {
        use super::{
            Address, Encoding, MetadataItem, PQ_FORMAT_0_TYPECODE, ParseError, Receiver, Revision,
            Uitem,
        };
        use alloc::vec;

        for typecode in [0x02, PQ_FORMAT_0_TYPECODE, 0xfd] {
            let items = vec![
                Uitem::Data(Receiver::Orchard([3; 43])),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode,
                    data: vec![1; 33],
                }),
            ];
            assert!(matches!(
                Address::try_from_items(Revision::R2, items),
                Err(ParseError::InvalidEncoding(_))
            ));
        }
    }

    /// A decoder reads a typecode in `0xC0..=0xFC` as a metadata item. A data item with
    /// such a typecode would carry expiry or MUST-understand bytes past the metadata
    /// rules, so no container type accepts one, with or without a post-quantum item.
    #[test]
    fn metadata_typecodes_cannot_be_supplied_as_data() {
        use super::{
            Address, Encoding, Fvk, Ivk, ParseError, PqReceiver, PqReceivers, PqScheme, Receiver,
            Revision, Ufvk, Uitem, Uivk,
        };
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        let receiver = PqReceiver::new(PqScheme::Bonsai, [2; 32]);
        let is_rejected =
            |result: Result<(), ParseError>| matches!(result, Err(ParseError::InvalidEncoding(_)));

        for typecode in [
            METADATA_TYPECODE_MIN,
            MUST_UNDERSTAND_METADATA_MIN - 1,
            u32::from(MetadataTypecode::ExpiryHeight),
            u32::from(MetadataTypecode::ExpiryTime),
            0xe2,
            METADATA_TYPECODE_MAX,
        ] {
            let data = vec![1; 4];
            let address_item = Uitem::Data(Receiver::Unknown {
                typecode,
                data: data.clone(),
            });
            let ivk_item = Uitem::Data(Ivk::Unknown {
                typecode,
                data: data.clone(),
            });
            let fvk_item = Uitem::Data(Fvk::Unknown { typecode, data });

            for revision in [Revision::R0, Revision::R2] {
                assert!(
                    is_rejected(
                        Address::try_from_items(
                            revision,
                            vec![
                                Uitem::Data(Receiver::Orchard([3; 43])),
                                address_item.clone()
                            ],
                        )
                        .map(|_| ())
                    ),
                    "address, typecode {typecode:#x}"
                );
                assert!(
                    is_rejected(
                        Uivk::try_from_items(
                            revision,
                            vec![Uitem::Data(Ivk::Orchard([3; 64])), ivk_item.clone()],
                        )
                        .map(|_| ())
                    ),
                    "UIVK, typecode {typecode:#x}"
                );
                assert!(
                    is_rejected(
                        Ufvk::try_from_items(
                            revision,
                            vec![Uitem::Data(Fvk::Orchard([3; 96])), fvk_item.clone()],
                        )
                        .map(|_| ())
                    ),
                    "UFVK, typecode {typecode:#x}"
                );
            }

            // The post-quantum companion rule ignores an unrecognised data item. It must
            // not admit one that a decoder reads as metadata.
            assert!(
                is_rejected(
                    Address::try_from_items(
                        Revision::R2,
                        vec![
                            Uitem::Data(Receiver::PqTransparent(receiver)),
                            address_item.clone()
                        ],
                    )
                    .map(|_| ())
                ),
                "address with a post-quantum receiver, typecode {typecode:#x}"
            );
            assert!(
                is_rejected(
                    Uivk::try_from_items(
                        Revision::R2,
                        vec![
                            Uitem::Data(Ivk::PqTransparent(PqReceivers::new(&[receiver]).unwrap())),
                            ivk_item.clone()
                        ],
                    )
                    .map(|_| ())
                ),
                "UIVK with a post-quantum item, typecode {typecode:#x}"
            );
            // Alone, the item fails the same way: no error for a missing data item
            // precedes the check.
            assert!(
                is_rejected(Address::try_from_items(Revision::R2, vec![address_item]).map(|_| ())),
                "lone address item, typecode {typecode:#x}"
            );
        }

        // The typecodes on either side of the metadata range stay valid unknown data
        // items, and a decoder reads each back as the same data item.
        for typecode in [METADATA_TYPECODE_MIN - 1, METADATA_TYPECODE_MAX + 1] {
            let address = Address::try_from_items(
                Revision::R2,
                vec![
                    Uitem::Data(Receiver::PqTransparent(receiver)),
                    Uitem::Data(Receiver::Unknown {
                        typecode,
                        data: vec![1; 4],
                    }),
                ],
            )
            .unwrap();
            assert_eq!(
                Address::decode(&address.encode(&NetworkType::Main)),
                Ok((NetworkType::Main, Revision::R2, address))
            );
        }
    }

    /// No full viewing key may carry the PQ typecode, at any revision.
    #[test]
    fn a_full_viewing_key_with_a_pq_item_is_rejected() {
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, PQ_FORMAT_0_TYPECODE, ParseError, Revision, Ufvk, Uitem};
        use crate::unified::Fvk;

        for revision in [Revision::R0, Revision::R2] {
            let items = vec![
                Uitem::Data(Fvk::Sapling([5; 128])),
                Uitem::Data(Fvk::Unknown {
                    typecode: PQ_FORMAT_0_TYPECODE,
                    data: vec![1; 33],
                }),
            ];
            assert_eq!(
                Ufvk::try_from_items(revision, items.clone()),
                Err(ParseError::PqItemInFullViewingKey),
            );
            let ufvk = Ufvk { revision, items };
            assert_eq!(
                Ufvk::decode(&ufvk.encode(&NetworkType::Main)),
                Err(ParseError::PqItemInFullViewingKey),
                "{revision:?}"
            );
        }
    }

    /// A Revision 2 incoming viewing key may carry a list of PQ receivers beside an Orchard
    /// item, and a wallet derives the receiver at index `j` from entry `j` alone.
    #[test]
    fn an_incoming_viewing_key_carries_a_list_of_pq_receivers() {
        use alloc::vec;
        use alloc::vec::Vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{
            DataTypecode, Encoding, PQ_FORMAT_0_TYPECODE, ParseError, PqReceiver, PqReceivers,
            PqScheme, Revision, Typecode, Uitem, Uivk,
        };
        use crate::unified::{Container, Ivk};

        let a = PqReceiver::new(PqScheme::Bonsai, [0xaa; 32]);
        let b = PqReceiver::new(PqScheme::Unknown(7), [0xbb; 32]);
        let c = PqReceiver::new(PqScheme::Bonsai, [0xcc; 32]);
        let first = PqReceivers::new(&[a, b]).unwrap();
        assert!(PqReceivers::new(&[]).is_none());
        assert_eq!(first.len(), 2);
        assert_eq!(first.get(0), Some(a));
        assert_eq!(first.get(1), Some(b));
        assert_eq!(first.get(2), None, "the list is exhausted at its length");
        assert_eq!(first.iter().collect::<Vec<_>>(), vec![a, b]);

        // A later export keeps every earlier entry at its index.
        let second = PqReceivers::new(&[a, b, c]).unwrap();
        assert!(first.is_extended_by(&second));
        assert!(first.is_extended_by(&first));
        assert!(!second.is_extended_by(&first));
        assert!(!first.is_extended_by(&PqReceivers::new(&[b, a, c]).unwrap()));

        // The item is the receivers concatenated, with no count of its own.
        let uivk = Uivk::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(Ivk::Orchard([4; 64])),
                Uitem::Data(Ivk::PqTransparent(second.clone())),
            ],
        )
        .unwrap();
        let mut expected_data = Vec::new();
        for receiver in [a, b, c] {
            expected_data.extend_from_slice(receiver.as_bytes());
        }
        assert_eq!(second.as_bytes(), &expected_data[..]);
        assert_eq!(
            Uivk::decode(&uivk.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R2, uivk.clone()))
        );
        assert!(uivk.items().contains(&Ivk::PqTransparent(second)));

        // Reject malformed lists both at construction and when received on the wire.
        for length in [0usize, 32, 34, 65] {
            let items = vec![
                Uitem::Data(Ivk::Orchard([4; 64])),
                Uitem::Data(Ivk::Unknown {
                    typecode: PQ_FORMAT_0_TYPECODE,
                    data: vec![1; length],
                }),
            ];
            assert!(matches!(
                Uivk::try_from_items(Revision::R2, items.clone()),
                Err(ParseError::InvalidEncoding(_))
            ));
            let malformed = Uivk {
                revision: Revision::R2,
                items,
            };
            assert!(
                matches!(
                    Uivk::decode(&malformed.encode(&NetworkType::Main)),
                    Err(ParseError::InvalidEncoding(_))
                ),
                "{length} bytes"
            );
        }

        // The item is defined for Revision 2 alone.
        let receivers = PqReceivers::new(&[a]).unwrap();
        assert_eq!(
            Uivk::try_from_items(
                Revision::R0,
                vec![
                    Uitem::Data(Ivk::Orchard([4; 64])),
                    Uitem::Data(Ivk::PqTransparent(receivers.clone())),
                ],
            ),
            Err(ParseError::NotDefinedInRevision {
                typecode: Typecode::Data(DataTypecode::PqTransparent),
                revision: Revision::R0,
            })
        );

        // Beside it, a P2PKH or Sapling item makes the key invalid.
        for (companion, typecode) in [
            (Ivk::P2pkh([5; 65]), DataTypecode::P2pkh),
            (Ivk::Sapling([6; 64]), DataTypecode::Sapling),
        ] {
            assert_eq!(
                Uivk::try_from_items(
                    Revision::R2,
                    vec![
                        Uitem::Data(companion),
                        Uitem::Data(Ivk::PqTransparent(receivers.clone())),
                    ],
                ),
                Err(ParseError::InvalidPqCompanion(typecode))
            );
        }
        // The list may be the key's only item.
        assert!(
            Uivk::try_from_items(
                Revision::R2,
                vec![Uitem::Data(Ivk::PqTransparent(receivers))]
            )
            .is_ok()
        );
    }

    /// A list holds at most 65,536 receivers. The largest list round-trips beside an
    /// Orchard item and expiry metadata, and one more entry is refused by both
    /// constructors, by `try_from_items` and by the decoder.
    #[test]
    fn a_pq_receiver_list_holds_at_most_65_536_entries() {
        use alloc::vec;
        use alloc::vec::Vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{
            Encoding, MetadataItem, PQ_FORMAT_0_TYPECODE, PQ_RECEIVERS_MAX, ParseError, PqReceiver,
            PqReceivers, PqScheme, Revision, Uitem, Uivk,
        };
        use crate::unified::Ivk;

        assert_eq!(PQ_RECEIVERS_MAX, 65_536);
        let entry = |i: usize| {
            let mut commitment = [0; 32];
            commitment[..8].copy_from_slice(&(i as u64).to_le_bytes());
            PqReceiver::new(PqScheme::Bonsai, commitment)
        };

        let max: Vec<PqReceiver> = (0..PQ_RECEIVERS_MAX).map(entry).collect();
        let list = PqReceivers::new(&max).unwrap();
        assert_eq!(list.len(), PQ_RECEIVERS_MAX);
        assert_eq!(
            list.get(PQ_RECEIVERS_MAX - 1),
            Some(entry(PQ_RECEIVERS_MAX - 1))
        );
        assert_eq!(list.get(PQ_RECEIVERS_MAX), None, "exhausted at N");
        let uivk = Uivk::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(Ivk::Orchard([4; 64])),
                Uitem::Data(Ivk::PqTransparent(list)),
                Uitem::Metadata(MetadataItem::ExpiryHeight(3_000_000)),
            ],
        )
        .unwrap();
        assert_eq!(
            Uivk::decode(&uivk.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R2, uivk))
        );

        let over: Vec<PqReceiver> = (0..=PQ_RECEIVERS_MAX).map(entry).collect();
        assert_eq!(PqReceivers::new(&over), None);
        let over_bytes: Vec<u8> = over
            .iter()
            .flat_map(|receiver| receiver.as_bytes().iter().copied())
            .collect();
        assert_eq!(PqReceivers::from_bytes(&over_bytes), None);
        let items = vec![Uitem::Data(Ivk::Unknown {
            typecode: PQ_FORMAT_0_TYPECODE,
            data: over_bytes,
        })];
        assert!(matches!(
            Uivk::try_from_items(Revision::R2, items.clone()),
            Err(ParseError::InvalidEncoding(_))
        ));
        let oversized = Uivk {
            revision: Revision::R2,
            items,
        };
        assert!(matches!(
            Uivk::decode(&oversized.encode(&NetworkType::Main)),
            Err(ParseError::InvalidEncoding(_))
        ));
    }

    /// A list never holds one receiver twice, adjacent or not, at any length up to the
    /// cap. Receivers that share a commitment but name different schemes are distinct.
    #[test]
    fn a_pq_receiver_list_rejects_a_repeated_entry() {
        use alloc::vec;
        use alloc::vec::Vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{
            Encoding, PQ_FORMAT_0_TYPECODE, PQ_RECEIVERS_MAX, ParseError, PqReceiver, PqReceivers,
            PqScheme, Revision, Uitem, Uivk,
        };
        use crate::unified::Ivk;

        let a = PqReceiver::new(PqScheme::Bonsai, [0xaa; 32]);
        let b = PqReceiver::new(PqScheme::Bonsai, [0xbb; 32]);
        let a_other_scheme = PqReceiver::new(PqScheme::Unknown(2), [0xaa; 32]);
        let mut long: Vec<PqReceiver> = (0..PQ_RECEIVERS_MAX - 1)
            .map(|i| {
                let mut commitment = [0; 32];
                commitment[..8].copy_from_slice(&(i as u64).to_le_bytes());
                PqReceiver::new(PqScheme::Bonsai, commitment)
            })
            .collect();
        long.push(long[0]);

        for receivers in [vec![a, a], vec![a, b, a], vec![b, a, a], long] {
            assert_eq!(
                PqReceivers::new(&receivers),
                None,
                "{} entries",
                receivers.len()
            );
            let data: Vec<u8> = receivers
                .iter()
                .flat_map(|receiver| receiver.as_bytes().iter().copied())
                .collect();
            assert_eq!(PqReceivers::from_bytes(&data), None);
            let items = vec![
                Uitem::Data(Ivk::Orchard([4; 64])),
                Uitem::Data(Ivk::Unknown {
                    typecode: PQ_FORMAT_0_TYPECODE,
                    data,
                }),
            ];
            assert!(matches!(
                Uivk::try_from_items(Revision::R2, items.clone()),
                Err(ParseError::InvalidEncoding(_))
            ));
            // The decoder reads the item through `from_bytes`, checked above at every
            // length, and the cap test already decodes a full-length list. Decoding the
            // short lists keeps the wire path covered without a second 2 MB container.
            if receivers.len() < PQ_RECEIVERS_MAX {
                let repeated = Uivk {
                    revision: Revision::R2,
                    items,
                };
                assert!(matches!(
                    Uivk::decode(&repeated.encode(&NetworkType::Main)),
                    Err(ParseError::InvalidEncoding(_))
                ));
            }
        }

        let distinct = PqReceivers::new(&[a, a_other_scheme, b]).unwrap();
        assert_eq!(distinct.len(), 3);
    }

    /// A re-imported list is unchanged when it equals the held list or is a prefix of it,
    /// extends it when it keeps every held entry and appends more, and conflicts at the
    /// first index where the lists differ, whatever their lengths. An equal entry 0 alone
    /// never matches.
    #[test]
    fn a_reimported_pq_receiver_list_is_unchanged_extended_or_in_conflict() {
        use super::{PqReceiver, PqReceivers, PqReceiversUpdate, PqScheme};

        let r = |byte| PqReceiver::new(PqScheme::Bonsai, [byte; 32]);
        let (a, b, c, d) = (r(0xaa), r(0xbb), r(0xcc), r(0xdd));
        let list = |receivers: &[PqReceiver]| PqReceivers::new(receivers).unwrap();
        let (one, two, three) = (list(&[a]), list(&[a, b]), list(&[a, b, c]));

        assert_eq!(two.import_update(&two), PqReceiversUpdate::Unchanged);
        assert_eq!(three.import_update(&two), PqReceiversUpdate::Unchanged);
        assert_eq!(three.import_update(&one), PqReceiversUpdate::Unchanged);
        assert_eq!(
            two.import_update(&three),
            PqReceiversUpdate::Extended { added: 1 }
        );
        assert_eq!(
            one.import_update(&three),
            PqReceiversUpdate::Extended { added: 2 }
        );
        assert_eq!(
            three.import_update(&list(&[a, c, b])),
            PqReceiversUpdate::Conflict { index: 1 }
        );
        assert_eq!(
            two.import_update(&list(&[a, d, c])),
            PqReceiversUpdate::Conflict { index: 1 },
            "a longer list that keeps entry 0 but changes entry 1"
        );
        assert_eq!(
            three.import_update(&list(&[a, d])),
            PqReceiversUpdate::Conflict { index: 1 },
            "a shorter list that changes a shared entry"
        );
        assert_eq!(
            two.import_update(&list(&[b])),
            PqReceiversUpdate::Conflict { index: 0 }
        );

        // Every single-bit change to a held entry conflicts at that entry, in an import of
        // equal length and in one that also appends an entry.
        for index in 0..2 {
            for bit in 0..8 * super::PQ_RECEIVER_BYTES {
                for base in [&two, &three] {
                    let mut bytes = base.as_bytes().to_vec();
                    bytes[index * super::PQ_RECEIVER_BYTES + bit / 8] ^= 1 << (bit % 8);
                    let imported = PqReceivers::from_bytes(&bytes).unwrap();
                    assert_eq!(
                        two.import_update(&imported),
                        PqReceiversUpdate::Conflict { index }
                    );
                }
            }
        }

        // `Unchanged` at equal length and `Extended` are the cases `is_extended_by` accepts.
        for (held, imported) in [(&two, &two), (&two, &three), (&three, &two), (&one, &two)] {
            let update = held.import_update(imported);
            assert_eq!(
                held.is_extended_by(imported),
                matches!(update, PqReceiversUpdate::Extended { .. })
                    || (update == PqReceiversUpdate::Unchanged && held.len() == imported.len())
            );
        }
    }

    /// ZIP 316 has a consumer ignore an item whose typecode it does not recognise, also
    /// beside a PQ receiver list, so a key that pairs the list with an item defined later
    /// imports and re-exports unchanged. P2PKH and Sapling items stay forbidden.
    #[test]
    fn unknown_items_beside_a_pq_receiver_list_are_ignored() {
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{
            DataTypecode, Encoding, ParseError, PqReceiver, PqReceivers, PqScheme, Revision, Uitem,
            Uivk,
        };
        use crate::unified::{Container, Ivk};

        let list = Ivk::PqTransparent(
            PqReceivers::new(&[PqReceiver::new(PqScheme::Bonsai, [0xaa; 32])]).unwrap(),
        );
        for typecode in [0x05, 0xbf, 0xfffa, 0x0200_0000] {
            let unknown = Ivk::Unknown {
                typecode,
                data: vec![7; 40],
            };
            for items in [
                vec![list.clone(), unknown.clone()],
                vec![Ivk::Orchard([4; 64]), list.clone(), unknown.clone()],
            ] {
                let items: vec::Vec<_> = items.into_iter().map(Uitem::Data).collect();
                let uivk = Uivk::try_from_items(Revision::R2, items.clone())
                    .unwrap_or_else(|e| panic!("{typecode:#x}: {e}"));
                assert_eq!(uivk.items_as_parsed(), &items[..]);
                let encoded = uivk.encode(&NetworkType::Main);
                assert_eq!(
                    Uivk::decode(&encoded),
                    Ok((NetworkType::Main, Revision::R2, uivk)),
                    "{typecode:#x}"
                );
            }
        }

        // Typecodes are compared by value, so an opaque Sapling item is refused too.
        assert_eq!(
            Uivk::try_from_items(
                Revision::R2,
                vec![
                    Uitem::Data(Ivk::Unknown {
                        typecode: 0x02,
                        data: vec![6; 64],
                    }),
                    Uitem::Data(list),
                ],
            ),
            Err(ParseError::InvalidPqCompanion(DataTypecode::Unknown(0x02)))
        );
    }

    #[test]
    fn expiry_metadata_is_must_understand() {
        assert!(MetadataTypecode::ExpiryHeight.is_must_understand());
        assert!(MetadataTypecode::ExpiryTime.is_must_understand());
    }

    #[test]
    fn must_understand_follows_typecode_range() {
        for value in METADATA_TYPECODE_MIN..=METADATA_TYPECODE_MAX {
            match Typecode::try_from(value) {
                Ok(Typecode::Metadata(tc)) => assert_eq!(
                    tc.is_must_understand(),
                    value >= MUST_UNDERSTAND_METADATA_MIN,
                    "typecode {value:#04X}"
                ),
                other => panic!("typecode {value:#04X} parsed as {other:?}"),
            }
        }
    }
}
