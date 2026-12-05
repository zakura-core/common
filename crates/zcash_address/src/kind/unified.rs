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
#[cfg(test)]
mod pq_test_vectors;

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

/// Provisional typecode for a format-0 Bonsai transparent receiver.
///
/// When a sender selects this typecode (`0x04`) in a Unified Address, it writes format byte
/// `0x00` and scheme byte `0x01` (Bonsai) into the serialized post-quantum output and copies
/// the receiver's 32-byte script commitment unchanged:
///
/// ```text
/// Decoded UA receiver item   04 | 20 | commitment[32]
/// Serialized PQ output       value[8, little-endian] | 00 | 01 | commitment[32]
/// ```
///
/// Permanent typecodes are requested through the ZIP process, so an address issued under this
/// code is not durable, and moving to the assigned code is a change to this constant alone.
///
/// The `0xFFFA..=0xFFFF` range reserved for experiments would be the natural place to park a
/// provisional code, but it cannot hold a *known* one: the shared ZIP 316 test vectors use
/// those values for their unknown-receiver cases, so claiming one turns those vectors into
/// malformed PQ receivers. This is the next unassigned code instead, which also keeps the
/// receiver's typecode a single byte on the wire.
pub const PQ_BONSAI_TYPECODE: u32 = 0x04;
/// Provisional typecode for a format-0 hybrid Bonsai + BIP 340 Schnorr transparent receiver,
/// the next unassigned one-byte typecode after Bonsai's.
///
/// When a sender selects this typecode (`0x05`) in a Unified Address, it writes format byte
/// `0x00` and scheme byte `0x02` (hybrid Bonsai + Schnorr) into the serialized post-quantum
/// output and copies the receiver's 32-byte script commitment unchanged:
///
/// ```text
/// Decoded UA receiver item   05 | 20 | commitment[32]
/// Serialized PQ output       value[8, little-endian] | 00 | 02 | commitment[32]
/// ```
pub const PQ_BONSAI_SCHNORR_TYPECODE: u32 = 0x05;

/// The post-quantum signature scheme that a PQ transparent receiver names.
///
/// Each scheme has a typecode of its own, so a wallet that does not know one skips that
/// receiver under ZIP 316's existing rule for unknown typecodes rather than needing a rule
/// about scheme numbers. The receiver's data is the commitment from the output that pays it,
/// and the scheme fixes that commitment's length. Another scheme arrives as a new variant
/// with a typecode of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PqScheme {
    /// Bonsai (ZPQ-SHA2-160).
    Bonsai,
    /// Hybrid Bonsai + BIP 340 Schnorr over secp256k1: both signatures are required.
    BonsaiSchnorr,
}

impl PqScheme {
    /// The typecode a receiver for this scheme carries.
    pub const fn typecode(self) -> u32 {
        match self {
            Self::Bonsai => PQ_BONSAI_TYPECODE,
            Self::BonsaiSchnorr => PQ_BONSAI_SCHNORR_TYPECODE,
        }
    }

    /// The scheme a typecode names, for the PQ typecodes alone.
    pub const fn from_typecode(typecode: u32) -> Option<Self> {
        match typecode {
            PQ_BONSAI_TYPECODE => Some(Self::Bonsai),
            PQ_BONSAI_SCHNORR_TYPECODE => Some(Self::BonsaiSchnorr),
            _ => None,
        }
    }

    /// The literal output format byte that a payment to this scheme carries.
    ///
    /// A sender writes this byte directly into the serialized post-quantum output
    /// (`value[8, little-endian] | format | scheme | commitment[32]`). Both Bonsai (`0x04`)
    /// and hybrid Bonsai + Schnorr (`0x05`) map to format byte `0x00`.
    pub const fn format(self) -> u8 {
        match self {
            Self::Bonsai | Self::BonsaiSchnorr => 0,
        }
    }

    /// The literal scheme byte, within [`Self::format`], that a payment to this scheme carries.
    ///
    /// A sender writes this byte directly after [`Self::format`] in the serialized
    /// post-quantum output (`value[8, little-endian] | format | scheme | commitment[32]`).
    /// Bonsai (`0x04`) maps to scheme byte `0x01`, and hybrid Bonsai + Schnorr (`0x05`) maps
    /// to scheme byte `0x02`.
    pub const fn scheme(self) -> u8 {
        match self {
            Self::Bonsai => 1,
            Self::BonsaiSchnorr => 2,
        }
    }

    /// The exact length of a receiver's commitment under this scheme.
    ///
    /// The scheme defined so far belongs to output format 0, whose commitment is a 32-byte
    /// SHA-256 hash. A later format with a longer commitment arrives as further schemes here,
    /// each with its own typecode and its own length.
    pub const fn commitment_bytes(self) -> usize {
        match self {
            Self::Bonsai | Self::BonsaiSchnorr => 32,
        }
    }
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
    /// A post-quantum transparent address or Revision 2 incoming viewing key item.
    ///
    /// In an address, this carries a single 32-byte commitment to the script that may spend
    /// the output. In a Revision 2 [`Uivk`], it carries one or more concatenated 32-byte
    /// commitments exported by a signer for watch-only monitoring. Revision 0 assigns this
    /// typecode no meaning in a viewing key, and [`Ufvk`] semantics are left to a follow-up
    /// proposal.
    PqTransparent(PqScheme),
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
            DataTypecode::P2pkh | DataTypecode::P2sh | DataTypecode::PqTransparent(_)
        )
    }

    pub fn preference_order(a: &Self, b: &Self) -> cmp::Ordering {
        use DataTypecode::*;
        match (a, b) {
            (Orchard, Orchard) | (Sapling, Sapling) | (P2sh, P2sh) | (P2pkh, P2pkh) => {
                cmp::Ordering::Equal
            }

            (Unknown(a), Unknown(b)) => b.cmp(a),

            (Orchard, _) => cmp::Ordering::Less,
            (_, Orchard) => cmp::Ordering::Greater,

            (Sapling, _) => cmp::Ordering::Less,
            (_, Sapling) => cmp::Ordering::Greater,

            // A PQ receiver outranks legacy transparent, being strictly stronger
            // authorization, and ranks below both shielded pools, being transparent. Among PQ
            // schemes the one declared later wins, so hybrid Bonsai + Schnorr outranks Bonsai
            // alone, as a hybrid receiver outranks its classical counterpart. The Bonsai
            // companion rule forbids an address or a UIVK to hold both, so this tiebreak
            // matters only for schemes defined later.
            (PqTransparent(a), PqTransparent(b)) => b.cmp(a),
            (PqTransparent(_), _) => cmp::Ordering::Less,
            (_, PqTransparent(_)) => cmp::Ordering::Greater,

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
            DataTypecode::PqTransparent(scheme) => scheme.typecode(),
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
        use DataTypecode::*;
        match (a, b) {
            // Data items always have preference over metadata.
            (Typecode::Data(_), Typecode::Metadata(_)) => cmp::Ordering::Less,
            (Typecode::Metadata(_), Typecode::Data(_)) => cmp::Ordering::Greater,

            // Metadata items: order by typecode.
            (Typecode::Metadata(a), Typecode::Metadata(b)) => u32::from(*a).cmp(&u32::from(*b)),

            // Data items: known items in priority order.
            (Typecode::Data(a), Typecode::Data(b)) => match (a, b) {
                (Orchard, Orchard) | (Sapling, Sapling) | (P2sh, P2sh) | (P2pkh, P2pkh) => {
                    cmp::Ordering::Equal
                }

                (Unknown(a), Unknown(b)) => b.cmp(a),

                (Orchard, _) => cmp::Ordering::Less,
                (_, Orchard) => cmp::Ordering::Greater,

                (Sapling, _) => cmp::Ordering::Less,
                (_, Sapling) => cmp::Ordering::Greater,

                // PQ receivers rank as in `DataTypecode::preference_order`.
                (PqTransparent(a), PqTransparent(b)) => b.cmp(a),
                (PqTransparent(_), _) => cmp::Ordering::Less,
                (_, PqTransparent(_)) => cmp::Ordering::Greater,

                (P2sh, _) => cmp::Ordering::Less,
                (_, P2sh) => cmp::Ordering::Greater,

                (P2pkh, _) => cmp::Ordering::Less,
                (_, P2pkh) => cmp::Ordering::Greater,
            },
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
        // Checked first: the unknown-typecode arm below would otherwise claim these codes.
        if let Some(scheme) = PqScheme::from_typecode(typecode) {
            return Ok(Typecode::Data(DataTypecode::PqTransparent(scheme)));
        }
        match typecode {
            0x00 => Ok(Typecode::Data(DataTypecode::P2pkh)),
            0x01 => Ok(Typecode::Data(DataTypecode::P2sh)),
            0x02 => Ok(Typecode::Data(DataTypecode::Sapling)),
            0x03 => Ok(Typecode::Data(DataTypecode::Orchard)),
            0x04..=0xBF => Ok(Typecode::Data(DataTypecode::Unknown(typecode))),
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
    /// A Bonsai-bearing Unified Address or Unified Incoming Viewing Key contains a data item
    /// typecode other than Bonsai (`0x04`) or Orchard-protocol (`0x03`).
    InvalidBonsaiCompanion(DataTypecode),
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
            ParseError::InvalidBonsaiCompanion(dt) => write!(
                f,
                "Bonsai-bearing unified container cannot contain data typecode 0x{:02X}",
                u32::from(*dt)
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
        MUST_UNDERSTAND_METADATA_MIN, MetadataItem, MetadataTypecode, PADDING_LEN, ParseError,
        Typecode, Uitem, f4jumble,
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
                        // ZIP 316 gives Typecode 0x01 (P2SH) and provisional PQ typecodes
                        // no meaning in a Revision 0 viewing key, so a consumer must treat
                        // them as unrecognised there. In an address, they are known receivers.
                        let dtc = if revision == Revision::R0
                            && !Self::IS_ADDRESS
                            && matches!(
                                dtc,
                                super::DataTypecode::P2sh | super::DataTypecode::PqTransparent(_)
                            ) {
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
                        // Revision 0 assigns no meaning to P2SH or PQ viewing key items.
                        if revision == Revision::R0
                            && !Self::IS_ADDRESS
                            && matches!(
                                d.typecode(),
                                super::DataTypecode::P2sh | super::DataTypecode::PqTransparent(_)
                            )
                        {
                            return Err(ParseError::NotDefinedInRevision {
                                typecode: t,
                                revision,
                            });
                        }
                        if !Self::IS_ADDRESS
                            && let super::DataTypecode::PqTransparent(scheme) = d.typecode()
                        {
                            let len = d.data().len();
                            if len == 0 || len % scheme.commitment_bytes() != 0 {
                                return Err(ParseError::InvalidEncoding(format!(
                                    "Invalid PQ viewing key payload length {len} for typecode 0x{:02X}",
                                    t.typecode_value()
                                )));
                            }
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

            // A Bonsai-bearing Unified Address may contain only the Bonsai receiver (0x04)
            // and optionally one Orchard-protocol receiver (0x03), so a hybrid Bonsai + Schnorr
            // receiver (0x05) is rejected beside it. A UIVK that contains the Bonsai item
            // follows the same rule, because ZIP 316 derives one receiver from
            // each UIVK item: every address derived from it then satisfies the address rule.
            // Metadata items are evaluated independently under ZIP 316. A UFVK never holds
            // a Bonsai item, and a Revision 0 viewing key parses 0x04 as an unknown item, so
            // neither is affected. The Orchard typecode is compared by value, because a
            // consumer built without Orchard support carries an Orchard viewing key as an
            // opaque item with typecode 0x03.
            let has_bonsai = items.iter().any(|item| {
                matches!(
                    item,
                    Uitem::Data(d)
                        if d.typecode()
                            == super::DataTypecode::PqTransparent(super::PqScheme::Bonsai)
                )
            });
            if has_bonsai {
                for item in &items {
                    if let Uitem::Data(d) = item {
                        let dt = d.typecode();
                        if dt != super::DataTypecode::PqTransparent(super::PqScheme::Bonsai)
                            && u32::from(dt) != u32::from(super::DataTypecode::Orchard)
                        {
                            return Err(ParseError::InvalidBonsaiCompanion(dt));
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
    /// This function will return an error if ZIP 316 invariants are violated.
    ///
    /// An opaque item (a data item of an unknown type, or an unknown metadata item) is
    /// encoded with its numeric typecode, which is all that a decoder sees. Each opaque item
    /// therefore takes the meaning that the decoder gives that typecode at `revision`: an
    /// opaque data item whose typecode this crate assigns is parsed as an item of that type,
    /// and an opaque item whose typecode belongs to the other kind of item is rejected. So
    /// every check that decoding applies to an item also applies on construction. An opaque
    /// Revision 2 viewing key item with a PQ typecode is rejected, because it would conflict
    /// with the PQ item that the decoder reads.
    fn try_from_items(
        revision: Revision,
        mut items: Vec<Uitem<Self::Item>>,
    ) -> Result<Self, ParseError> {
        for item in &mut items {
            match item {
                Uitem::Data(data) => {
                    let DataTypecode::Unknown(code) = data.typecode() else {
                        continue;
                    };
                    match Typecode::try_from(code)? {
                        Typecode::Data(DataTypecode::Unknown(_)) => {}
                        // ZIP 316 forbids a Producer to include Typecode 0x01 in a Revision 0
                        // viewing key, and a Consumer treats it there as unrecognised. A
                        // Revision 2 P2SH item that a build retains as opaque data would
                        // otherwise encode at Revision 0 and lose its meaning.
                        Typecode::Data(DataTypecode::P2sh)
                            if revision == Revision::R0 && !Self::IS_ADDRESS =>
                        {
                            return Err(ParseError::NotDefinedInRevision {
                                typecode: Typecode::P2SH,
                                revision,
                            });
                        }
                        // A decoder treats a PQ item of a Revision 0 viewing key as
                        // unrecognised.
                        Typecode::Data(DataTypecode::PqTransparent(_))
                            if revision == Revision::R0 && !Self::IS_ADDRESS => {}
                        Typecode::Data(DataTypecode::PqTransparent(_)) if !Self::IS_ADDRESS => {
                            return Err(ParseError::InvalidEncoding(format!(
                                "Opaque viewing key item conflicts with assigned typecode {code}"
                            )));
                        }
                        Typecode::Data(known) => *data = Self::Item::parse(known, data.data())?,
                        Typecode::Metadata(_) => {
                            return Err(ParseError::InvalidEncoding(format!(
                                "Metadata typecode {code} in a {} item",
                                if Self::IS_ADDRESS { "receiver" } else { "data" }
                            )));
                        }
                    }
                }
                Uitem::Metadata(MetadataItem::Unknown { typecode, .. }) => {
                    if !matches!(Typecode::try_from(*typecode)?, Typecode::Metadata(_)) {
                        return Err(ParseError::InvalidEncoding(format!(
                            "Data typecode {typecode} in a metadata item"
                        )));
                    }
                }
                Uitem::Metadata(_) => {}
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

    /// Construction gives an opaque item the meaning that a decoder gives its typecode, so
    /// that a constructed container decodes to itself.
    #[test]
    fn opaque_items_take_the_meaning_of_their_typecode() {
        use alloc::vec;
        use assert_matches::assert_matches;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, MetadataItem, ParseError, Revision, Typecode, Ufvk, Uitem};
        use crate::unified::{Address, Fvk, address::Receiver};

        // An opaque item with the P2PKH typecode is a P2PKH receiver, so the address is
        // transparent-including and encodes with the `tu` prefix that a decoder requires.
        let opaque_p2pkh = Address::try_from_items(
            Revision::R2,
            vec![Uitem::Data(Receiver::Unknown {
                typecode: 0x00,
                data: vec![7; 20],
            })],
        )
        .unwrap();
        let p2pkh =
            Address::try_from_items(Revision::R2, vec![Uitem::Data(Receiver::P2pkh([7; 20]))])
                .unwrap();
        assert_eq!(opaque_p2pkh, p2pkh);
        let encoded = opaque_p2pkh.encode(&NetworkType::Main);
        assert!(encoded.starts_with("tu1"), "{encoded}");
        assert_eq!(
            Address::decode(&encoded),
            Ok((NetworkType::Main, Revision::R2, p2pkh))
        );

        // An opaque item whose data is not valid for its typecode is refused, as a decoder
        // refuses it.
        assert_matches!(
            Address::try_from_items(
                Revision::R2,
                vec![Uitem::Data(Receiver::Unknown {
                    typecode: 0x00,
                    data: vec![7; 21],
                })],
            ),
            Err(ParseError::InvalidEncoding(_))
        );

        // A Revision 0 viewing key whose only data item is a P2PKH key is transparent-only.
        assert_eq!(
            Ufvk::try_from_items(
                Revision::R0,
                vec![Uitem::Data(Fvk::Unknown {
                    typecode: 0x00,
                    data: vec![2; 65],
                })],
            ),
            Err(ParseError::OnlyTransparent)
        );

        // ZIP 316 forbids Typecode 0x01 in a Revision 0 viewing key, so an opaque item that
        // carries it has an encoding only at Revision 2, where it is a P2SH item.
        let sapling = Uitem::Data(Fvk::Sapling([5; 128]));
        let opaque_p2sh = Uitem::Data(Fvk::Unknown {
            typecode: 0x01,
            data: vec![6; 70],
        });
        assert_eq!(
            Ufvk::try_from_items(Revision::R0, vec![sapling.clone(), opaque_p2sh.clone()]),
            Err(ParseError::NotDefinedInRevision {
                typecode: Typecode::P2SH,
                revision: Revision::R0,
            })
        );
        assert_matches!(
            Ufvk::try_from_items(Revision::R2, vec![sapling, opaque_p2sh]),
            Err(ParseError::InvalidP2shItem(_))
        );

        // A data item cannot carry a metadata typecode, nor a metadata item a data
        // typecode: a decoder would read either as the other kind of item.
        let orchard = Uitem::Data(Receiver::Orchard([3; 43]));
        for opaque in [
            Uitem::Data(Receiver::Unknown {
                typecode: 0xE0,
                data: vec![0; 4],
            }),
            Uitem::Metadata(MetadataItem::Unknown {
                typecode: 0x02,
                data: vec![4; 43],
            }),
        ] {
            assert_matches!(
                Address::try_from_items(Revision::R2, vec![orchard.clone(), opaque]),
                Err(ParseError::InvalidEncoding(_))
            );
        }
    }

    /// An opaque item with the provisional PQ typecode is the PQ receiver that a decoder
    /// reads, so the address is transparent-including.
    #[test]
    fn opaque_item_with_pq_typecode_is_a_pq_receiver() {
        use alloc::vec;
        use assert_matches::assert_matches;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, PQ_BONSAI_TYPECODE, ParseError, PqScheme, Revision, Ufvk, Uitem};
        use crate::unified::{Address, Fvk, address::Receiver};

        let pq = Address::try_from_items(
            Revision::R2,
            vec![Uitem::Data(Receiver::PqTransparent {
                scheme: PqScheme::Bonsai,
                commitment: [2; 32],
            })],
        )
        .unwrap();
        let opaque_pq = Address::try_from_items(
            Revision::R2,
            vec![Uitem::Data(Receiver::Unknown {
                typecode: PQ_BONSAI_TYPECODE,
                data: vec![2; 32],
            })],
        )
        .unwrap();
        assert_eq!(opaque_pq, pq);
        let encoded = opaque_pq.encode(&NetworkType::Main);
        assert!(encoded.starts_with("tu1"), "{encoded}");
        assert_eq!(
            Address::decode(&encoded),
            Ok((NetworkType::Main, Revision::R2, pq))
        );

        // Revision 0 assigns the PQ typecode no meaning in a viewing key, so the opaque item
        // stays unrecognised there. At Revision 2 it would conflict with the PQ item that a
        // decoder reads.
        let items = vec![
            Uitem::Data(Fvk::Sapling([5; 128])),
            Uitem::Data(Fvk::Unknown {
                typecode: PQ_BONSAI_TYPECODE,
                data: vec![2; 32],
            }),
        ];
        let r0 = Ufvk::try_from_items(Revision::R0, items.clone()).unwrap();
        assert_eq!(
            Ufvk::decode(&r0.encode(&NetworkType::Main)),
            Ok((NetworkType::Main, Revision::R0, r0))
        );
        assert_matches!(
            Ufvk::try_from_items(Revision::R2, items),
            Err(ParseError::InvalidEncoding(_))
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
