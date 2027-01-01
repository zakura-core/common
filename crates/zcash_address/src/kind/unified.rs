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
#[cfg(feature = "hybrid-kem")]
pub mod hybrid;

pub(crate) mod address;
pub(crate) mod fvk;
pub(crate) mod ivk;
pub mod pq_lookup;
mod revision;

pub use address::{Address, R2AddressPrefix, Receiver};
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

/// The length of a format 0 commitment: a personalized BLAKE2b-256 hash of the spending
/// script.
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
    /// Bonsai (ZPQ-B2SB-160), scheme byte `0x01`.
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
    PqTransparent,
    /// A provisional Ironwood receiver or incoming key. Full viewing keys remain opaque.
    #[cfg(feature = "hybrid-kem")]
    PQHybridIronwood,
    /// An unknown data typecode.
    Unknown(u32),
}

impl DataTypecode {
    pub fn is_transparent(&self) -> bool {
        // A PQ receiver is transparent: it has the on-chain visibility of any transparent
        // output, so a Revision 2 address that offers it uses the transparent-including
        // (`tu`) prefix.
        matches!(
            self,
            DataTypecode::P2pkh | DataTypecode::P2sh | DataTypecode::PqTransparent
        )
    }

    pub fn preference_order(a: &Self, b: &Self) -> cmp::Ordering {
        use DataTypecode::*;
        match (a, b) {
            #[cfg(feature = "hybrid-kem")]
            (PQHybridIronwood, PQHybridIronwood) => cmp::Ordering::Equal,
            #[cfg(feature = "hybrid-kem")]
            (PQHybridIronwood, _) => cmp::Ordering::Less,
            #[cfg(feature = "hybrid-kem")]
            (_, PQHybridIronwood) => cmp::Ordering::Greater,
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
            #[cfg(feature = "hybrid-kem")]
            DataTypecode::PQHybridIronwood => hybrid::TYPECODE,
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
    /// Provisional hybrid Ironwood address or incoming viewing key item.
    #[cfg(feature = "hybrid-kem")]
    pub const PQ_HYBRID_IRONWOOD: Typecode = Typecode::Data(DataTypecode::PQHybridIronwood);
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
            #[cfg(feature = "hybrid-kem")]
            hybrid::TYPECODE => Ok(Typecode::PQ_HYBRID_IRONWOOD),
            #[cfg(not(feature = "hybrid-kem"))]
            0x05 => Ok(Typecode::Data(DataTypecode::Unknown(typecode))),
            0x06..=0xBF => Ok(Typecode::Data(DataTypecode::Unknown(typecode))),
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
    /// A unified container with a post-quantum item (`0x04`) contains a data item that may
    /// not accompany it. Every constructor and the decoder reject a P2PKH (`0x00`), P2SH
    /// (`0x01`) or Sapling (`0x02`) item. [`Encoding::try_from_items`] also rejects any
    /// other data item beside a post-quantum receiver, except one Orchard receiver (`0x03`).
    InvalidPqCompanion(DataTypecode),
    /// A Unified Full Viewing Key contains a post-quantum item (`0x04`), which no full
    /// viewing key may carry.
    PqItemInFullViewingKey,
    /// The post-quantum item (`0x04`) of a Unified Incoming Viewing Key has data of this
    /// length in bytes. Its data must be one or more post-quantum receivers of
    /// [`PQ_RECEIVER_BYTES`] bytes each, so the length must be a non-zero multiple of 33.
    InvalidPqItemLength(usize),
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
    /// A transparent receiver was found in a Revision 2 Unified Address encoded with the
    /// shielded-only (`zu`) prefix.
    TransparentReceiverInR2Address,
    /// A transparent-including Revision 2 address contains only known shielded receivers.
    NoTransparentReceiverInR2TuAddress,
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
            ParseError::InvalidPqItemLength(length) => write!(
                f,
                "post-quantum incoming viewing key item has {length} bytes of data, \
                 which is not a non-zero multiple of {PQ_RECEIVER_BYTES}"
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
                    "Transparent receivers are not permitted in Revision 2 `zu` Unified Addresses"
                )
            }
            ParseError::NoTransparentReceiverInR2TuAddress => {
                write!(
                    f,
                    "Revision 2 `tu` Unified Addresses cannot contain only known shielded receivers"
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
        MUST_UNDERSTAND_METADATA_MIN, MetadataItem, MetadataTypecode, PADDING_LEN,
        PQ_FORBIDDEN_COMPANIONS, ParseError, Typecode, Uitem, f4jumble,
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

    /// Write the raw encoding of each item in order.
    pub(super) fn write_items<I: SealedItem, W: Write>(
        items: &[Uitem<I>],
        mut writer: W,
    ) -> corez::io::Result<()> {
        for item in items {
            match item {
                Uitem::Data(data_item) => data_item.write_raw_encoding(&mut writer)?,
                Uitem::Metadata(meta_item) => write_metadata_raw_encoding(meta_item, &mut writer)?,
            }
        }
        Ok(())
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
        #[cfg(feature = "hybrid-kem")]
        const IS_UIVK: bool = false;

        /// Implementations of this method should act as unchecked constructors
        /// of the container type; the caller is guaranteed to check the
        /// general invariants that apply to all unified containers.
        fn from_inner(revision: Revision, items: Vec<Uitem<Self::Item>>) -> Self;

        // Viewing keys have one prefix per revision and network.
        fn with_decoded_hrp(self, _hrp: &str) -> Result<Self, ParseError> {
            Ok(self)
        }

        fn encoding_hrp(&self, network: &NetworkType) -> &'static str {
            Self::network_hrp(network, self.revision(), false)
        }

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

        /// The network of a PIR discovery address prefix. Only addresses have one, and only
        /// a reader with hybrid support knows it.
        fn pir_discovery_network(_hrp: &str) -> Option<NetworkType> {
            None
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
                Self::pir_discovery_network(hrp).map(|network| (network, Revision::R2))
            }
        }

        fn write_raw_encoding<W: Write>(&self, writer: W) -> corez::io::Result<()> {
            write_items(self.items_as_parsed(), writer)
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
                // Whether this is the only item of the container, metadata included.
                #[cfg(feature = "hybrid-kem")]
                let sole_item =
                    result.is_empty() && cursor.position() == u64::try_from(encoded.len()).unwrap();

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
                        // A hybrid Ironwood item is read as one only when it stands alone.
                        // Beside other items it stays opaque, as it is for a reader built
                        // without hybrid support, so the other items remain usable.
                        #[cfg(feature = "hybrid-kem")]
                        let dtc = if dtc == super::DataTypecode::PQHybridIronwood && !sole_item {
                            super::DataTypecode::Unknown(u32::from(dtc))
                        } else {
                            dtc
                        };
                        // Behind the PIR discovery prefix the item has a byte of flags.
                        #[cfg(feature = "hybrid-kem")]
                        let data = if dtc == super::DataTypecode::PQHybridIronwood
                            && Self::pir_discovery_network(hrp).is_some()
                        {
                            super::hybrid::take_discovery_flags(data)?
                        } else {
                            data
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

                // The hybrid rules apply to an item that is read as hybrid: the sole item
                // of an address or incoming viewing key, or a typed receiver that a caller
                // built. An opaque item with this typecode beside other items is ignored,
                // as ZIP 316 requires of an unknown item.
                #[cfg(feature = "hybrid-kem")]
                if (Self::IS_ADDRESS || Self::IS_UIVK)
                    && t.typecode_value() == super::hybrid::TYPECODE
                    && (items.len() == 1
                        || matches!(
                            item,
                            Uitem::Data(d)
                                if d.typecode() == super::DataTypecode::PQHybridIronwood
                        ))
                {
                    if revision != Revision::R2 {
                        return Err(ParseError::NotDefinedInRevision {
                            typecode: t,
                            revision,
                        });
                    }
                    if items.len() != 1 {
                        return Err(ParseError::InvalidEncoding(
                            "Hybrid Ironwood requires a standalone receiver".into(),
                        ));
                    }
                }
                let t_code = Some(t.typecode_value());

                match item {
                    Uitem::Data(d) => {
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
                        // The post-quantum item (0x04) is defined for Revision 2 alone, in
                        // every container kind. Revision 0 counts only 0x00 and 0x01 as
                        // transparent, so a Revision 0 consumer could not tell that an
                        // address holding 0x04 offers a transparent receiver. At Revision 2
                        // the `tu` prefix says so. The typecode is compared by value,
                        // because a container kind that does not parse the item carries it
                        // as an opaque item.
                        if revision == Revision::R0
                            && u32::from(d.typecode()) == super::PQ_FORMAT_0_TYPECODE
                        {
                            return Err(ParseError::NotDefinedInRevision {
                                typecode: Typecode::Data(super::DataTypecode::PqTransparent),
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
            // for a pool carries that pool's item as an opaque item, and a UIVK carries its
            // post-quantum item as one. Metadata is checked independently. This is the
            // Consumer rule. For addresses and incoming viewing keys, `Encoding::try_from_items`
            // applies the stricter Producer rule.
            let has_pq = items.iter().any(|item| {
                matches!(
                    item,
                    Uitem::Data(d) if u32::from(d.typecode()) == super::PQ_FORMAT_0_TYPECODE
                )
            });
            if has_pq {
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

            // `Encoding::encode` jumbles the raw encoding followed by the padding and
            // writes the result as a Bech32m string. F4Jumble accepts only inputs in
            // `VALID_LENGTH`, and `Bech32mZip316::CODE_LENGTH` holds every such input, so
            // bounding the padded length here keeps both steps from failing for any
            // container this function returns.
            container.check_encoded_length()?;

            Ok(container)
        }

        /// Check that F4Jumble accepts the padded raw encoding.
        fn check_encoded_length(&self) -> Result<(), ParseError> {
            let mut raw = Vec::new();
            self.write_raw_encoding(&mut raw)
                .expect("writing to a Vec cannot fail");
            let padded_length = raw.len() + PADDING_LEN;
            if f4jumble::VALID_LENGTH.contains(&padded_length) {
                Ok(())
            } else {
                Err(ParseError::InvalidEncodedLength(padded_length))
            }
        }

        fn parse_internal<T: Into<Vec<u8>>>(
            hrp: &str,
            buf: T,
            revision: Revision,
        ) -> Result<Self, ParseError> {
            let items = Self::parse_items(hrp, buf, revision)?;
            Self::try_from_items_internal(revision, items)?.with_decoded_hrp(hrp)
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
    // ZIP 316 bounds the padded raw encoding by l^MAX_M bytes (F4Jumble's maximum,
    // 4,194,368) and encodes it with Bech32m "ignoring any length restrictions". The
    // `bech32` crate counts `CODE_LENGTH` in characters: the Human-Readable Part, the
    // separator, one character per 5 bits of data, and the checksum. This length holds
    // l^MAX_M bytes behind a Human-Readable Part of `PADDING_LEN` characters, the longest
    // that the padding holds. So `encode` can write every container that F4Jumble accepts,
    // and the Bech32m step of `decode` accepts every string of up to l^MAX_M bytes.
    const CODE_LENGTH: usize = PADDING_LEN
        + 1
        + (*f4jumble::VALID_LENGTH.end() * 8).div_ceil(5)
        + Bech32m::CHECKSUM_LENGTH;
    const CHECKSUM_LENGTH: usize = Bech32m::CHECKSUM_LENGTH;
    const GENERATOR_SH: [u32; 5] = Bech32m::GENERATOR_SH;
    const TARGET_RESIDUE: u32 = Bech32m::TARGET_RESIDUE;
}

#[cfg(test)]
mod canonical_tests;

#[cfg(test)]
mod encodable_length_tests;

/// Trait providing common encoding and decoding logic for Unified containers.
pub trait Encoding: private::SealedContainer {
    /// Constructs a value of a unified container type from a vector of items,
    /// sorted according to typecode as specified in ZIP 316.
    ///
    /// A newly constructed Revision 2 address uses the transparent-including prefix
    /// if any receiver is transparent or has an unknown typecode.
    ///
    /// Callers may supply any data item as an opaque `Unknown` item. The constructor
    /// parses an opaque item whose typecode it recognizes, as decoding does, and refuses
    /// one whose typecode is in the metadata range. A Revision 0 viewing key keeps an
    /// opaque item with typecode 0x01, which has no meaning there.
    /// This function will return an error if ZIP 316 invariants are violated.
    ///
    /// This function builds a new container, so it applies the rules for a Producer. The
    /// only data item a Producer may pair with a post-quantum item (`0x04`) in an address
    /// or incoming viewing key is Orchard (`0x03`). Any other data item yields
    /// [`ParseError::InvalidPqCompanion`], including an unrecognised typecode.
    /// To preserve unrecognised items when rebuilding a decoded container, use
    /// [`Self::try_from_decoded_items`]. To retain a decoded Revision 2 address prefix,
    /// use [`Address::from_decoded_r2_items`].
    fn try_from_items(
        revision: Revision,
        items: Vec<Uitem<Self::Item>>,
    ) -> Result<Self, ParseError> {
        let container = Self::try_from_decoded_items(revision, items)?;

        // Incoming viewing keys carry the PQ item as opaque data, so compare wire typecodes.
        let mut data_typecodes = container
            .items_as_parsed()
            .iter()
            .filter_map(|item| match item {
                Uitem::Data(d) => Some(d.typecode()),
                Uitem::Metadata(_) => None,
            });
        let allowed = [PQ_FORMAT_0_TYPECODE, u32::from(DataTypecode::Orchard)];
        if data_typecodes
            .clone()
            .any(|dt| u32::from(dt) == PQ_FORMAT_0_TYPECODE)
            && let Some(dt) = data_typecodes.find(|dt| !allowed.contains(&u32::from(*dt)))
        {
            return Err(ParseError::InvalidPqCompanion(dt));
        }

        Ok(container)
    }

    /// Constructs a value of a unified container type from items that a Consumer
    /// accepts, sorted according to typecode as specified in ZIP 316.
    ///
    /// This function chooses a prefix from the items. Use [`Address::from_decoded_r2_items`]
    /// when a Revision 2 address with unknown receivers must retain its original prefix.
    /// This function applies the rules that [`Self::decode`] applies, so it rebuilds a
    /// container from the items of a decoded one, for example to re-encode it. Unlike
    /// [`Self::try_from_items`], it accepts a receiver whose typecode this crate does not
    /// recognise beside a post-quantum receiver. Use [`Self::try_from_items`] to build a
    /// new container.
    fn try_from_decoded_items(
        revision: Revision,
        mut items: Vec<Uitem<Self::Item>>,
    ) -> Result<Self, ParseError> {
        #[cfg(feature = "hybrid-kem")]
        let sole_item = items.len() == 1;
        for item in &mut items {
            match item {
                Uitem::Data(d) => {
                    if let DataTypecode::Unknown(raw) = d.typecode() {
                        match Typecode::try_from(raw)? {
                            Typecode::Data(DataTypecode::Unknown(_)) => {}
                            // Decoding keeps this item opaque too.
                            Typecode::Data(DataTypecode::P2sh)
                                if revision == Revision::R0 && !Self::IS_ADDRESS => {}
                            // Decoding reads a hybrid Ironwood item only when it stands
                            // alone, and keeps it opaque beside other items.
                            #[cfg(feature = "hybrid-kem")]
                            Typecode::Data(DataTypecode::PQHybridIronwood) if !sole_item => {}
                            Typecode::Data(known) => *d = Self::Item::parse(known, d.data())?,
                            Typecode::Metadata(_) => {
                                return Err(ParseError::InvalidEncoding(format!(
                                    "Metadata typecode {raw:#x} cannot identify a data item"
                                )));
                            }
                        }
                    }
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
    ///
    /// A Revision 2 string follows [BIP 350]: it may be all uppercase, and its padding
    /// bits must be zero and at most four. A Revision 0 string must be lowercase, and its
    /// padding bits are not checked.
    ///
    /// [BIP 350]: https://github.com/bitcoin/bips/blob/master/bip-0350.mediawiki
    fn decode(s: &str) -> Result<(NetworkType, Revision, Self), ParseError> {
        // `CheckedHrpstring` verifies the checksum and rejects a mixed-case string.
        let parsed =
            CheckedHrpstring::new::<Bech32mZip316>(s).map_err(|_| ParseError::NotUnified)?;
        let hrp = parsed.hrp().to_lowercase();
        // Validate that the HRP corresponds to a known network. BIP 350 lets a string be
        // all uppercase, and Revision 2 follows it. Revision 0 strings are deployed, so
        // they keep the lowercase-only rule.
        let (net, revision) = Self::hrp_network(&hrp)
            .filter(|(_, revision)| *revision == Revision::R2 || parsed.hrp().as_str() == hrp)
            .ok_or_else(|| ParseError::UnknownPrefix(parsed.hrp().as_str().to_string()))?;
        // BIP 350 requires the padding bits after the last whole byte to be zero and at
        // most four. Without this check, a string with non-zero padding bits or an extra
        // 5-bit group decodes to the same container as the canonical string, so one
        // container would have several spellings. Revision 0 keeps its deployed rule.
        if revision == Revision::R2 {
            parsed.validate_segwit_padding().map_err(|e| {
                ParseError::InvalidEncoding(format!("Invalid Bech32m padding: {e}"))
            })?;
        }

        let data = parsed.byte_iter().collect::<Vec<_>>();

        Self::parse_internal(&hrp, data, revision).map(|value| (net, revision, value))
    }

    /// Encodes the contents of the unified container to its string representation
    /// using the correct constants for the specified network, preserving the
    /// ordering of the contained items such that it correctly obeys round-trip
    /// serialization invariants.
    /// A decoded Revision 2 address keeps its prefix family on every network.
    fn encode(&self, network: &NetworkType) -> String {
        let hrp = self.encoding_hrp(network);
        bech32::encode::<Bech32mZip316>(Hrp::parse_unchecked(hrp), &self.to_jumbled_bytes(hrp))
            .expect("`CODE_LENGTH` holds every padded encoding that `try_from_items` accepts")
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

    /// A viewing key, like an address, may carry an item as an opaque `Unknown` item. The
    /// constructor reads an opaque item whose typecode it recognizes the way decoding
    /// does, at Revision 0 and Revision 2, so that every viewing key it builds decodes to
    /// itself.
    #[test]
    fn opaque_viewing_key_items_follow_item_rules() {
        use alloc::{format, vec, vec::Vec};
        use core::fmt::Debug;
        use zcash_protocol::{consensus::NetworkType, encoding::CompactSize};

        use super::{DataTypecode, Encoding, ParseError, Revision, Uitem, private::SealedItem};
        use crate::unified::{Ufvk, Uivk};

        /// A P2SH viewing key item: a 2-of-2 BIP 388 wallet policy whose key placeholders
        /// end in `multipath`, with zeroed key information.
        fn policy(multipath: &str) -> Vec<u8> {
            let template = format!("sh(sortedmulti(2,@0{multipath},@1{multipath}))");
            let mut payload = vec![];
            CompactSize::write(&mut payload, template.len()).unwrap();
            payload.extend_from_slice(template.as_bytes());
            CompactSize::write(&mut payload, 2).unwrap();
            // A chain code and a compressed public key for each key.
            payload.extend_from_slice(&[0; 2 * 65]);
            payload
        }

        /// Checks a container kind whose P2PKH, Sapling and Orchard items are `lengths`
        /// bytes long, and whose P2SH item placeholders end in `multipath`, not `other`.
        fn check<C>(lengths: [usize; 3], multipath: &str, other: &str)
        where
            C: Encoding + PartialEq + Debug,
            C::Item: PartialEq + Debug,
        {
            let opaque = |typecode: u32, data: &[u8]| {
                Uitem::Data(C::Item::parse(DataTypecode::Unknown(typecode), data).unwrap())
            };
            let decode = |container: &C| {
                C::decode(&container.encode(&NetworkType::Main)).map(|(_, _, decoded)| decoded)
            };
            // ZIP 316 defines no item with typecode 0x06, so the item stays opaque. It is
            // not transparent, as a Revision 0 container needs.
            let unknown = opaque(0x06, &[34; 50]);

            for revision in [Revision::R0, Revision::R2] {
                let build = |items: Vec<Uitem<C::Item>>| C::try_from_items(revision, items);

                // A malformed P2PKH, Sapling or Orchard item, or an item with a metadata
                // typecode. No item of a known typecode is 50 bytes long. At Revision 2,
                // also a malformed P2SH item, and one whose placeholders end in the other
                // kind's suffix. Revision 0 keeps an opaque 0x01 item opaque, as decoding
                // does: `r0_ufvk_treats_p2sh_item_as_unrecognised` and
                // `r0_uivk_treats_p2sh_item_as_unrecognised` check it.
                let mut malformed: Vec<(u32, Vec<u8>)> = [0x00, 0x02, 0x03, 0xc0, 0xe0, 0xfc]
                    .into_iter()
                    .map(|typecode| (typecode, vec![34; 50]))
                    .collect();
                if revision == Revision::R2 {
                    malformed.extend([(0x01, vec![34; 50]), (0x01, policy(other))]);
                }
                for (typecode, data) in malformed {
                    if let Ok(built) = build(vec![opaque(typecode, &data), unknown.clone()]) {
                        panic!(
                            "built a {revision} container with opaque typecode {typecode:#x}, \
                             and decoding its encoding gives {:?}",
                            decode(&built)
                        );
                    }
                }

                // A well-formed item of a known typecode becomes the parsed item, and one
                // of a typecode above the metadata range stays opaque.
                let mut well_formed: Vec<(u32, Vec<u8>)> = [0x00, 0x02, 0x03]
                    .into_iter()
                    .zip(lengths)
                    .map(|(typecode, length)| (typecode, vec![34; length]))
                    .collect();
                if revision == Revision::R2 {
                    well_formed.push((0x01, policy(multipath)));
                }
                well_formed.push((0xfd, vec![34; 50]));
                for (typecode, data) in well_formed {
                    let built = build(vec![opaque(typecode, &data), unknown.clone()]).unwrap();
                    assert_eq!(
                        decode(&built).as_ref(),
                        Ok(&built),
                        "{revision}, typecode {typecode:#x}"
                    );
                    let Typecode::Data(data_typecode) = Typecode::try_from(typecode).unwrap()
                    else {
                        unreachable!("a data typecode");
                    };
                    let item = Uitem::Data(C::Item::parse(data_typecode, &data).unwrap());
                    assert!(built.items_as_parsed().contains(&item));
                    assert_eq!(built.items_as_parsed().len(), 2);
                }
            }

            // A Revision 0 container needs an item that is not transparent. The
            // constructor parses an opaque P2PKH item before it checks that, as decoding
            // does.
            assert_eq!(
                C::try_from_items(Revision::R0, vec![opaque(0x00, &vec![34; lengths[0]])]),
                Err(ParseError::OnlyTransparent)
            );
        }

        check::<Ufvk>([65, 128, 96], "/**", "/*");
        check::<Uivk>([65, 64, 64], "/*", "/**");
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

    /// The UFVK rule does not depend on the item's length or its companions: a consumer
    /// rejects the item before it reads the data.
    #[test]
    fn a_full_viewing_key_rejects_a_pq_item_of_any_shape() {
        use alloc::vec;
        use alloc::vec::Vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, PQ_FORMAT_0_TYPECODE, ParseError, Revision, Ufvk, Uitem};
        use crate::unified::Fvk;

        for length in [0usize, 32, 33, 66] {
            let pq = Uitem::Data(Fvk::Unknown {
                typecode: PQ_FORMAT_0_TYPECODE,
                data: vec![1; length],
            });
            let mut cases: Vec<(Revision, Vec<Uitem<Fvk>>)> = vec![
                (
                    Revision::R0,
                    vec![Uitem::Data(Fvk::Orchard([3; 96])), pq.clone()],
                ),
                (
                    Revision::R2,
                    vec![Uitem::Data(Fvk::Orchard([3; 96])), pq.clone()],
                ),
            ];
            // Revision 2 drops the shielded-item requirement, and an R2 UFVK may hold the
            // item alone once it is long enough to encode.
            if length >= 32 {
                cases.push((Revision::R2, vec![pq.clone()]));
            }
            for (revision, items) in cases {
                assert_eq!(
                    Ufvk::try_from_items(revision, items.clone()),
                    Err(ParseError::PqItemInFullViewingKey),
                    "{length} bytes, {revision:?}: construction"
                );
                let ufvk = Ufvk { revision, items };
                assert_eq!(
                    Ufvk::decode(&ufvk.encode(&NetworkType::Main)),
                    Err(ParseError::PqItemInFullViewingKey),
                    "{length} bytes, {revision:?}: decoding"
                );
            }
        }
    }

    /// The post-quantum item is defined for Revision 2 alone in an incoming viewing key
    /// too, also where this build carries it as an opaque item.
    #[test]
    fn a_revision_0_incoming_viewing_key_rejects_a_pq_item() {
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{
            DataTypecode, Encoding, Ivk, PQ_FORMAT_0_TYPECODE, ParseError, Revision, Typecode,
            Uitem, Uivk,
        };

        let items = vec![
            Uitem::Data(Ivk::Orchard([4; 64])),
            Uitem::Data(Ivk::Unknown {
                typecode: PQ_FORMAT_0_TYPECODE,
                data: vec![1; 33],
            }),
        ];
        let not_defined = || ParseError::NotDefinedInRevision {
            typecode: Typecode::Data(DataTypecode::PqTransparent),
            revision: Revision::R0,
        };
        assert_eq!(
            Uivk::try_from_items(Revision::R0, items.clone()),
            Err(not_defined())
        );
        let uivk = Uivk {
            revision: Revision::R0,
            items: items.clone(),
        };
        assert_eq!(
            Uivk::decode(&uivk.encode(&NetworkType::Main)),
            Err(not_defined())
        );
        assert!(Uivk::try_from_items(Revision::R2, items).is_ok());
    }

    /// Rewrites the Bech32m string `s` after `edit` changes its 5-bit data groups, with a
    /// valid checksum.
    pub(crate) fn respell(
        s: &str,
        edit: impl FnOnce(&mut alloc::vec::Vec<bech32::Fe32>),
    ) -> alloc::string::String {
        use bech32::{Fe32, primitives::iter::Fe32IterExt};

        let parsed = super::CheckedHrpstring::new::<super::Bech32mZip316>(s).unwrap();
        let hrp = parsed.hrp();
        let data = &s
            [hrp.len() + 1..s.len() - <super::Bech32mZip316 as bech32::Checksum>::CHECKSUM_LENGTH];
        let mut fes: alloc::vec::Vec<Fe32> =
            data.chars().map(|c| Fe32::from_char(c).unwrap()).collect();
        edit(&mut fes);
        fes.into_iter()
            .with_checksum::<super::Bech32mZip316>(&hrp)
            .chars()
            .collect()
    }

    /// The canonical Revision 2 strings of every container kind and network, each with
    /// at least one padding bit.
    fn revision_2_strings() -> alloc::vec::Vec<alloc::string::String> {
        use alloc::vec;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, Fvk, Ivk, PqReceiver, PqScheme, Revision, Ufvk, Uitem, Uivk};
        use crate::unified::{Address, address::Receiver};

        let pq = || Receiver::PqTransparent(PqReceiver::new(PqScheme::Bonsai, [9; 32]));
        let mut strings = vec![];
        for net in [NetworkType::Main, NetworkType::Test, NetworkType::Regtest] {
            let addresses = [
                vec![Uitem::Data(pq())],
                vec![Uitem::Data(Receiver::Orchard([3; 43])), Uitem::Data(pq())],
                vec![Uitem::Data(Receiver::Orchard([3; 43]))],
            ];
            for items in addresses {
                strings.push(
                    Address::try_from_items(Revision::R2, items)
                        .unwrap()
                        .encode(&net),
                );
            }
            strings.push(
                Uivk::try_from_items(Revision::R2, vec![Uitem::Data(Ivk::Orchard([4; 64]))])
                    .unwrap()
                    .encode(&net),
            );
            strings.push(
                Ufvk::try_from_items(Revision::R2, vec![Uitem::Data(Fvk::Orchard([5; 96]))])
                    .unwrap()
                    .encode(&net),
            );
        }
        strings
    }

    fn decodes<T: super::Encoding + PartialEq + core::fmt::Debug>(
        s: &str,
    ) -> Result<(zcash_protocol::consensus::NetworkType, super::Revision, T), super::ParseError>
    {
        T::decode(s)
    }

    /// A Revision 2 string follows BIP 350, in every container kind: an all-uppercase
    /// string decodes as its lowercase form, a mixed-case string fails, and so does a
    /// string whose padding bits are non-zero or longer than four bits.
    #[test]
    fn revision_2_strings_follow_bip_350() {
        use bech32::Fe32;

        use super::{Address, Encoding, ParseError, Ufvk, Uivk};

        fn check<T: super::Encoding + PartialEq + core::fmt::Debug>(s: &str) {
            let data_groups = s.len() - s.find('1').unwrap() - 1 - 6;
            assert_ne!(data_groups * 5 % 8, 0, "{s} has no padding bits");
            let canonical = decodes::<T>(s).unwrap();
            assert_eq!(decodes::<T>(&s.to_ascii_uppercase()), Ok(canonical), "{s}");

            let mut mixed = s.to_ascii_uppercase();
            mixed.replace_range(..1, &s[..1]);
            assert_eq!(decodes::<T>(&mixed), Err(ParseError::NotUnified), "{s}");

            // The last data group holds the padding bits; set the lowest one.
            let nonzero = respell(s, |fes| {
                let last = fes.pop().unwrap();
                fes.push(Fe32::try_from(last.to_u8() | 1).unwrap());
            });
            assert_ne!(nonzero, s);
            assert!(
                matches!(decodes::<T>(&nonzero), Err(ParseError::InvalidEncoding(_))),
                "{nonzero}"
            );
            assert!(
                matches!(
                    decodes::<T>(&nonzero.to_ascii_uppercase()),
                    Err(ParseError::InvalidEncoding(_))
                ),
                "{nonzero}"
            );
        }

        for s in revision_2_strings() {
            match &s[..2] {
                "tu" | "zu" => check::<Address>(&s),
                "uv" if s.starts_with("uvi") => check::<Uivk>(&s),
                "uv" => check::<Ufvk>(&s),
                other => panic!("unexpected prefix {other}"),
            }
        }

        // A PQ-only `tu` string has two padding bits. One more zero group makes seven,
        // which still yields the same bytes, so without the rule the container would have
        // a second spelling.
        let s = &revision_2_strings()[0];
        assert!(s.starts_with("tu1"));
        let excess = respell(s, |fes| fes.push(Fe32::Q));
        let bytes = |s: &str| {
            super::CheckedHrpstring::new::<super::Bech32mZip316>(s)
                .unwrap()
                .byte_iter()
                .collect::<alloc::vec::Vec<_>>()
        };
        assert_eq!(bytes(&excess), bytes(s));
        assert!(
            matches!(
                Address::decode(&excess),
                Err(ParseError::InvalidEncoding(_))
            ),
            "{excess}"
        );
    }

    /// Revision 0 strings are deployed, so their rules stay as they were until deployed
    /// strings are measured: an all-uppercase string has an unknown prefix, and non-zero
    /// padding bits are not checked.
    #[test]
    fn revision_0_strings_keep_their_rules() {
        use alloc::vec;
        use bech32::Fe32;
        use zcash_protocol::consensus::NetworkType;

        use super::{Encoding, ParseError, Revision, Uitem};
        use crate::unified::{Address, address::Receiver};

        let ua =
            Address::try_from_items(Revision::R0, vec![Uitem::Data(Receiver::Orchard([3; 43]))])
                .unwrap();
        let s = ua.encode(&NetworkType::Main);
        assert_eq!(
            Address::decode(&s.to_ascii_uppercase()),
            Err(ParseError::UnknownPrefix("U".into()))
        );
        let nonzero = respell(&s, |fes| {
            let last = fes.pop().unwrap();
            fes.push(Fe32::try_from(last.to_u8() | 1).unwrap());
        });
        assert_ne!(nonzero, s);
        assert_eq!(
            Address::decode(&nonzero),
            Ok((NetworkType::Main, Revision::R0, ua))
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

#[cfg(test)]
#[test]
fn hybrid_typecode_preserves_opaque_full_keys_and_future_schemes() {
    let Typecode::Data(tc) = Typecode::try_from(5u32).unwrap() else {
        panic!()
    };
    assert!(matches!(
        Fvk::parse(tc, &[1]),
        Ok(Fvk::Unknown { typecode: 5, .. })
    ));
    assert!(matches!(
        Ivk::parse(tc, &[1]),
        Ok(Ivk::Unknown { typecode: 5, .. })
    ));
    #[cfg(not(feature = "hybrid-kem"))]
    assert!(matches!(
        Receiver::parse(tc, &[1]),
        Ok(Receiver::Unknown { typecode: 5, .. })
    ));
}

/// A reader without hybrid support must refuse a PIR discovery address, because it would pay the
/// address without the discovery tag.
#[cfg(all(test, not(feature = "hybrid-kem")))]
#[test]
fn a_discovery_address_needs_hybrid_support() {
    let hybrid = Uitem::Data(Receiver::Unknown {
        typecode: 5,
        data: vec![7; 1612],
    });
    let mut ua = Address::try_from_items(Revision::R2, vec![hybrid.clone()]).unwrap();
    assert!(Address::from_decoded_r2_items(R2AddressPrefix::PirDiscovery, vec![hybrid]).is_err());
    ua.r2_prefix = Some(R2AddressPrefix::PirDiscovery);
    for (network, prefix) in [
        (NetworkType::Main, "zpir"),
        (NetworkType::Test, "zpirtest"),
        (NetworkType::Regtest, "zpirregtest"),
    ] {
        assert_eq!(
            Address::decode(&ua.encode(&network)),
            Err(ParseError::UnknownPrefix(prefix.to_string()))
        );
    }
}
