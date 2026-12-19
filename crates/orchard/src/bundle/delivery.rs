//! Opaque Action payloads for Ironwood (the delivery variant).
//!
//! A v7 Ironwood bundle of the delivery variant carries one entry per action after its
//! flags. Every entry of a bundle has the same length, which the bundle encodes once:
//! `opaquePayloadLen ‖ vOpaquePayloads`, where `opaquePayloadLen` is a canonical `compactSize`
//! from 0 to [`MAX_DELIVERY_LEN`] and each entry is exactly `opaquePayloadLen` bytes with no
//! length of its own. Consensus bounds the entries and commits to them, but never
//! interprets them: wallets use them to deliver data to the recipient of the action's
//! output, such as a key encapsulation ciphertext.

use alloc::vec::Vec;
use core::fmt;
use core::num::NonZeroUsize;

use corez::io::{self, Read, Write};
use nonempty::NonEmpty;

/// The largest length, in bytes, of a delivery entry, as a `u16`, which every length fits
/// in.
const MAX_DELIVERY_LEN_U16: u16 = 2048;

/// The largest number of bytes one action's delivery entry may hold.
pub const MAX_DELIVERY_LEN: usize = MAX_DELIVERY_LEN_U16 as usize;

/// The largest length that a `compactSize` encodes in its first byte alone.
const COMPACT_SIZE_MAX_SINGLE_BYTE: u8 = 0xfc;
/// The first byte of a `compactSize` whose value follows as a little-endian `u16`.
const COMPACT_SIZE_U16_MARKER: u8 = 0xfd;
/// The first byte of a `compactSize` whose value follows as a little-endian `u32`.
const COMPACT_SIZE_U32_MARKER: u8 = 0xfe;
/// The first byte of a `compactSize` whose value follows as a little-endian `u64`.
const COMPACT_SIZE_U64_MARKER: u8 = 0xff;

/// An error in constructing or decoding delivery data.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeliveryError {
    /// A delivery entry is longer than [`MAX_DELIVERY_LEN`] bytes.
    TooLong {
        /// The rejected length, as given or as decoded from its length prefix.
        len: u64,
    },
    /// The length prefix is not the canonical `compactSize` encoding of its value.
    NonCanonicalLength,
    /// A delivery entry does not have the length that every entry of its bundle must
    /// have.
    LengthMismatch {
        /// The length every entry must have.
        expected: DeliveryLen,
        /// The length of the entry that differs.
        found: DeliveryLen,
    },
}

impl fmt::Display for DeliveryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeliveryError::TooLong { len } => write!(
                f,
                "a delivery entry of {len} bytes is longer than {MAX_DELIVERY_LEN} bytes"
            ),
            DeliveryError::NonCanonicalLength => {
                f.write_str("the length of the delivery entries is not a canonical compactSize")
            }
            DeliveryError::LengthMismatch { expected, found } => write!(
                f,
                "a delivery entry of {found} bytes is in a bundle whose entries are {expected} \
                 bytes long"
            ),
        }
    }
}

impl core::error::Error for DeliveryError {}

impl From<DeliveryError> for io::Error {
    fn from(e: DeliveryError) -> Self {
        io::Error::new(io::ErrorKind::InvalidData, e)
    }
}

/// The length of each opaque payload, from 0 to [`MAX_DELIVERY_LEN`] bytes.
///
/// Its encoding is a canonical `compactSize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DeliveryLen(u16);

impl DeliveryLen {
    /// The shortest length an entry may have.
    pub const MIN: Self = Self(0);
    /// The longest length an entry may have, [`MAX_DELIVERY_LEN`].
    pub const MAX: Self = Self(MAX_DELIVERY_LEN_U16);

    /// Returns the length of `len` bytes, which must be from 0 to [`MAX_DELIVERY_LEN`].
    pub fn new(len: usize) -> Result<Self, DeliveryError> {
        match u16::try_from(len) {
            Ok(len) if len <= MAX_DELIVERY_LEN_U16 => Ok(Self(len)),
            _ => Err(DeliveryError::TooLong {
                len: u64::try_from(len).unwrap_or(u64::MAX),
            }),
        }
    }

    /// Returns the number of bytes.
    pub fn get(self) -> usize {
        usize::from(self.0)
    }

    /// Reads a canonical `compactSize` length from 0 to [`MAX_DELIVERY_LEN`].
    ///
    /// The value is checked before anything that it measures is read or allocated.
    pub fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let mut first = [0; 1];
        reader.read_exact(&mut first)?;
        // Each wider encoding is canonical only for values that the narrower ones cannot
        // encode.
        let (value, canonical_min): (u64, u64) = match first[0] {
            len @ 0..=COMPACT_SIZE_MAX_SINGLE_BYTE => (len.into(), 0),
            COMPACT_SIZE_U16_MARKER => {
                let mut bytes = [0; 2];
                reader.read_exact(&mut bytes)?;
                (
                    u16::from_le_bytes(bytes).into(),
                    u64::from(COMPACT_SIZE_U16_MARKER),
                )
            }
            COMPACT_SIZE_U32_MARKER => {
                let mut bytes = [0; 4];
                reader.read_exact(&mut bytes)?;
                (u32::from_le_bytes(bytes).into(), u64::from(u16::MAX) + 1)
            }
            COMPACT_SIZE_U64_MARKER => {
                let mut bytes = [0; 8];
                reader.read_exact(&mut bytes)?;
                (u64::from_le_bytes(bytes), u64::from(u32::MAX) + 1)
            }
        };
        if value < canonical_min {
            return Err(DeliveryError::NonCanonicalLength.into());
        }
        let len = usize::try_from(value).map_err(|_| DeliveryError::TooLong { len: value })?;
        Ok(Self::new(len)?)
    }

    /// Writes the length as a canonical `compactSize`: one byte for lengths below 253 and
    /// three bytes otherwise, since every length fits in a `u16`.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        match u8::try_from(self.0) {
            Ok(len) if len <= COMPACT_SIZE_MAX_SINGLE_BYTE => writer.write_all(&[len]),
            _ => {
                writer.write_all(&[COMPACT_SIZE_U16_MARKER])?;
                writer.write_all(&self.0.to_le_bytes())
            }
        }
    }
}

impl fmt::Display for DeliveryLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// One Action's opaque payload of 0 to [`MAX_DELIVERY_LEN`] bytes.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct DeliveryEntry(Vec<u8>);

impl fmt::Debug for DeliveryEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("DeliveryEntry")
            .field(&hex::encode(&self.0))
            .finish()
    }
}

impl DeliveryEntry {
    /// Constructs a delivery entry from its bytes, which must number from 0 to
    /// [`MAX_DELIVERY_LEN`].
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, DeliveryError> {
        DeliveryLen::new(bytes.len())?;
        Ok(Self(bytes))
    }

    /// Returns the bytes of the entry.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the bytes of the entry, consuming it.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }

    /// Returns the length of the entry.
    pub fn entry_len(&self) -> DeliveryLen {
        DeliveryLen::new(self.0.len()).expect("the length was checked at construction")
    }
}

impl TryFrom<Vec<u8>> for DeliveryEntry {
    type Error = DeliveryError;

    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// The delivery data of an Ironwood bundle of the delivery variant: at least one entry,
/// all of one length.
///
/// Holding the entries as one length and their concatenation makes entries of different
/// lengths unrepresentable. Its encoding is `opaquePayloadLen ‖ vOpaquePayloads`, with
/// one canonical `compactSize` length and no length before each entry.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct OpaquePayloads {
    entry_len: DeliveryLen,
    // The Action count determines how many empty payloads to commit to when the
    // length is zero. It is never serialized a second time.
    count: NonZeroUsize,
    /// The entries, each `entry_len` bytes long, one after another.
    bytes: Vec<u8>,
}

impl fmt::Debug for OpaquePayloads {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut data = f.debug_struct("OpaquePayloads");
        data.field("entry_len", &self.entry_len)
            .field("count", &self.count);
        if self.entry_len.get() != 0 {
            data.field(
                "entries",
                &self.entries().map(hex::encode).collect::<Vec<_>>(),
            );
        }
        data.finish()
    }
}

impl OpaquePayloads {
    /// Constructs delivery data from its entries, in action order, which must all have
    /// the length of the first.
    ///
    /// Returns [`DeliveryError::LengthMismatch`] for the first entry whose length differs.
    pub fn from_entries(entries: NonEmpty<DeliveryEntry>) -> Result<Self, DeliveryError> {
        let entry_len = entries.head.entry_len();
        let count = NonZeroUsize::new(entries.len()).expect("entries are nonempty");
        let mut bytes = Vec::new();
        for entry in entries {
            let found = entry.entry_len();
            if found != entry_len {
                return Err(DeliveryError::LengthMismatch {
                    expected: entry_len,
                    found,
                });
            }
            bytes.extend_from_slice(entry.as_bytes());
        }
        Ok(Self {
            entry_len,
            count,
            bytes,
        })
    }

    /// Returns the length that every entry has.
    pub fn entry_len(&self) -> DeliveryLen {
        self.entry_len
    }

    /// Returns the number of entries, which is at least one.
    pub fn num_entries(&self) -> usize {
        self.count.get()
    }

    /// Returns the entries, in action order.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = &[u8]> + DoubleEndedIterator + Clone {
        let len = self.entry_len.get();
        (0..self.num_entries()).map(move |i| &self.bytes[i * len..(i + 1) * len])
    }

    /// Returns the entry at `index`, if there is one.
    pub fn entry(&self, index: usize) -> Option<&[u8]> {
        self.entries().nth(index)
    }

    /// Reads delivery data of `num_entries` entries: the length of every entry, a
    /// canonical `compactSize` from 0 to [`MAX_DELIVERY_LEN`], then the entries, one after
    /// another.
    ///
    /// The length is checked before any entry is read. The entries are read one at a
    /// time, so memory grows only with the bytes actually read, however large
    /// `num_entries` is.
    pub fn read<R: Read>(mut reader: R, num_entries: NonZeroUsize) -> io::Result<Self> {
        let entry_len = DeliveryLen::read(&mut reader)?;
        if num_entries.get().checked_mul(entry_len.get()).is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "the delivery entries do not fit in memory",
            ));
        }
        let mut bytes = Vec::new();
        if entry_len.get() != 0 {
            let mut buffer = [0; MAX_DELIVERY_LEN];
            let entry = &mut buffer[..entry_len.get()];
            for _ in 0..num_entries.get() {
                reader.read_exact(entry)?;
                bytes.extend_from_slice(entry);
            }
        }
        Ok(Self {
            entry_len,
            count: num_entries,
            bytes,
        })
    }

    /// Writes the delivery data: the length of every entry, then the entries.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.entry_len.write(&mut writer)?;
        writer.write_all(&self.bytes)
    }
}

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use nonempty::NonEmpty;
    use proptest::{collection::vec, prelude::*};

    use super::{DeliveryEntry, DeliveryLen, MAX_DELIVERY_LEN, OpaquePayloads};

    /// An arbitrary [`DeliveryLen`].
    pub fn arb_delivery_len() -> impl Strategy<Value = DeliveryLen> {
        prop_oneof![
            Just(DeliveryLen::MIN),
            (1..=MAX_DELIVERY_LEN)
                .prop_map(|len| DeliveryLen::new(len).expect("the length is in range")),
        ]
    }

    /// An arbitrary [`DeliveryEntry`] of `len` bytes.
    pub fn arb_delivery_entry(len: DeliveryLen) -> impl Strategy<Value = DeliveryEntry> {
        vec(any::<u8>(), len.get())
            .prop_map(|bytes| DeliveryEntry::from_bytes(bytes).expect("the length is in range"))
    }

    /// Arbitrary delivery data for a bundle of `n_actions` actions, which must be at least
    /// one, with entries of an arbitrary length.
    pub fn arb_delivery(n_actions: usize) -> impl Strategy<Value = OpaquePayloads> {
        assert!(n_actions > 0, "a bundle has at least one action");
        arb_delivery_len().prop_flat_map(move |len| {
            vec(arb_delivery_entry(len), n_actions).prop_map(|entries| {
                OpaquePayloads::from_entries(
                    NonEmpty::from_vec(entries).expect("there is at least one action"),
                )
                .expect("every entry has the same length")
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        string::{String, ToString},
        vec,
        vec::Vec,
    };
    use core::num::NonZeroUsize;

    use nonempty::{NonEmpty, nonempty};
    use proptest::prelude::*;

    use super::{
        COMPACT_SIZE_U16_MARKER, COMPACT_SIZE_U32_MARKER, COMPACT_SIZE_U64_MARKER, DeliveryEntry,
        DeliveryError, DeliveryLen, MAX_DELIVERY_LEN, OpaquePayloads, testing::arb_delivery,
    };

    /// The smallest length whose `compactSize` takes three bytes.
    const FIRST_THREE_BYTE_LEN: usize = 253;
    /// The number of entries of the delivery data the decoding tests use.
    const ENTRIES: usize = 2;
    /// The length of each entry of the delivery data the decoding tests use.
    const SHORT: usize = 32;
    /// The byte every entry of the decoding tests is filled with.
    const FILL: u8 = 7;

    fn encode(delivery: &OpaquePayloads) -> Vec<u8> {
        let mut buf = Vec::new();
        delivery
            .write(&mut buf)
            .expect("writing to a Vec cannot fail");
        buf
    }

    fn entries() -> NonZeroUsize {
        NonZeroUsize::new(ENTRIES).unwrap()
    }

    /// `ENTRIES` entries of `len` bytes each, behind `prefix`.
    fn with_prefix(prefix: &[u8], len: usize) -> Vec<u8> {
        let mut bytes = prefix.to_vec();
        bytes.extend(core::iter::repeat_n(FILL, ENTRIES * len));
        bytes
    }

    /// Returns the message of the error that decoding `bytes` as `ENTRIES` entries fails
    /// with, which is the message of the [`DeliveryError`] it wraps.
    fn decode_error(bytes: &[u8]) -> String {
        OpaquePayloads::read(bytes, entries())
            .expect_err("the encoding is invalid")
            .to_string()
    }

    fn entry(len: usize) -> DeliveryEntry {
        DeliveryEntry::from_bytes(vec![FILL; len]).unwrap()
    }

    proptest! {
        #[test]
        fn round_trips(delivery in arb_delivery(ENTRIES)) {
            let encoded = encode(&delivery);
            let mut reader = &encoded[..];
            prop_assert_eq!(&OpaquePayloads::read(&mut reader, entries()).unwrap(), &delivery);
            prop_assert!(reader.is_empty());
            prop_assert_eq!(delivery.num_entries(), ENTRIES);
            prop_assert_eq!(delivery.entries().len(), ENTRIES);
            for entry in delivery.entries() {
                prop_assert_eq!(entry.len(), delivery.entry_len().get());
            }
        }
    }

    #[test]
    fn length_prefix_is_canonical_at_the_boundaries() {
        for (len, prefix_len) in [
            (0, 1),
            (1, 1),
            (FIRST_THREE_BYTE_LEN - 1, 1),
            (FIRST_THREE_BYTE_LEN, 3),
            (MAX_DELIVERY_LEN, 3),
        ] {
            let delivery = OpaquePayloads::from_entries(nonempty![entry(len), entry(len)]).unwrap();
            assert_eq!(
                encode(&delivery).len(),
                prefix_len + ENTRIES * len,
                "length {len}"
            );
        }
    }

    #[test]
    fn entries_are_one_after_another_without_lengths() {
        let delivery = OpaquePayloads::from_entries(nonempty![
            DeliveryEntry::from_bytes(vec![0, 1, 2]).unwrap(),
            DeliveryEntry::from_bytes(vec![3, 4, 5]).unwrap(),
        ])
        .unwrap();
        let three = u8::try_from(delivery.entry_len().get()).unwrap();
        assert_eq!(encode(&delivery), [three, 0, 1, 2, 3, 4, 5]);
        assert_eq!(delivery.entry(1), Some(&[3, 4, 5][..]));
        assert_eq!(delivery.entry(ENTRIES), None);
    }

    #[test]
    fn entries_must_have_one_length() {
        assert_eq!(
            OpaquePayloads::from_entries(nonempty![entry(SHORT), entry(SHORT + 1)]),
            Err(DeliveryError::LengthMismatch {
                expected: DeliveryLen::new(SHORT).unwrap(),
                found: DeliveryLen::new(SHORT + 1).unwrap(),
            })
        );
    }

    #[test]
    fn empty_payloads_keep_the_action_count() {
        let data = OpaquePayloads::from_entries(nonempty![entry(0), entry(0)]).unwrap();
        assert_eq!(data.entry_len(), DeliveryLen::MIN);
        assert_eq!(encode(&data), [0]);
        let mut reader = &[0, FILL][..];
        assert_eq!(OpaquePayloads::read(&mut reader, entries()).unwrap(), data);
        assert_eq!(reader, &[FILL]);
        assert_eq!(data.entries().len(), ENTRIES);
        assert_eq!(data.entry(ENTRIES - 1), Some(&[][..]));
        assert_eq!(data.entry(ENTRIES), None);
        assert_ne!(
            data,
            OpaquePayloads::read(&[0][..], NonZeroUsize::MIN).unwrap()
        );
        assert_eq!(
            decode_error(&[COMPACT_SIZE_U16_MARKER, 0, 0]),
            DeliveryError::NonCanonicalLength.to_string()
        );
    }

    #[test]
    fn rejects_too_long_entries() {
        let too_long = MAX_DELIVERY_LEN + 1;
        assert_eq!(
            DeliveryEntry::from_bytes(vec![0; too_long]),
            Err(DeliveryError::TooLong {
                len: u64::try_from(too_long).unwrap()
            })
        );
        assert_eq!(DeliveryLen::new(MAX_DELIVERY_LEN), Ok(DeliveryLen::MAX));
        // The length is rejected before any entry is read: none follows it here.
        let mut encoded = vec![COMPACT_SIZE_U16_MARKER];
        encoded.extend_from_slice(&u16::try_from(too_long).unwrap().to_le_bytes());
        assert_eq!(
            decode_error(&encoded),
            DeliveryError::TooLong {
                len: u64::try_from(too_long).unwrap()
            }
            .to_string()
        );
        let mut huge = vec![COMPACT_SIZE_U64_MARKER];
        huge.extend_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            decode_error(&huge),
            DeliveryError::TooLong { len: u64::MAX }.to_string()
        );
    }

    #[test]
    fn rejects_non_canonical_lengths() {
        let short = u16::try_from(SHORT).unwrap();
        let mut wide = vec![COMPACT_SIZE_U16_MARKER];
        wide.extend_from_slice(&short.to_le_bytes());
        let mut wider = vec![COMPACT_SIZE_U32_MARKER];
        wider.extend_from_slice(&u32::from(short).to_le_bytes());
        let mut widest = vec![COMPACT_SIZE_U64_MARKER];
        widest.extend_from_slice(&u64::from(short).to_le_bytes());
        for prefix in [wide, wider, widest] {
            assert_eq!(
                decode_error(&with_prefix(&prefix, SHORT)),
                DeliveryError::NonCanonicalLength.to_string(),
                "prefix {prefix:02x?}"
            );
        }
    }

    #[test]
    fn rejects_truncated_data() {
        let short = u8::try_from(SHORT).unwrap();
        let mut encoded = with_prefix(&[short], SHORT);
        encoded.pop();
        let err = OpaquePayloads::read(&encoded[..], entries()).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::UnexpectedEof);
    }

    /// A count of entries far beyond what the input holds fails as truncated input, after
    /// reading what is there, without first making room for every entry it counts.
    #[test]
    fn huge_counts_fail_on_the_input_not_on_memory() {
        let longest = DeliveryLen::new(MAX_DELIVERY_LEN).unwrap();
        // Entries of the longest length, as many as still have a representable total size.
        let huge = NonZeroUsize::new(usize::MAX / MAX_DELIVERY_LEN).unwrap();
        let mut encoded = Vec::new();
        longest.write(&mut encoded).unwrap();
        encoded.extend(core::iter::repeat_n(FILL, ENTRIES * MAX_DELIVERY_LEN));
        let err = OpaquePayloads::read(&encoded[..], huge).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn debug_shows_each_entry() {
        let delivery = OpaquePayloads::from_entries(NonEmpty::new(
            DeliveryEntry::from_bytes(vec![0xab]).unwrap(),
        ))
        .unwrap();
        let debug = alloc::format!("{delivery:?}");
        assert!(debug.contains("\"ab\""), "{debug}");
    }
}
