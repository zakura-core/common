//! Opaque Action Payloads for Ironwood.
//!
//! A v7 Ironwood bundle of the opaque payload variant carries one payload per action after its
//! flags. Every payload of a bundle has the same length, which the bundle encodes once:
//! `opaquePayloadLen ‖ vOpaquePayloads`, where `opaquePayloadLen` is a canonical `compactSize`
//! from 0 to [`MAX_OPAQUE_PAYLOAD_LEN`] and each payload is exactly `opaquePayloadLen` bytes with no
//! length of its own. Consensus bounds the payloads and commits to them, but never
//! interprets them: wallets use them to deliver data to the recipient of the action's
//! output, such as a key encapsulation ciphertext.

use alloc::vec::Vec;
use core::fmt;
use core::num::NonZeroUsize;

use corez::io::{self, Read, Write};
use nonempty::NonEmpty;

/// The largest length, in bytes, of an opaque payload, as a `u16`, which every length fits
/// in.
const MAX_OPAQUE_PAYLOAD_LEN_U16: u16 = 2048;

/// The largest number of bytes one action's opaque payload may hold.
pub const MAX_OPAQUE_PAYLOAD_LEN: usize = MAX_OPAQUE_PAYLOAD_LEN_U16 as usize;

/// The largest length that a `compactSize` encodes in its first byte alone.
const COMPACT_SIZE_MAX_SINGLE_BYTE: u8 = 0xfc;
/// The first byte of a `compactSize` whose value follows as a little-endian `u16`.
const COMPACT_SIZE_U16_MARKER: u8 = 0xfd;
/// The first byte of a `compactSize` whose value follows as a little-endian `u32`.
const COMPACT_SIZE_U32_MARKER: u8 = 0xfe;
/// The first byte of a `compactSize` whose value follows as a little-endian `u64`.
const COMPACT_SIZE_U64_MARKER: u8 = 0xff;

/// An error in constructing or decoding opaque payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OpaquePayloadError {
    /// An opaque payload is longer than [`MAX_OPAQUE_PAYLOAD_LEN`] bytes.
    TooLong {
        /// The rejected length, as given or as decoded from its length prefix.
        len: u64,
    },
    /// The length prefix is not the canonical `compactSize` encoding of its value.
    NonCanonicalLength,
    /// An opaque payload does not have the length that every payload of its bundle must
    /// have.
    LengthMismatch {
        /// The length every payload must have.
        expected: OpaquePayloadLen,
        /// The length of the payload that differs.
        found: OpaquePayloadLen,
    },
}

impl fmt::Display for OpaquePayloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OpaquePayloadError::TooLong { len } => write!(
                f,
                "an opaque payload of {len} bytes is longer than {MAX_OPAQUE_PAYLOAD_LEN} bytes"
            ),
            OpaquePayloadError::NonCanonicalLength => {
                f.write_str("the length of the opaque payloads is not a canonical compactSize")
            }
            OpaquePayloadError::LengthMismatch { expected, found } => write!(
                f,
                "an opaque payload of {found} bytes is in a bundle whose payloads are {expected} \
                 bytes long"
            ),
        }
    }
}

impl core::error::Error for OpaquePayloadError {}

impl From<OpaquePayloadError> for io::Error {
    fn from(e: OpaquePayloadError) -> Self {
        io::Error::new(io::ErrorKind::InvalidData, e)
    }
}

/// The length of each opaque payload, from 0 to [`MAX_OPAQUE_PAYLOAD_LEN`] bytes.
///
/// Its encoding is a canonical `compactSize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpaquePayloadLen(u16);

impl OpaquePayloadLen {
    /// The shortest length a payload may have.
    pub const MIN: Self = Self(0);
    /// The longest length a payload may have, [`MAX_OPAQUE_PAYLOAD_LEN`].
    pub const MAX: Self = Self(MAX_OPAQUE_PAYLOAD_LEN_U16);

    /// Returns the length of `len` bytes, which must be from 0 to [`MAX_OPAQUE_PAYLOAD_LEN`].
    pub fn new(len: usize) -> Result<Self, OpaquePayloadError> {
        match u16::try_from(len) {
            Ok(len) if len <= MAX_OPAQUE_PAYLOAD_LEN_U16 => Ok(Self(len)),
            _ => Err(OpaquePayloadError::TooLong {
                len: u64::try_from(len).unwrap_or(u64::MAX),
            }),
        }
    }

    /// Returns the number of bytes.
    pub fn get(self) -> usize {
        usize::from(self.0)
    }

    /// Reads a canonical `compactSize` length from 0 to [`MAX_OPAQUE_PAYLOAD_LEN`].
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
            return Err(OpaquePayloadError::NonCanonicalLength.into());
        }
        let len = usize::try_from(value).map_err(|_| OpaquePayloadError::TooLong { len: value })?;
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

impl fmt::Display for OpaquePayloadLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// One Action's opaque payload of 0 to [`MAX_OPAQUE_PAYLOAD_LEN`] bytes.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct OpaquePayload(Vec<u8>);

impl fmt::Debug for OpaquePayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("OpaquePayload")
            .field(&hex::encode(&self.0))
            .finish()
    }
}

impl OpaquePayload {
    /// Constructs an opaque payload from its bytes, which must number from 0 to
    /// [`MAX_OPAQUE_PAYLOAD_LEN`].
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, OpaquePayloadError> {
        OpaquePayloadLen::new(bytes.len())?;
        Ok(Self(bytes))
    }

    /// Returns the bytes of the payload.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the bytes of the payload, consuming it.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }

    /// Returns the length of the payload.
    pub fn payload_len(&self) -> OpaquePayloadLen {
        OpaquePayloadLen::new(self.0.len()).expect("the length was checked at construction")
    }
}

impl TryFrom<Vec<u8>> for OpaquePayload {
    type Error = OpaquePayloadError;

    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// One opaque payload per Ironwood action. The collection is nonempty and every
/// payload has the same length.
///
/// Holding the payloads as one length and their concatenation makes payloads of different
/// lengths unrepresentable. Its encoding is `opaquePayloadLen ‖ vOpaquePayloads`, with
/// one canonical `compactSize` length and no length before each payload.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct OpaquePayloads {
    payload_len: OpaquePayloadLen,
    // The Action count determines how many empty payloads to commit to when the
    // length is zero. It is never serialized a second time.
    count: NonZeroUsize,
    /// The payloads, each `payload_len` bytes long, one after another.
    bytes: Vec<u8>,
}

impl fmt::Debug for OpaquePayloads {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut data = f.debug_struct("OpaquePayloads");
        data.field("payload_len", &self.payload_len)
            .field("count", &self.count);
        if self.payload_len.get() != 0 {
            data.field(
                "payloads",
                &self.payloads().map(hex::encode).collect::<Vec<_>>(),
            );
        }
        data.finish()
    }
}

impl OpaquePayloads {
    /// Collects one payload per action in action order. All must have the same length.
    ///
    /// Returns [`OpaquePayloadError::LengthMismatch`] for the first payload whose length differs.
    pub fn from_payloads(payloads: NonEmpty<OpaquePayload>) -> Result<Self, OpaquePayloadError> {
        let payload_len = payloads.head.payload_len();
        let count = NonZeroUsize::new(payloads.len()).expect("payloads are nonempty");
        let mut bytes = Vec::new();
        for payload in payloads {
            let found = payload.payload_len();
            if found != payload_len {
                return Err(OpaquePayloadError::LengthMismatch {
                    expected: payload_len,
                    found,
                });
            }
            bytes.extend_from_slice(payload.as_bytes());
        }
        Ok(Self {
            payload_len,
            count,
            bytes,
        })
    }

    /// Returns the length that every payload has.
    pub fn payload_len(&self) -> OpaquePayloadLen {
        self.payload_len
    }

    /// Returns the number of payloads, which is at least one.
    pub fn payload_count(&self) -> usize {
        self.count.get()
    }

    /// Returns the payloads, in action order.
    pub fn payloads(&self) -> impl ExactSizeIterator<Item = &[u8]> + DoubleEndedIterator + Clone {
        let len = self.payload_len.get();
        (0..self.payload_count()).map(move |i| &self.bytes[i * len..(i + 1) * len])
    }

    /// Returns the payload at `index`, if there is one.
    pub fn payload(&self, index: usize) -> Option<&[u8]> {
        self.payloads().nth(index)
    }

    /// Reads opaque payloads of `payload_count` payloads: the length of every payload, a
    /// canonical `compactSize` from 0 to [`MAX_OPAQUE_PAYLOAD_LEN`], then the payloads, one after
    /// another.
    ///
    /// The length is checked before any payload is read. The payloads are read one at a
    /// time, so memory grows only with the bytes actually read, however large
    /// `payload_count` is.
    pub fn read<R: Read>(mut reader: R, payload_count: NonZeroUsize) -> io::Result<Self> {
        let payload_len = OpaquePayloadLen::read(&mut reader)?;
        if payload_count.get().checked_mul(payload_len.get()).is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "the opaque payloads do not fit in memory",
            ));
        }
        let mut bytes = Vec::new();
        if payload_len.get() != 0 {
            let mut buffer = [0; MAX_OPAQUE_PAYLOAD_LEN];
            let payload = &mut buffer[..payload_len.get()];
            for _ in 0..payload_count.get() {
                reader.read_exact(payload)?;
                bytes.extend_from_slice(payload);
            }
        }
        Ok(Self {
            payload_len,
            count: payload_count,
            bytes,
        })
    }

    /// Writes the opaque payloads: the length of every payload, then the payloads.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        self.payload_len.write(&mut writer)?;
        writer.write_all(&self.bytes)
    }
}

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use nonempty::NonEmpty;
    use proptest::{collection::vec, prelude::*};

    use super::{MAX_OPAQUE_PAYLOAD_LEN, OpaquePayload, OpaquePayloadLen, OpaquePayloads};

    /// An arbitrary [`OpaquePayloadLen`].
    pub fn arb_opaque_payload_len() -> impl Strategy<Value = OpaquePayloadLen> {
        prop_oneof![
            Just(OpaquePayloadLen::MIN),
            (1..=MAX_OPAQUE_PAYLOAD_LEN)
                .prop_map(|len| OpaquePayloadLen::new(len).expect("the length is in range")),
        ]
    }

    /// An arbitrary [`OpaquePayload`] of `len` bytes.
    pub fn arb_opaque_payload(len: OpaquePayloadLen) -> impl Strategy<Value = OpaquePayload> {
        vec(any::<u8>(), len.get())
            .prop_map(|bytes| OpaquePayload::from_bytes(bytes).expect("the length is in range"))
    }

    /// Arbitrary opaque payloads for a bundle of `n_actions` actions, which must be at least
    /// one, with payloads of an arbitrary length.
    pub fn arb_opaque_payloads(n_actions: usize) -> impl Strategy<Value = OpaquePayloads> {
        assert!(n_actions > 0, "a bundle has at least one action");
        arb_opaque_payload_len().prop_flat_map(move |len| {
            vec(arb_opaque_payload(len), n_actions).prop_map(|payloads| {
                OpaquePayloads::from_payloads(
                    NonEmpty::from_vec(payloads).expect("there is at least one action"),
                )
                .expect("every payload has the same length")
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
        COMPACT_SIZE_U16_MARKER, COMPACT_SIZE_U32_MARKER, COMPACT_SIZE_U64_MARKER,
        MAX_OPAQUE_PAYLOAD_LEN, OpaquePayload, OpaquePayloadError, OpaquePayloadLen,
        OpaquePayloads, testing::arb_opaque_payloads,
    };

    /// The smallest length whose `compactSize` takes three bytes.
    const FIRST_THREE_BYTE_LEN: usize = 253;
    /// The number of payloads of the opaque payloads the decoding tests use.
    const ENTRIES: usize = 2;
    /// The length of each payload of the opaque payloads the decoding tests use.
    const SHORT: usize = 32;
    /// The byte every payload of the decoding tests is filled with.
    const FILL: u8 = 7;

    fn encode(opaque_payloads: &OpaquePayloads) -> Vec<u8> {
        let mut buf = Vec::new();
        opaque_payloads
            .write(&mut buf)
            .expect("writing to a Vec cannot fail");
        buf
    }

    fn payloads() -> NonZeroUsize {
        NonZeroUsize::new(ENTRIES).unwrap()
    }

    /// `ENTRIES` payloads of `len` bytes each, behind `prefix`.
    fn with_prefix(prefix: &[u8], len: usize) -> Vec<u8> {
        let mut bytes = prefix.to_vec();
        bytes.extend(core::iter::repeat_n(FILL, ENTRIES * len));
        bytes
    }

    /// Returns the message of the error that decoding `bytes` as `ENTRIES` payloads fails
    /// with, which is the message of the [`OpaquePayloadError`] it wraps.
    fn decode_error(bytes: &[u8]) -> String {
        OpaquePayloads::read(bytes, payloads())
            .expect_err("the encoding is invalid")
            .to_string()
    }

    fn payload(len: usize) -> OpaquePayload {
        OpaquePayload::from_bytes(vec![FILL; len]).unwrap()
    }

    proptest! {
        #[test]
        fn round_trips(opaque_payloads in arb_opaque_payloads(ENTRIES)) {
            let encoded = encode(&opaque_payloads);
            let mut reader = &encoded[..];
            prop_assert_eq!(&OpaquePayloads::read(&mut reader, payloads()).unwrap(), &opaque_payloads);
            prop_assert!(reader.is_empty());
            prop_assert_eq!(opaque_payloads.payload_count(), ENTRIES);
            prop_assert_eq!(opaque_payloads.payloads().len(), ENTRIES);
            for payload in opaque_payloads.payloads() {
                prop_assert_eq!(payload.len(), opaque_payloads.payload_len().get());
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
            (MAX_OPAQUE_PAYLOAD_LEN, 3),
        ] {
            let opaque_payloads =
                OpaquePayloads::from_payloads(nonempty![payload(len), payload(len)]).unwrap();
            assert_eq!(
                encode(&opaque_payloads).len(),
                prefix_len + ENTRIES * len,
                "length {len}"
            );
        }
    }

    #[test]
    fn entries_are_one_after_another_without_lengths() {
        let opaque_payloads = OpaquePayloads::from_payloads(nonempty![
            OpaquePayload::from_bytes(vec![0, 1, 2]).unwrap(),
            OpaquePayload::from_bytes(vec![3, 4, 5]).unwrap(),
        ])
        .unwrap();
        let three = u8::try_from(opaque_payloads.payload_len().get()).unwrap();
        assert_eq!(encode(&opaque_payloads), [three, 0, 1, 2, 3, 4, 5]);
        assert_eq!(opaque_payloads.payload(1), Some(&[3, 4, 5][..]));
        assert_eq!(opaque_payloads.payload(ENTRIES), None);
    }

    #[test]
    fn entries_must_have_one_length() {
        assert_eq!(
            OpaquePayloads::from_payloads(nonempty![payload(SHORT), payload(SHORT + 1)]),
            Err(OpaquePayloadError::LengthMismatch {
                expected: OpaquePayloadLen::new(SHORT).unwrap(),
                found: OpaquePayloadLen::new(SHORT + 1).unwrap(),
            })
        );
    }

    #[test]
    fn empty_payloads_keep_the_action_count() {
        let data = OpaquePayloads::from_payloads(nonempty![payload(0), payload(0)]).unwrap();
        assert_eq!(data.payload_len(), OpaquePayloadLen::MIN);
        assert_eq!(encode(&data), [0]);
        let mut reader = &[0, FILL][..];
        assert_eq!(OpaquePayloads::read(&mut reader, payloads()).unwrap(), data);
        assert_eq!(reader, &[FILL]);
        assert_eq!(data.payloads().len(), ENTRIES);
        assert_eq!(data.payload(ENTRIES - 1), Some(&[][..]));
        assert_eq!(data.payload(ENTRIES), None);
        assert_ne!(
            data,
            OpaquePayloads::read(&[0][..], NonZeroUsize::MIN).unwrap()
        );
        assert_eq!(
            decode_error(&[COMPACT_SIZE_U16_MARKER, 0, 0]),
            OpaquePayloadError::NonCanonicalLength.to_string()
        );
    }

    #[test]
    fn rejects_too_long_entries() {
        let too_long = MAX_OPAQUE_PAYLOAD_LEN + 1;
        assert_eq!(
            OpaquePayload::from_bytes(vec![0; too_long]),
            Err(OpaquePayloadError::TooLong {
                len: u64::try_from(too_long).unwrap()
            })
        );
        assert_eq!(
            OpaquePayloadLen::new(MAX_OPAQUE_PAYLOAD_LEN),
            Ok(OpaquePayloadLen::MAX)
        );
        // The length is rejected before any payload is read: none follows it here.
        let mut encoded = vec![COMPACT_SIZE_U16_MARKER];
        encoded.extend_from_slice(&u16::try_from(too_long).unwrap().to_le_bytes());
        assert_eq!(
            decode_error(&encoded),
            OpaquePayloadError::TooLong {
                len: u64::try_from(too_long).unwrap()
            }
            .to_string()
        );
        let mut huge = vec![COMPACT_SIZE_U64_MARKER];
        huge.extend_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            decode_error(&huge),
            OpaquePayloadError::TooLong { len: u64::MAX }.to_string()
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
                OpaquePayloadError::NonCanonicalLength.to_string(),
                "prefix {prefix:02x?}"
            );
        }
    }

    #[test]
    fn rejects_truncated_data() {
        let short = u8::try_from(SHORT).unwrap();
        let mut encoded = with_prefix(&[short], SHORT);
        encoded.pop();
        let err = OpaquePayloads::read(&encoded[..], payloads()).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::UnexpectedEof);
    }

    /// A count of payloads far beyond what the input holds fails as truncated input, after
    /// reading what is there, without first making room for every payload it counts.
    #[test]
    fn huge_counts_fail_on_the_input_not_on_memory() {
        let longest = OpaquePayloadLen::new(MAX_OPAQUE_PAYLOAD_LEN).unwrap();
        // Entries of the longest length, as many as still have a representable total size.
        let huge = NonZeroUsize::new(usize::MAX / MAX_OPAQUE_PAYLOAD_LEN).unwrap();
        let mut encoded = Vec::new();
        longest.write(&mut encoded).unwrap();
        encoded.extend(core::iter::repeat_n(FILL, ENTRIES * MAX_OPAQUE_PAYLOAD_LEN));
        let err = OpaquePayloads::read(&encoded[..], huge).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn debug_shows_each_entry() {
        let opaque_payloads = OpaquePayloads::from_payloads(NonEmpty::new(
            OpaquePayload::from_bytes(vec![0xab]).unwrap(),
        ))
        .unwrap();
        let debug = alloc::format!("{opaque_payloads:?}");
        assert!(debug.contains("\"ab\""), "{debug}");
    }
}
