//! The opaque per-action delivery data of the Ironwood delivery bundle variant.
//!
//! A v7 Ironwood bundle of the delivery variant carries one byte string per action after
//! its flags. Consensus bounds its length and commits to it, but never interprets it:
//! wallets use it to deliver data to the recipient of the action's output, such as a
//! key encapsulation ciphertext.

use alloc::vec::Vec;
use core::fmt;
use corez::io::{self, Read, Write};

/// The largest number of bytes one action's delivery data may hold.
pub const MAX_DELIVERY_LEN: usize = 2048;

/// The largest length that a `compactSize` encodes in its first byte alone.
const COMPACT_SIZE_MAX_SINGLE_BYTE: u8 = 0xfc;
/// The first byte of a `compactSize` whose value follows as a little-endian `u16`.
const COMPACT_SIZE_U16_MARKER: u8 = 0xfd;
/// The first byte of a `compactSize` whose value follows as a little-endian `u32`.
const COMPACT_SIZE_U32_MARKER: u8 = 0xfe;
/// The first byte of a `compactSize` whose value follows as a little-endian `u64`.
const COMPACT_SIZE_U64_MARKER: u8 = 0xff;

/// One action's delivery data: an opaque byte string of at most [`MAX_DELIVERY_LEN`]
/// bytes.
///
/// Its encoding is `compactSize(len) || bytes[len]`, with a canonical `compactSize`.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub struct DeliveryBytes(Vec<u8>);

impl fmt::Debug for DeliveryBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("DeliveryBytes")
            .field(&hex::encode(&self.0))
            .finish()
    }
}

/// An error in constructing or decoding [`DeliveryBytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeliveryError {
    /// The delivery data is longer than [`MAX_DELIVERY_LEN`] bytes.
    TooLong {
        /// The length of the rejected data, or of its encoded length prefix.
        len: u64,
    },
    /// The length prefix is not the canonical `compactSize` encoding of its value.
    NonCanonicalLength,
}

impl fmt::Display for DeliveryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeliveryError::TooLong { len } => write!(
                f,
                "delivery data of {len} bytes is longer than {MAX_DELIVERY_LEN} bytes"
            ),
            DeliveryError::NonCanonicalLength => {
                f.write_str("the length of the delivery data is not a canonical compactSize")
            }
        }
    }
}

impl core::error::Error for DeliveryError {}

impl From<DeliveryError> for io::Error {
    fn from(e: DeliveryError) -> Self {
        io::Error::new(io::ErrorKind::InvalidData, e)
    }
}

impl DeliveryBytes {
    /// Delivery data with no bytes.
    pub fn empty() -> Self {
        Self(Vec::new())
    }

    /// Constructs delivery data from its bytes, which must number at most
    /// [`MAX_DELIVERY_LEN`].
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, DeliveryError> {
        if bytes.len() > MAX_DELIVERY_LEN {
            return Err(DeliveryError::TooLong {
                len: bytes.len() as u64,
            });
        }
        Ok(Self(bytes))
    }

    /// Returns the bytes of the delivery data.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Returns the bytes of the delivery data, consuming it.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }

    /// Returns the number of bytes of the delivery data.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` if the delivery data has no bytes.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Reads delivery data: a canonical `compactSize` length of at most
    /// [`MAX_DELIVERY_LEN`], then that many bytes.
    ///
    /// The length is checked before any of the data is read or allocated.
    pub fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let len = read_len(&mut reader)?;
        let mut bytes = alloc::vec![0; len];
        reader.read_exact(&mut bytes)?;
        Ok(Self(bytes))
    }

    /// Writes the delivery data: its `compactSize` length, then its bytes.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_all(&self.encoded_len_prefix())?;
        writer.write_all(&self.0)
    }

    /// Returns the canonical `compactSize` encoding of the length, which is one byte below
    /// [`COMPACT_SIZE_U16_MARKER`] and three bytes otherwise, since every length fits in a
    /// `u16`.
    fn encoded_len_prefix(&self) -> Vec<u8> {
        match u8::try_from(self.0.len()) {
            Ok(len) if len <= COMPACT_SIZE_MAX_SINGLE_BYTE => alloc::vec![len],
            _ => {
                let len = u16::try_from(self.0.len())
                    .expect("delivery data is at most MAX_DELIVERY_LEN bytes long");
                let mut prefix = alloc::vec![COMPACT_SIZE_U16_MARKER];
                prefix.extend_from_slice(&len.to_le_bytes());
                prefix
            }
        }
    }
}

impl TryFrom<Vec<u8>> for DeliveryBytes {
    type Error = DeliveryError;

    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// Reads a canonical `compactSize` length prefix and checks it against
/// [`MAX_DELIVERY_LEN`].
fn read_len<R: Read>(mut reader: R) -> io::Result<usize> {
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
    match usize::try_from(value) {
        Ok(len) if len <= MAX_DELIVERY_LEN => Ok(len),
        _ => Err(DeliveryError::TooLong { len: value }.into()),
    }
}

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use alloc::vec::Vec;

    use proptest::{collection::vec, prelude::*};

    use super::{DeliveryBytes, MAX_DELIVERY_LEN};

    /// An arbitrary [`DeliveryBytes`] of any length up to [`MAX_DELIVERY_LEN`].
    pub fn arb_delivery_bytes() -> impl Strategy<Value = DeliveryBytes> {
        vec(any::<u8>(), 0..=MAX_DELIVERY_LEN)
            .prop_map(|bytes| DeliveryBytes::from_bytes(bytes).expect("the length is in range"))
    }

    /// Arbitrary delivery data for a bundle of `n_actions` actions.
    pub fn arb_delivery(n_actions: usize) -> impl Strategy<Value = Vec<DeliveryBytes>> {
        vec(arb_delivery_bytes(), n_actions)
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        string::{String, ToString},
        vec::Vec,
    };

    use proptest::prelude::*;

    use super::{
        COMPACT_SIZE_U16_MARKER, COMPACT_SIZE_U32_MARKER, COMPACT_SIZE_U64_MARKER, DeliveryBytes,
        DeliveryError, MAX_DELIVERY_LEN, testing::arb_delivery_bytes,
    };

    /// The smallest length whose `compactSize` takes three bytes.
    const FIRST_THREE_BYTE_LEN: usize = 253;

    fn encode(delivery: &DeliveryBytes) -> Vec<u8> {
        let mut buf = Vec::new();
        delivery
            .write(&mut buf)
            .expect("writing to a Vec cannot fail");
        buf
    }

    /// Returns the message of the error that decoding `bytes` fails with, which is the
    /// message of the [`DeliveryError`] it wraps.
    fn decode_error(bytes: &[u8]) -> String {
        DeliveryBytes::read(bytes)
            .expect_err("the encoding is invalid")
            .to_string()
    }

    proptest! {
        #[test]
        fn round_trips(delivery in arb_delivery_bytes()) {
            let encoded = encode(&delivery);
            let mut reader = &encoded[..];
            prop_assert_eq!(DeliveryBytes::read(&mut reader).unwrap(), delivery);
            prop_assert!(reader.is_empty());
        }
    }

    #[test]
    fn length_prefix_is_canonical_at_the_boundaries() {
        for (len, prefix_len) in [
            (0, 1),
            (FIRST_THREE_BYTE_LEN - 1, 1),
            (FIRST_THREE_BYTE_LEN, 3),
            (MAX_DELIVERY_LEN, 3),
        ] {
            let delivery = DeliveryBytes::from_bytes(alloc::vec![0; len]).unwrap();
            assert_eq!(encode(&delivery).len(), prefix_len + len, "length {len}");
        }
    }

    #[test]
    fn rejects_too_long_data() {
        assert_eq!(
            DeliveryBytes::from_bytes(alloc::vec![0; MAX_DELIVERY_LEN + 1]),
            Err(DeliveryError::TooLong {
                len: (MAX_DELIVERY_LEN + 1) as u64
            })
        );
        // The length is rejected before any data is read: none follows it here.
        let too_long = u16::try_from(MAX_DELIVERY_LEN + 1).unwrap();
        let mut encoded = alloc::vec![COMPACT_SIZE_U16_MARKER];
        encoded.extend_from_slice(&too_long.to_le_bytes());
        assert_eq!(
            decode_error(&encoded),
            DeliveryError::TooLong {
                len: (MAX_DELIVERY_LEN + 1) as u64
            }
            .to_string()
        );
        let mut huge = alloc::vec![COMPACT_SIZE_U64_MARKER];
        huge.extend_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            decode_error(&huge),
            DeliveryError::TooLong { len: u64::MAX }.to_string()
        );
    }

    #[test]
    fn rejects_non_canonical_lengths() {
        let small = 32u16;
        let mut wide = alloc::vec![COMPACT_SIZE_U16_MARKER];
        wide.extend_from_slice(&small.to_le_bytes());
        wide.extend_from_slice(&[0; 32]);
        assert_eq!(
            decode_error(&wide),
            DeliveryError::NonCanonicalLength.to_string()
        );

        let mut wider = alloc::vec![COMPACT_SIZE_U32_MARKER];
        wider.extend_from_slice(&u32::from(small).to_le_bytes());
        assert_eq!(
            decode_error(&wider),
            DeliveryError::NonCanonicalLength.to_string()
        );
    }

    #[test]
    fn rejects_truncated_data() {
        let delivery = DeliveryBytes::from_bytes(alloc::vec![7; 32]).unwrap();
        let encoded = encode(&delivery);
        let err = DeliveryBytes::read(&encoded[..encoded.len() - 1]).unwrap_err();
        assert_eq!(err.kind(), corez::io::ErrorKind::UnexpectedEof);
    }
}
