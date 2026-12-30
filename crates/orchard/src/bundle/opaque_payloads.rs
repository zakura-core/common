//! Fixed-width public payloads for Ironwood. The output count
//! supplies the framing. Neither lengths nor indices appear on the wire.

use alloc::vec::Vec;
use core::{fmt, num::NonZeroUsize};
use corez::io::{self, Read, Write};
use nonempty::NonEmpty;

/// Bytes per JoinSplit output, including padding. This accommodates a 1,658-byte
/// compact Kemeleon encoding and up to 32 bytes of discovery data.
pub const OPAQUE_PAYLOAD_LEN: usize = 1_690;

/// An output's opaque payload has the wrong size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpaquePayloadError {
    /// Number of bytes supplied.
    pub found: usize,
}
impl fmt::Display for OpaquePayloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "expected {OPAQUE_PAYLOAD_LEN} bytes for an Ironwood payload, got {}",
            self.found
        )
    }
}
impl core::error::Error for OpaquePayloadError {}

/// One validated Action payload.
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
    /// Heap bytes reserved by this buffer, including spare capacity.
    pub fn heap_bytes(&self) -> usize {
        self.0.capacity()
    }

    /// Checks the size before accepting the payload.
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, OpaquePayloadError> {
        if bytes.len() != OPAQUE_PAYLOAD_LEN {
            return Err(OpaquePayloadError { found: bytes.len() });
        }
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
}

impl TryFrom<Vec<u8>> for OpaquePayload {
    type Error = OpaquePayloadError;

    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        Self::from_bytes(bytes)
    }
}

/// One fixed-size payload per Action in final Action order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OpaquePayloads(Vec<u8>);

impl OpaquePayloads {
    /// Concatenates a nonempty list of checked payloads.
    pub fn from_payloads(payloads: NonEmpty<OpaquePayload>) -> Self {
        Self(
            payloads
                .into_iter()
                .flat_map(OpaquePayload::into_bytes)
                .collect(),
        )
    }
    /// Number of Actions covered by this vector.
    pub fn payload_count(&self) -> usize {
        self.0.len() / OPAQUE_PAYLOAD_LEN
    }
    /// Iterates in Action order.
    pub fn payloads(&self) -> impl ExactSizeIterator<Item = &[u8]> + DoubleEndedIterator + Clone {
        self.0
            .as_chunks::<OPAQUE_PAYLOAD_LEN>()
            .0
            .iter()
            .map(|entry| entry.as_slice())
    }
    /// Returns the payload at the given Action index.
    pub fn payload(&self, index: usize) -> Option<&[u8]> {
        self.payloads().nth(index)
    }
    /// Reads the payloads from the bounded effecting data. The enclosing
    /// decoder checks exhaustion. Grow only as bytes arrive.
    pub fn read<R: Read>(mut reader: R, payload_count: NonZeroUsize) -> io::Result<Self> {
        let size = payload_count
            .get()
            .checked_mul(OPAQUE_PAYLOAD_LEN)
            .filter(|size| *size <= isize::MAX as usize)
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "Ironwood payload size overflow")
            })?;
        let mut bytes = Vec::new();
        let mut entry = [0; OPAQUE_PAYLOAD_LEN];
        while bytes.len() < size {
            reader.read_exact(&mut entry)?;
            bytes.extend_from_slice(&entry);
        }
        Ok(Self(bytes))
    }
    /// Writes only the concatenated payload bytes.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_all(&self.0)
    }
}

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
pub mod testing {
    use super::*;
    use proptest::{collection::vec, prelude::*};
    /// Generates one full payload.
    pub fn arb_opaque_payload() -> impl Strategy<Value = OpaquePayload> {
        vec(any::<u8>(), OPAQUE_PAYLOAD_LEN).prop_map(OpaquePayload)
    }
    /// Generates payloads for a nonempty bundle.
    pub fn arb_opaque_payloads(n_actions: usize) -> impl Strategy<Value = OpaquePayloads> {
        assert!(n_actions > 0);
        vec(arb_opaque_payload(), n_actions)
            .prop_map(|v| OpaquePayloads::from_payloads(NonEmpty::from_vec(v).unwrap()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn round_trip(entries in testing::arb_opaque_payloads(2)) {
            let mut wire = Vec::new();
            entries.write(&mut wire).unwrap();
            prop_assert_eq!(wire.len(), 2 * OPAQUE_PAYLOAD_LEN);
            let (first, second) = wire.split_at(OPAQUE_PAYLOAD_LEN);
            prop_assert_eq!(first, entries.payload(0).unwrap());
            prop_assert_eq!(second, entries.payload(1).unwrap());

            let decoded = OpaquePayloads::read(&wire[..], NonZeroUsize::new(2).unwrap()).unwrap();
            prop_assert_eq!(decoded, entries);
        }
    }

    #[test]
    fn rejects_wrong_sizes_and_overflow() {
        // The previous variable-length format allowed payloads up to 2,048 bytes.
        const PREVIOUS_MAX_LEN: usize = 2_048;
        const PREVIOUS_FIXED_LEN: usize = 1_952;
        for n in [
            0,
            OPAQUE_PAYLOAD_LEN - 1,
            OPAQUE_PAYLOAD_LEN + 1,
            1_600,
            PREVIOUS_FIXED_LEN,
            PREVIOUS_MAX_LEN,
        ] {
            assert_eq!(OpaquePayload::from_bytes(vec![0; n]).unwrap_err().found, n);
        }
        let truncated = [0u8; OPAQUE_PAYLOAD_LEN - 1];
        for count in [1, 2, usize::MAX] {
            assert!(
                OpaquePayloads::read(&truncated[..], NonZeroUsize::new(count).unwrap()).is_err()
            );
        }
    }
}
