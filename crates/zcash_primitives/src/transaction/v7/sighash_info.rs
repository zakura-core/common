//! The `sighashInfo` field that accompanies every v7 signature.

use alloc::vec::Vec;
use corez::io::{self, Read, Write};

use zcash_protocol::encoding::{Array, CompactSize};

use super::pq_transparent::PqSighashVariant;

/// The field encoding of a `sighashInfo` that selects sighash variant 0, which has no
/// associated data: `sizeSighashInfo = 1` followed by `sighashVariant = 0`.
///
/// Legacy transparent inputs, shielded signatures and individually authorized PQ
/// inputs use this encoding. Shared PQ inputs use `[1, 1]`.
pub use orchard::bundle::commitments::V7_SIGHASH_INFO_V0 as SIGHASH_INFO_V0;

/// The field encoding of a `sighashInfo` that selects sighash variant 1, shared
/// authorization of post-quantum inputs, which has no associated data:
/// `sizeSighashInfo = 1` followed by `sighashVariant = 1`.
pub(crate) const SIGHASH_INFO_SHARED: [u8; 2] = [1, PqSighashVariant::Shared.variant_byte()];

/// A `sighashInfo` field of any sighash variant.
///
/// The authorizing digest covers the original field encoding even for unknown
/// variants. Typed decoding checks PQ inputs with [`Self::pq_variant`] and all
/// other signatures with [`Self::require_v0`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SighashInfo {
    /// Sighash variant 0 with no associated data: [`SIGHASH_INFO_V0`].
    V0,
    /// Shared PQ authorization with no associated data.
    Shared,
    /// Any other `sighashInfo`, as its field encoding: `sizeSighashInfo` followed by
    /// `sighashInfo`.
    Other(Vec<u8>),
}

impl SighashInfo {
    /// Reads a `sighashInfo` field, which holds at least its `sighashVariant` byte.
    ///
    /// Known variants without associated data decode without allocating.
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let len: usize = CompactSize::read_t(&mut reader)?;
        if len == 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "a v7 sighashInfo must contain its sighash variant",
            ));
        }
        let mut variant = [0; 1];
        reader.read_exact(&mut variant)?;
        if len == 1 {
            match [1, variant[0]] {
                SIGHASH_INFO_V0 => return Ok(Self::V0),
                SIGHASH_INFO_SHARED => return Ok(Self::Shared),
                _ => {}
            }
        }
        let mut encoding = Vec::new();
        CompactSize::write(&mut encoding, len)?;
        encoding.extend_from_slice(&variant);
        // The rest grows only as the reader supplies it, so an untrusted length cannot
        // reserve more memory than the payload holds.
        encoding.extend(Array::read_bytes(reader, len - 1)?);
        Ok(Self::Other(encoding))
    }

    /// Returns the field encoding, which the authorizing digests hash.
    pub(crate) fn field_encoding(&self) -> &[u8] {
        match self {
            Self::V0 => &SIGHASH_INFO_V0,
            Self::Shared => &SIGHASH_INFO_SHARED,
            Self::Other(encoding) => encoding,
        }
    }

    /// The signing variant of a post-quantum input whose authorization carries this
    /// `sighashInfo`: variant 0 or variant 1, each with no associated data. Any other
    /// `sighashInfo` is rejected.
    pub(crate) fn pq_variant(&self) -> io::Result<PqSighashVariant> {
        match self {
            Self::V0 => Ok(PqSighashVariant::Individual),
            Self::Shared => Ok(PqSighashVariant::Shared),
            Self::Other(_) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "a PQ input must use sighash variant 0 or 1 with no associated data",
            )),
        }
    }

    /// Checks that a legacy transparent input or shielded signature uses variant 0
    /// with no associated data.
    pub(crate) fn require_v0(&self) -> io::Result<()> {
        match self {
            Self::V0 => Ok(()),
            Self::Shared | Self::Other(_) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "legacy transparent and shielded signatures must use sighash variant 0 with no associated data",
            )),
        }
    }
}

/// A v7 signature field, `SaplingSignature` or `OrchardSignature`: a `sighashInfo` and
/// the 64-byte signature it accompanies.
#[derive(Clone, Debug)]
pub(crate) struct Signature {
    pub(crate) sighash_info: SighashInfo,
    pub(crate) signature: [u8; 64],
}

impl Signature {
    pub(crate) fn read<R: Read>(mut reader: R) -> io::Result<Self> {
        let sighash_info = SighashInfo::read(&mut reader)?;
        let mut signature = [0; 64];
        reader.read_exact(&mut signature)?;
        Ok(Self {
            sighash_info,
            signature,
        })
    }

    /// Returns the shielded signature if it uses variant 0 with no associated data.
    pub(crate) fn into_v0(self) -> io::Result<[u8; 64]> {
        self.sighash_info.require_v0()?;
        Ok(self.signature)
    }
}

/// Writes a `sighashInfo` field selecting sighash variant 0.
pub(crate) fn write_v0<W: Write>(mut writer: W) -> io::Result<()> {
    writer.write_all(&SIGHASH_INFO_V0)
}
