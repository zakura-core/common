//! The signing mode of a v7 transparent input: the sighash variant that its `sighashInfo`
//! selects, with the variant's associated data.

use alloc::collections::BTreeMap;
use corez::io::{self, Read, Write};

use super::sighash_info::{SIGHASH_INFO_V0, SighashInfo};

/// `sighashVariant` of the group mode.
const GROUP_SIGHASH_VARIANT: u8 = 1;
/// `sizeSighashInfo` of the group mode: the variant byte and the two-byte position of the
/// group's first input.
const GROUP_SIGHASH_INFO_SIZE: u8 = 3;
/// The length of the longest `sighashInfo` field encoding of a transparent input, the
/// group mode's: `sizeSighashInfo`, `sighashVariant`, and the two-byte position.
const MAX_FIELD_LEN: usize = 4;

/// How a v7 transparent input is authorized: the sighash variant that its `sighashInfo`
/// selects, with the variant's associated data.
///
/// ZIP 248 defines sighash variant 0 only. Variant 1 is a proposed extension for grouped
/// authorization, in which inputs that spend outputs with one script are authorized
/// together by the `scriptSig` of the first of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransparentSigningMode {
    /// Sighash variant 0, with no associated data: the input's own `scriptSig` authorizes
    /// it, and its signatures commit to its position. The field encoding is
    /// [`SIGHASH_INFO_V0`]: `sizeSighashInfo = 1`, then `sighashVariant = 0`.
    Individual,
    /// Sighash variant 1, a proposed extension to ZIP 248: the input belongs to a group
    /// that the `scriptSig` of the group's first input authorizes, with signatures that
    /// commit to the positions of all the inputs of the group.
    ///
    /// The associated data is the position of the group's first input as a two-byte
    /// little-endian integer, so the field encoding is `sizeSighashInfo = 3`, then
    /// `sighashVariant = 1`, then the position. The first input names its own position.
    Group {
        /// The zero-based position of the group's first input among the transparent
        /// inputs.
        first: u16,
    },
}

/// The field encoding of a transparent input's `sighashInfo`.
pub(crate) struct FieldEncoding {
    bytes: [u8; MAX_FIELD_LEN],
    len: usize,
}

impl AsRef<[u8]> for FieldEncoding {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl TransparentSigningMode {
    /// Reads the `sighashInfo` field of a transparent input.
    ///
    /// Returns an error unless the field is one of the two encodings that
    /// [`TransparentSigningMode`] defines: an unknown sighash variant, variant 0 with
    /// associated data, and variant 1 with associated data that is not two bytes long are
    /// all rejected.
    pub fn read<R: Read>(reader: R) -> io::Result<Self> {
        Self::from_sighash_info(&SighashInfo::read(reader)?)
    }

    /// Writes the `sighashInfo` field of a transparent input, which
    /// [`TransparentSigningMode::read`] reads back.
    pub fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_all(self.field_encoding().as_ref())
    }

    /// Requires `sighash_info` to be one of the two encodings a transparent input of a
    /// typed v7 transaction can have.
    pub(crate) fn from_sighash_info(sighash_info: &SighashInfo) -> io::Result<Self> {
        match sighash_info {
            SighashInfo::V0 => Ok(Self::Individual),
            SighashInfo::Other(encoding) => match encoding[..] {
                [GROUP_SIGHASH_INFO_SIZE, GROUP_SIGHASH_VARIANT, low, high] => Ok(Self::Group {
                    first: u16::from_le_bytes([low, high]),
                }),
                _ => Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "a v7 transparent input must use sighash variant 0 with no associated \
                     data, or sighash variant 1 with the two-byte position of its group's \
                     first input",
                )),
            },
        }
    }

    /// Returns the field encoding, which the authorizing digest hashes.
    pub(crate) fn field_encoding(&self) -> FieldEncoding {
        let mut bytes = [0; MAX_FIELD_LEN];
        let len = match self {
            Self::Individual => {
                bytes[..SIGHASH_INFO_V0.len()].copy_from_slice(&SIGHASH_INFO_V0);
                SIGHASH_INFO_V0.len()
            }
            Self::Group { first } => {
                let [low, high] = first.to_le_bytes();
                bytes = [GROUP_SIGHASH_INFO_SIZE, GROUP_SIGHASH_VARIANT, low, high];
                MAX_FIELD_LEN
            }
        };
        FieldEncoding { bytes, len }
    }
}

/// The signing mode of each transparent input of a v7 transaction.
///
/// Every input has exactly one mode. Only the inputs in a group are stored, so a
/// transaction whose inputs all sign individually has a single representation, which is
/// the [`Default`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TransparentSigningModes {
    /// The position of the group's first input, for each input in a group, by the
    /// input's own position.
    group_firsts: BTreeMap<usize, u16>,
}

impl TransparentSigningModes {
    /// Returns the signing mode of the transparent input at `position`.
    pub fn get(&self, position: usize) -> TransparentSigningMode {
        match self.group_firsts.get(&position) {
            Some(&first) => TransparentSigningMode::Group { first },
            None => TransparentSigningMode::Individual,
        }
    }

    /// Returns `true` if every transparent input signs individually.
    pub fn is_all_individual(&self) -> bool {
        self.group_firsts.is_empty()
    }

    /// Returns the position of the last input in a group, if any input is in one.
    pub(crate) fn last_group_position(&self) -> Option<usize> {
        self.group_firsts.keys().next_back().copied()
    }
}

/// Collects the signing modes of a transaction's transparent inputs, given in input
/// order.
impl FromIterator<TransparentSigningMode> for TransparentSigningModes {
    fn from_iter<I: IntoIterator<Item = TransparentSigningMode>>(modes: I) -> Self {
        Self {
            group_firsts: modes
                .into_iter()
                .enumerate()
                .filter_map(|(position, mode)| match mode {
                    TransparentSigningMode::Individual => None,
                    TransparentSigningMode::Group { first } => Some((position, first)),
                })
                .collect(),
        }
    }
}
