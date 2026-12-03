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
///
/// A verifier that knows nothing about groups treats every input as signing
/// individually. It would accept a transaction with a group only when every input of
/// the group, the first included, spends a script that checks no signature: an input
/// that the group covers has an empty `scriptSig`, which satisfies only a script that
/// needs no data, and any signature check asks for the digest of a single input, which
/// is refused for an input in a group. Anyone can spend such outputs anyway, so nothing
/// can be stolen this way. The hazard is that nodes disagree about whether the
/// transaction is valid: a verifier of groups applies the rules on groups, which that
/// verifier does not. So decoding rejects a transaction with an input in a group unless
/// the caller asks for [`GroupedAuthorization::Accepted`], and a caller of
/// [`Transaction::read`] or [`TransactionData::read`] sees none. A node asks for it only
/// where its rules put sighash variant 1 in force, and where it verifies groups with
/// [`TransactionData::transparent_input_groups`] and
/// [`V7SignatureHashes::transparent_group_signature_hash`]. With the `pq` feature,
/// `transaction::pq_authorization::verify_pq_authorization` does that for a whole
/// transaction, and is the way to verify groups. Whether the variant is in force at a
/// height is a rule of the node, not of this library.
///
/// Data that is constructed, not decoded, may carry groups without asking: setting the
/// modes of [`V7Fields`](super::V7Fields) is the choice.
///
/// The digest of a single input is also refused for an input in a group. That stops a
/// verifier that requests a digest for that input, which a script without a signature
/// check never does, so it does not replace the choice at decoding.
///
/// [`Transaction::read`]: crate::transaction::Transaction::read
/// [`TransactionData::read`]: crate::transaction::TransactionData::read
/// [`TransactionData::transparent_input_groups`]: crate::transaction::TransactionData::transparent_input_groups
/// [`V7SignatureHashes::transparent_group_signature_hash`]: crate::transaction::sighash::V7SignatureHashes::transparent_group_signature_hash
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

/// Whether decoding a v7 transaction accepts transparent inputs in groups, which use
/// sighash variant 1, a proposed extension to ZIP 248.
///
/// See [`TransparentSigningMode`] for why a verifier must choose.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupedAuthorization {
    /// A transaction with a transparent input in a group does not decode. This is what
    /// the decoders that take no choice do, so a caller that does not verify groups
    /// never sees one.
    Rejected,
    /// A transaction with groups of transparent inputs decodes, if the groups satisfy
    /// the rules that the transaction decides by itself. The caller verifies each group.
    Accepted,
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
    /// The number of inputs that name each first input, by its position. It is derived
    /// from `group_firsts`, and lets the size of a group be read without visiting every
    /// input.
    group_sizes: BTreeMap<u16, usize>,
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

    /// Returns the number of inputs whose mode names `first` as their group's first input.
    pub(crate) fn group_size(&self, first: u16) -> usize {
        self.group_sizes.get(&first).copied().unwrap_or(0)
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
        let mut collected = Self::default();
        for (position, mode) in modes.into_iter().enumerate() {
            if let TransparentSigningMode::Group { first } = mode {
                collected.group_firsts.insert(position, first);
                *collected.group_sizes.entry(first).or_default() += 1;
            }
        }
        collected
    }
}
