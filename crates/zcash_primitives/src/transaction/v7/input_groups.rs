//! The groups that the signing modes of a v7 transaction's transparent inputs form.
//!
//! Grouped authorization is a proposed extension to ZIP 248: see
//! [`TransparentSigningMode::Group`].

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use super::signing_mode::TransparentSigningMode;

/// The most inputs one group can cover: the signed message states their number in two
/// bytes.
// The cast is lossless: `usize` has at least 16 bits.
const MAX_GROUP_INPUTS: usize = u16::MAX as usize;

/// What the group rules need to know about one transparent input.
///
/// [`transparent_input_groups`] trusts these facts: its result describes the transaction
/// only if they are that transaction's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupingInput {
    /// The input's signing mode.
    pub signing_mode: TransparentSigningMode,
    /// The input's sequence number.
    pub sequence: u32,
    /// Whether the input's `scriptSig` is empty.
    pub script_sig_is_empty: bool,
}

/// A group of transparent inputs that the `scriptSig` of its first input authorizes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransparentInputGroup {
    positions: Vec<usize>,
}

impl TransparentInputGroup {
    /// Returns the position of the group's first input, whose `scriptSig` authorizes the
    /// group.
    pub fn first(&self) -> usize {
        self.positions[0]
    }

    /// Returns the positions of all the inputs of the group, the first included, in
    /// strictly increasing order. There are at least two.
    pub fn positions(&self) -> &[usize] {
        &self.positions
    }
}

/// A violation of a rule on the groups of a v7 transaction's transparent inputs that the
/// transaction decides by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum TransparentGroupError {
    /// A signing mode puts the input at `position` in a group, but the transaction has
    /// no transparent input there.
    NoSuchInput {
        /// The position that the signing mode is for.
        position: usize,
    },
    /// The input at `position` names a later position as its group's first input, which
    /// may not exist.
    FirstInputIsLater {
        /// The position of the offending input.
        position: usize,
        /// The position it names.
        first: usize,
    },
    /// The input at `position` is in a group, but its position does not fit in the two
    /// bytes the signed message allots to it.
    PositionOutOfRange {
        /// The position of the offending input.
        position: usize,
    },
    /// The input at `position` names the input at `first`, which is not a group's first
    /// input: it signs individually, or names another input.
    NotAFirstInput {
        /// The position of the offending input.
        position: usize,
        /// The position it names.
        first: usize,
    },
    /// The group's first input at `first` has an empty `scriptSig`, but it is the one
    /// that authorizes the group.
    FirstInputHasNoScriptSig {
        /// The position of the group's first input.
        first: usize,
    },
    /// The input at `position` is covered by a group whose first input is another input,
    /// and has a non-empty `scriptSig`.
    CoveredInputHasScriptSig {
        /// The position of the offending input.
        position: usize,
    },
    /// The input at `position` has a different sequence number from the first input of
    /// its group, at `first`.
    SequenceMismatch {
        /// The position of the offending input.
        position: usize,
        /// The position of its group's first input.
        first: usize,
    },
    /// No other input names the group's first input at `first`, so the group has a
    /// single input.
    SingleInputGroup {
        /// The position of the group's only input.
        first: usize,
    },
    /// The group whose first input is at `first` covers more inputs than the two-byte
    /// count of the signed message can state.
    TooManyInputs {
        /// The position of the group's first input.
        first: usize,
    },
}

impl fmt::Display for TransparentGroupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSuchInput { position } => write!(
                f,
                "a signing mode puts transparent input {position} in a group, but there is no \
                 such input"
            ),
            Self::FirstInputIsLater { position, first } => write!(
                f,
                "transparent input {position} names the later input {first} as its group's first"
            ),
            Self::PositionOutOfRange { position } => write!(
                f,
                "transparent input {position} is in a group but its position exceeds two bytes"
            ),
            Self::NotAFirstInput { position, first } => write!(
                f,
                "transparent input {position} names input {first}, which is not a group's first"
            ),
            Self::FirstInputHasNoScriptSig { first } => write!(
                f,
                "transparent input {first} is a group's first input but has no scriptSig"
            ),
            Self::CoveredInputHasScriptSig { position } => write!(
                f,
                "transparent input {position} is covered by a group but has a scriptSig"
            ),
            Self::SequenceMismatch { position, first } => write!(
                f,
                "transparent input {position} and its group's first input {first} have \
                 different sequence numbers"
            ),
            Self::SingleInputGroup { first } => write!(
                f,
                "the group of transparent input {first} has no other input"
            ),
            Self::TooManyInputs { first } => write!(
                f,
                "the group of transparent input {first} covers too many inputs"
            ),
        }
    }
}

impl core::error::Error for TransparentGroupError {}

/// Derives the groups of a v7 transaction's transparent inputs from `inputs`, which
/// describes every transparent input in order. The groups are returned in the order of
/// their first inputs.
///
/// Returns an error unless:
///
/// - each input in a group names a first input at its own position or an earlier one;
/// - the input it names is in a group and names itself;
/// - every group has at least two inputs;
/// - the first input of a group has a non-empty `scriptSig`, and every other input of
///   the group an empty one;
/// - all the inputs of a group have the same sequence number;
/// - the position of each input in a group, and the number of inputs of each group, fit
///   in the two bytes the signed message allots to them.
///
/// The result is only as good as `inputs`: the function sees no transaction, so the
/// caller answers for each input's mode, sequence number and `scriptSig`. For a decoded
/// transaction, call [`TransactionData::transparent_input_groups`], which reads them
/// from the transaction.
///
/// The rules that need the spent outputs are not checked here: that the inputs of a group
/// spend outputs with one script, and that the script permits grouped authorization.
///
/// The work is linear in the number of inputs, up to a logarithmic factor in the number
/// of groups, and nothing is allocated for a transaction without groups.
///
/// [`TransactionData::transparent_input_groups`]: crate::transaction::TransactionData::transparent_input_groups
pub fn transparent_input_groups(
    inputs: &[GroupingInput],
) -> Result<Vec<TransparentInputGroup>, TransparentGroupError> {
    // In increasing order of first input, since the inputs are visited in order.
    let mut groups: Vec<TransparentInputGroup> = Vec::new();
    for (position, input) in inputs.iter().enumerate() {
        let TransparentSigningMode::Group { first } = input.signing_mode else {
            continue;
        };
        let first = usize::from(first);
        if first > position {
            return Err(TransparentGroupError::FirstInputIsLater { position, first });
        }
        if u16::try_from(position).is_err() {
            return Err(TransparentGroupError::PositionOutOfRange { position });
        }
        if first == position {
            if input.script_sig_is_empty {
                return Err(TransparentGroupError::FirstInputHasNoScriptSig { first });
            }
            groups.push(TransparentInputGroup {
                positions: vec![position],
            });
            continue;
        }
        // The named input is earlier, so if it starts a group, the group is recorded.
        let Ok(group) = groups.binary_search_by_key(&first, TransparentInputGroup::first) else {
            return Err(TransparentGroupError::NotAFirstInput { position, first });
        };
        if !input.script_sig_is_empty {
            return Err(TransparentGroupError::CoveredInputHasScriptSig { position });
        }
        if input.sequence != inputs[first].sequence {
            return Err(TransparentGroupError::SequenceMismatch { position, first });
        }
        let positions = &mut groups[group].positions;
        if positions.len() == MAX_GROUP_INPUTS {
            return Err(TransparentGroupError::TooManyInputs { first });
        }
        positions.push(position);
    }
    match groups.iter().find(|group| group.positions.len() < 2) {
        Some(group) => Err(TransparentGroupError::SingleInputGroup {
            first: group.first(),
        }),
        None => Ok(groups),
    }
}
