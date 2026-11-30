//! The signer's side of the PQ authorization of a v7 transaction's transparent inputs.
//!
//! A wallet uses the three functions in order:
//!
//! 1. [`pq_signing_modes`] turns a choice of which inputs to group into the signing
//!    modes of the inputs, which go into the transaction's
//!    [`V7Fields`](crate::transaction::v7::V7Fields) when it is constructed.
//! 2. [`pq_signing_messages`] gives the message for each `scriptSig` that must be made:
//!    one for each input that spends a PQ output and signs individually, and one for
//!    each group.
//! 3. [`pq_script_sig`] assembles the `scriptSig` that carries the signatures. The
//!    inputs that a group covers keep an empty `scriptSig`.
//!
//! The first two apply the rules that
//! [`verify_pq_authorization`](super::verify_pq_authorization) applies before it runs
//! any script, on the groups and on the outputs that the inputs spend, and refuse what
//! those rules reject. [`pq_signing_messages`] also computes each message, so it alone
//! refuses an input that spends a PQ output and signs individually at a position that
//! does not fit the two bytes its message has for it: [`pq_signing_modes`] computes no
//! message and gives such a transaction its modes. The third refuses a `scriptSig` that
//! the verifier's own scan would reject for its size.
//!
//! These functions are for v7 transactions that spend outputs. A v7 coinbase
//! transaction has no transparent input, so it has nothing to sign here.

use alloc::vec::Vec;
use core::fmt;

use ::transparent::{address::Script, bundle::Bundle, sighash::TransparentAuthorizingContext};
use zcash_script::{pq, script::Code};

use super::{ClassifiedInputs, PqAuthorizationError};
use crate::transaction::{
    Authorization, TransactionData, TxVersion,
    sighash::V7SignatureHashes,
    v7::{
        TransparentGroupError, TransparentInputGroup, TransparentSigningMode,
        TransparentSigningModes, groups_declared_by,
    },
};

// The largest item that `pq_script_sig` pushes has a two-byte length.
const _: () = assert!(pq::MAX_PUSH_BYTES <= 0xffff);
const _: () = assert!(pq::MAX_SCRIPT_BYTES <= 0xffff);

/// A request that the signing functions refuse.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PqSigningError {
    /// The transaction is not a v7 transaction. The signing functions are for v7 only.
    NotV7,
    /// The choice of group at index `group` is not a list of two or more positions of
    /// transparent inputs, in strictly increasing order, none of them in an earlier
    /// group.
    InvalidGroup {
        /// The index of the choice among the groups given.
        group: usize,
    },
    /// The inputs cannot be authorized as chosen: the verifier would reject them before
    /// running a script. For example, inputs chosen for one group spend outputs with
    /// different scripts, or have different sequence numbers.
    Rejected(PqAuthorizationError),
    /// An argument or a script is too large for a PQ `scriptSig`.
    PushTooLarge {
        /// The length of the item.
        len: usize,
    },
    /// The assembled `scriptSig` is one that no verifier accepts, although each of its
    /// items fits: it has too many bytes or too many pushes. The error is the one that
    /// the verifier's scan of the `scriptSig` returns.
    ScriptSigRefused(pq::Error),
}

impl fmt::Display for PqSigningError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotV7 => f.write_str("only a v7 transaction is signed this way"),
            Self::InvalidGroup { group } => write!(
                f,
                "group {group} is not two or more distinct transparent inputs in increasing \
                 order that no earlier group has"
            ),
            Self::Rejected(error) => write!(f, "{error}"),
            Self::PushTooLarge { len } => {
                write!(f, "an item of {len} bytes is too large for a PQ scriptSig")
            }
            Self::ScriptSigRefused(error) => {
                write!(f, "the assembled PQ scriptSig is refused: {error}")
            }
        }
    }
}

impl core::error::Error for PqSigningError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Rejected(error) => Some(error),
            Self::ScriptSigRefused(error) => Some(error),
            _ => None,
        }
    }
}

impl From<PqAuthorizationError> for PqSigningError {
    fn from(error: PqAuthorizationError) -> Self {
        Self::Rejected(error)
    }
}

impl From<TransparentGroupError> for PqSigningError {
    fn from(error: TransparentGroupError) -> Self {
        Self::Rejected(error.into())
    }
}

/// The message that the signatures in one `scriptSig` of a v7 transaction sign.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PqSigningMessage {
    /// The position of the input whose `scriptSig` carries the signatures: the input
    /// itself if it signs individually, or the first input of a group.
    pub position: usize,
    /// The positions of the inputs that the signatures authorize, in increasing order:
    /// `position` alone, or all the inputs of the group.
    pub authorizes: Vec<usize>,
    /// The message. Each signature over it is followed in the `scriptSig` by the hash
    /// type byte `SIGHASH_ALL`.
    pub digest: [u8; 32],
}

/// Derives the groups that `signing_modes` declare for the inputs of `bundle`, as they
/// will be once the `scriptSig`s are assembled: the first input of each group with a
/// `scriptSig`, and every other input of a group without one. `bundle` is the
/// transparent bundle of the transaction, which has no input if it is `None`.
///
/// The rules are applied by the function that applies them for the verifier, so a
/// signer refuses what the verifier rejects, with the same error. Only the answer about
/// each `scriptSig` differs, since a signer's inputs have none yet.
fn groups_once_assembled<TA: ::transparent::bundle::Authorization>(
    bundle: Option<&Bundle<TA>>,
    signing_modes: &TransparentSigningModes,
) -> Result<Vec<TransparentInputGroup>, TransparentGroupError> {
    groups_declared_by(signing_modes, bundle, |position, _| {
        let is_first = matches!(
            signing_modes.get(position),
            TransparentSigningMode::Group { first } if usize::from(first) == position
        );
        !is_first
    })
}

/// Returns the signing modes that put the inputs of `bundle` in the chosen `groups`,
/// and leave every other input signing individually.
///
/// Each of `groups` lists the positions of the inputs of one group, the first input
/// included, in strictly increasing order. `bundle` holds the transparent inputs of the
/// v7 transaction being built, and its authorizing context describes the outputs they
/// spend, one for each input in input order.
///
/// Returns an error unless every group can be authorized:
///
/// - it has two or more positions of inputs of `bundle`, strictly increasing, and no
///   input is in two groups ([`PqSigningError::InvalidGroup`]);
/// - its inputs have equal sequence numbers;
/// - its inputs spend outputs with one script, byte for byte, and the script is a PQ
///   output of a defined format and scheme.
///
/// The last two are reported as the [`PqAuthorizationError`] that verification would
/// return. Inputs outside every group are not restricted, except that none may spend
/// an output in the PQ namespace that is not defined.
pub fn pq_signing_modes<TA: TransparentAuthorizingContext>(
    bundle: &Bundle<TA>,
    groups: &[&[usize]],
) -> Result<TransparentSigningModes, PqSigningError> {
    let mut modes = alloc::vec![TransparentSigningMode::Individual; bundle.vin.len()];
    for (group, positions) in groups.iter().enumerate() {
        let invalid = PqSigningError::InvalidGroup { group };
        if positions.len() < 2 || !positions.is_sorted_by(|a, b| a < b) {
            return Err(invalid);
        }
        let first = positions
            .first()
            .and_then(|first| u16::try_from(*first).ok())
            .ok_or(invalid.clone())?;
        for position in positions.iter() {
            match modes.get_mut(*position) {
                Some(mode @ TransparentSigningMode::Individual) => {
                    *mode = TransparentSigningMode::Group { first };
                }
                // Not an input, or an input that an earlier group has.
                _ => return Err(invalid),
            }
        }
    }
    let signing_modes: TransparentSigningModes = modes.into_iter().collect();
    let groups = groups_once_assembled(Some(bundle), &signing_modes)?;
    ClassifiedInputs::new(TxVersion::V7, bundle, groups)?;
    Ok(signing_modes)
}

/// Returns the message for each `scriptSig` that authorizes inputs of the v7
/// transaction `tx` under the PQ rules, in input order: one for each input that spends
/// a PQ output and signs individually, and one for each group that the transaction's
/// signing modes declare. Inputs that do not spend a PQ output have none here.
///
/// `tx` is the transaction with its signing modes set, for which
/// [`pq_signing_modes`] gives the modes, and with the outputs that its inputs spend in
/// its authorizing context. Its `scriptSig`s are not read: the groups are taken as they
/// will be once each first input has its `scriptSig`.
///
/// Returns an error if `tx` is not a v7 transaction, or if verification would reject
/// its groups or the outputs they spend before running a script. That includes signing
/// modes that put an input in a group at a position where `tx` has no input. A message
/// that cannot be computed is an error too ([`PqAuthorizationError::Digest`]), as it is
/// for the verifier.
pub fn pq_signing_messages<TA, A>(
    tx: &TransactionData<A>,
) -> Result<Vec<PqSigningMessage>, PqSigningError>
where
    TA: TransparentAuthorizingContext,
    A: Authorization<TransparentAuth = TA>,
{
    let (TxVersion::V7, Some(fields)) = (tx.version(), tx.v7_fields()) else {
        return Err(PqSigningError::NotV7);
    };
    // The groups are derived before anything else, as the verifier derives them, so
    // that signing modes for inputs that the transaction does not have are refused
    // even when it has no transparent bundle at all.
    let groups = groups_once_assembled(tx.transparent_bundle(), &fields.transparent_signing_modes)?;
    let Some(bundle) = tx.transparent_bundle() else {
        return Ok(Vec::new());
    };
    let classified = ClassifiedInputs::new(TxVersion::V7, bundle, groups)?;
    let mut prepared = None;
    classified
        .revealing_inputs()
        .map(|input| {
            let position = input.position;
            let no_message = |error| PqAuthorizationError::Digest { position, error };
            let hashes = match &mut prepared {
                Some(hashes) => hashes,
                none => none.insert(
                    V7SignatureHashes::with_spent_outputs(tx, &classified.spent)
                        .map_err(no_message)?,
                ),
            };
            Ok(PqSigningMessage {
                position,
                authorizes: input
                    .group
                    .map_or_else(|| alloc::vec![position], |group| group.positions().to_vec()),
                digest: input.v7_message(bundle, hashes).map_err(no_message)?,
            })
        })
        .collect()
}

/// Appends the shortest push of `item` to `script_sig`, the only encoding that a PQ
/// `scriptSig` may use. `limit` is the most bytes the item may have, at most `0xffff`.
fn push_item(script_sig: &mut Vec<u8>, item: &[u8], limit: usize) -> Result<(), PqSigningError> {
    let too_large = PqSigningError::PushTooLarge { len: item.len() };
    if item.len() > limit {
        return Err(too_large);
    }
    match item {
        // OP_0.
        [] => script_sig.push(0x00),
        // OP_1NEGATE.
        [0x81] => script_sig.push(0x4f),
        // OP_1 to OP_16.
        [small @ 1..=16] => script_sig.push(0x50 + small),
        _ => {
            match (u8::try_from(item.len()), u16::try_from(item.len())) {
                // A direct push: the length is the opcode.
                (Ok(len @ ..=0x4b), _) => script_sig.push(len),
                // OP_PUSHDATA1.
                (Ok(len), _) => script_sig.extend([0x4c, len]),
                // OP_PUSHDATA2.
                (Err(_), Ok(len)) => {
                    script_sig.push(0x4d);
                    script_sig.extend(len.to_le_bytes());
                }
                (Err(_), Err(_)) => return Err(too_large),
            }
            script_sig.extend_from_slice(item);
        }
    }
    Ok(())
}

/// Assembles the `scriptSig` of an input that spends a PQ output and signs
/// individually, or of the first input of a group: each of `arguments` pushed in
/// order, then `body`, the script that the output commits to.
///
/// An argument that answers a signature check is a signature over the input's or the
/// group's [`PqSigningMessage::digest`] followed by the hash type byte `SIGHASH_ALL`,
/// or empty to decline that check. Every other input of a group keeps an empty
/// `scriptSig`.
///
/// Returns an error for:
///
/// - an argument longer than a PQ `scriptSig` may push, or a body longer than a script
///   may be ([`PqSigningError::PushTooLarge`]);
/// - a result that the verifier refuses for its size, whatever it holds: more bytes
///   than a PQ `scriptSig` may have, or more pushes, the body included, than the
///   evaluator's stack holds ([`PqSigningError::ScriptSigRefused`]). The limits are
///   the verifier's: the result is put through the scan that verification starts with.
///
/// Nothing else is checked: whether the result authorizes anything is for verification
/// to say.
pub fn pq_script_sig(arguments: &[&[u8]], body: &Code) -> Result<Script, PqSigningError> {
    let mut script_sig = Vec::new();
    for argument in arguments {
        push_item(&mut script_sig, argument, pq::MAX_PUSH_BYTES)?;
    }
    push_item(&mut script_sig, &body.0, pq::MAX_SCRIPT_BYTES)?;
    pq::SpendingInput::scan(&script_sig)
        .and_then(|scanned| scanned.pq_arguments().map(drop))
        .map_err(PqSigningError::ScriptSigRefused)?;
    Ok(Script(Code(script_sig)))
}
