use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use transparent::{
    address::Script,
    bundle::OutPoint,
    pq::{ParameterSet, output::commitment_to, threshold::Threshold},
};
use zcash_protocol::{TxId, value::Zatoshis};
use zcash_script::pq;

use super::{
    Bundle, Input, KeyOrigin, KeyTree, Output, PQ_THRESHOLD_SCRIPT_TYPE, body_matches_commitment,
    single_key_public_key_of,
};
use crate::transaction::v7::{PqTxOut, pq_parameters};

/// The lock-time boundary separating block-height lock times (`< 500_000_000`) from Unix
/// timestamp lock times (`>= 500_000_000`).
pub(super) const LOCK_TIME_THRESHOLD: u32 = 500_000_000;

impl Bundle {
    /// Parses a PCZT section from its component parts.
    ///
    /// Returns [`ParseError::TooManyInputs`] if the section has more inputs than a PQ
    /// signature digest can number: each digest commits to its input's index among the
    /// PQ inputs in two bytes. Returns [`ParseError::DuplicatePrevout`] if two inputs
    /// spend one outpoint.
    pub fn parse(inputs: Vec<Input>, outputs: Vec<Output>) -> Result<Self, ParseError> {
        if inputs.len() > usize::from(u16::MAX) + 1 {
            return Err(ParseError::TooManyInputs);
        }
        // A transaction that spends one outpoint twice is invalid, so a Signer would
        // spend part of a key's signing budget on each input for nothing. The builder
        // and this parser are the only ways to make a section, so no section holds a
        // repeated outpoint.
        let mut spent = BTreeSet::new();
        if let Some(index) = inputs
            .iter()
            .position(|input| !spent.insert(input.outpoint()))
        {
            return Err(ParseError::DuplicatePrevout(index));
        }
        Ok(Self { inputs, outputs })
    }
}

impl Input {
    /// Parses a PCZT input from its component parts, in the field order of [ZIP 374].
    ///
    /// The coin is `value`, `format`, `scheme` and `commitment`. Parsing checks that:
    /// - the outpoint is not the null one;
    /// - `required_time_lock_time`, if present, is at least 500,000,000, and
    ///   `required_height_lock_time`, if present, is in `1..=499_999_999`;
    /// - the format and scheme pair is defined and `value` is within `MAX_MONEY`;
    /// - `body`, if present, fits [`pq::MAX_BODY_BYTES`] and hashes to `commitment`;
    /// - `input_script`, if present, fits [`pq::MAX_INPUT_SCRIPT_BYTES`] and is a push-only
    ///   PQ script whose final push is `body` (when present) and hashes to `commitment`;
    /// - every key in `partial_signatures` and `key_origins` has the parameter set's
    ///   public-key length, every signature has the parameter set's signature length, and
    ///   every key origin satisfies the ZIP 374 / ZIP 48 field constraints;
    /// - when `body` is present and is a single-key or threshold body, every key in
    ///   `partial_signatures` and `key_origins` is named by `body` and every origin is in
    ///   the tree of `body`'s kind.
    ///
    /// Parsing does not verify a signature or an `input_script`: that needs the
    /// transaction's effects. [`Bundle::sign`] verifies existing ones, and
    /// [`Bundle::finalize_spends`] uses only the signatures that verify.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    #[allow(clippy::too_many_arguments)]
    pub fn parse(
        prevout_txid: [u8; 32],
        prevout_index: u32,
        sequence: Option<u32>,
        required_time_lock_time: Option<u32>,
        required_height_lock_time: Option<u32>,
        input_script: Option<Vec<u8>>,
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        body: Option<Vec<u8>>,
        partial_signatures: BTreeMap<Vec<u8>, Vec<u8>>,
        key_origins: BTreeMap<Vec<u8>, KeyOrigin>,
        proprietary: BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, ParseError> {
        // Only a coinbase input names the null outpoint, and a v7 coinbase transaction
        // has no inputs.
        if OutPoint::new(prevout_txid, prevout_index) == OutPoint::NULL {
            return Err(ParseError::NullPrevout);
        }
        check_required_time_lock_time(required_time_lock_time)?;
        check_required_height_lock_time(required_height_lock_time)?;
        let coin = parse_txout(value, format, scheme, commitment)?;
        let expected_pk = coin.parameters().public_key_bytes();
        let expected_sig = coin.parameters().signature_bytes();

        check_body(body.as_deref(), &commitment)?;

        if let Some(bytes) = input_script.as_deref() {
            if bytes.len() > pq::MAX_INPUT_SCRIPT_BYTES {
                return Err(ParseError::InputScriptTooLarge);
            }
            // A spend reveals the committed script as its final push. An `input_script`
            // that the PQ rules cannot scan, or whose final push does not match `body` (if
            // present) and `commitment`, cannot spend the coin.
            let scanned =
                pq::SpendingInput::scan(bytes).map_err(|_| ParseError::InvalidInputScript)?;
            if let Some(expected_body) = body.as_deref() {
                if scanned.body() != expected_body {
                    return Err(ParseError::InvalidInputScript);
                }
            } else if commitment_to(scanned.body()) != commitment {
                return Err(ParseError::InvalidInputScript);
            }
        }

        for (public_key, signature) in &partial_signatures {
            if public_key.len() != expected_pk {
                return Err(ParseError::UnknownKey);
            }
            if signature.len() != expected_sig {
                return Err(ParseError::SignatureLength {
                    expected: expected_sig,
                    actual: signature.len(),
                });
            }
        }
        for (public_key, key_origin) in &key_origins {
            if public_key.len() != expected_pk {
                return Err(ParseError::UnknownKey);
            }
            check_key_origin(Some(key_origin), coin.scheme())?;
        }
        check_keys_against_body(
            coin.parameters(),
            body.as_deref(),
            &key_origins,
            Some(&partial_signatures),
        )?;

        Ok(Self {
            prevout_txid: TxId::from_bytes(prevout_txid),
            prevout_index,
            sequence,
            required_time_lock_time,
            required_height_lock_time,
            input_script: input_script.map(|bytes| Script(zcash_script::script::Code(bytes))),
            coin,
            body,
            partial_signatures,
            key_origins,
            proprietary,
        })
    }
}

impl Output {
    /// Parses a PCZT output from its component parts, in the field order of [ZIP 374].
    ///
    /// The output is `value`, `format`, `scheme` and `commitment`. Parsing checks that:
    /// - the format and scheme pair is defined and `value` is within `MAX_MONEY`;
    /// - `body`, if present, fits [`pq::MAX_BODY_BYTES`] and hashes to `commitment`;
    /// - every entry in `key_origins` has a public key of the parameter set's length and a
    ///   valid [`KeyOrigin`] for `scheme`;
    /// - when `body` is present and is a single-key or threshold body, every key in
    ///   `key_origins` is named by `body` and every origin is in the tree of `body`'s kind.
    ///
    /// [ZIP 374]: https://zips.z.cash/zip-0374
    #[allow(clippy::too_many_arguments)]
    pub fn parse(
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        body: Option<Vec<u8>>,
        key_origins: BTreeMap<Vec<u8>, KeyOrigin>,
        user_address: Option<String>,
        proprietary: BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, ParseError> {
        let txout = parse_txout(value, format, scheme, commitment)?;
        let expected_pk = txout.parameters().public_key_bytes();
        check_body(body.as_deref(), &commitment)?;
        for (public_key, key_origin) in &key_origins {
            if public_key.len() != expected_pk {
                return Err(ParseError::UnknownKey);
            }
            check_key_origin(Some(key_origin), txout.scheme())?;
        }
        check_keys_against_body(txout.parameters(), body.as_deref(), &key_origins, None)?;
        Ok(Self {
            txout,
            body,
            key_origins,
            user_address,
            proprietary,
        })
    }
}

pub(super) fn check_required_time_lock_time(lock_time: Option<u32>) -> Result<(), ParseError> {
    match lock_time {
        None | Some(LOCK_TIME_THRESHOLD..) => Ok(()),
        Some(_) => Err(ParseError::InvalidRequiredTimeLockTime),
    }
}

pub(super) fn check_required_height_lock_time(lock_time: Option<u32>) -> Result<(), ParseError> {
    match lock_time {
        None | Some(1..LOCK_TIME_THRESHOLD) => Ok(()),
        Some(_) => Err(ParseError::InvalidRequiredHeightLockTime),
    }
}

pub(super) fn check_body(body: Option<&[u8]>, commitment: &[u8; 32]) -> Result<(), ParseError> {
    let Some(body) = body else {
        return Ok(());
    };
    if body.len() > pq::MAX_BODY_BYTES {
        return Err(ParseError::BodyTooLarge);
    }
    if !body_matches_commitment(body, commitment) {
        return Err(ParseError::BodyMismatch);
    }
    Ok(())
}

/// Checks that `key_origin` satisfies ZIP 374 / ZIP 48 field constraints and matches the
/// coin's signature scheme.
pub(super) fn check_key_origin(
    key_origin: Option<&KeyOrigin>,
    expected_scheme: u8,
) -> Result<(), ParseError> {
    const HARDENED: u32 = 1 << 31;
    let Some(origin) = key_origin else {
        return Ok(());
    };
    let tree_ok = match origin.tree() {
        KeyTree::SingleKey { scope } => scope <= 1,
        KeyTree::Threshold { script_type } => script_type == PQ_THRESHOLD_SCRIPT_TYPE,
    };
    if origin.account() >= HARDENED
        || origin.index() >= HARDENED
        || origin.scheme() != expected_scheme
        || origin.mode() > 1
        || !tree_ok
    {
        return Err(ParseError::InvalidKeyOrigin);
    }
    Ok(())
}

/// Classification of a PQ body for key-origin and signature membership validation.
enum BodyKind<'a> {
    SingleKey(&'a [u8]),
    Threshold(BTreeSet<Vec<u8>>),
    Other,
}

fn classify_body(parameters: ParameterSet, body: &[u8]) -> BodyKind<'_> {
    if let Some(public_key) = single_key_public_key_of(parameters, body) {
        return BodyKind::SingleKey(public_key);
    }
    if let Some(threshold) = Threshold::from_body(parameters, body) {
        return BodyKind::Threshold(threshold.keys().map(<[u8]>::to_vec).collect());
    }
    BodyKind::Other
}

/// Checks that `public_key` and `key_origin` are consistent with `body`, when `body` is a
/// recognized single-key or threshold body.
pub(super) fn check_key_origin_for_body(
    parameters: ParameterSet,
    body: &[u8],
    public_key: &[u8],
    key_origin: &KeyOrigin,
) -> Result<(), ParseError> {
    match classify_body(parameters, body) {
        BodyKind::Other => Ok(()),
        BodyKind::SingleKey(expected_key) => {
            if public_key != expected_key {
                return Err(ParseError::UnknownKey);
            }
            if !matches!(key_origin.tree(), KeyTree::SingleKey { .. }) {
                return Err(ParseError::KeyTreeMismatch);
            }
            Ok(())
        }
        BodyKind::Threshold(keys) => {
            if !keys.contains(public_key) {
                return Err(ParseError::UnknownKey);
            }
            if !matches!(
                key_origin.tree(),
                KeyTree::Threshold {
                    script_type: PQ_THRESHOLD_SCRIPT_TYPE
                }
            ) {
                return Err(ParseError::KeyTreeMismatch);
            }
            Ok(())
        }
    }
}

/// Checks that every key in `key_origins` (and optionally `partial_signatures`) is
/// consistent with `body`, when `body` is present and recognized as single-key or
/// threshold. Parses `body` at most once.
pub(super) fn check_keys_against_body(
    parameters: ParameterSet,
    body: Option<&[u8]>,
    key_origins: &BTreeMap<Vec<u8>, KeyOrigin>,
    partial_signatures: Option<&BTreeMap<Vec<u8>, Vec<u8>>>,
) -> Result<(), ParseError> {
    let Some(body) = body else {
        return Ok(());
    };
    if key_origins.is_empty() && partial_signatures.is_none_or(BTreeMap::is_empty) {
        return Ok(());
    }
    match classify_body(parameters, body) {
        BodyKind::Other => Ok(()),
        BodyKind::SingleKey(expected_key) => {
            if key_origins.keys().any(|key| key.as_slice() != expected_key)
                || partial_signatures
                    .is_some_and(|sigs| sigs.keys().any(|key| key.as_slice() != expected_key))
            {
                return Err(ParseError::UnknownKey);
            }
            if !key_origins
                .values()
                .all(|origin| matches!(origin.tree(), KeyTree::SingleKey { .. }))
            {
                return Err(ParseError::KeyTreeMismatch);
            }
            Ok(())
        }
        BodyKind::Threshold(keys) => {
            if key_origins.keys().any(|key| !keys.contains(key))
                || partial_signatures.is_some_and(|sigs| sigs.keys().any(|key| !keys.contains(key)))
            {
                return Err(ParseError::UnknownKey);
            }
            if !key_origins.values().all(|origin| {
                matches!(
                    origin.tree(),
                    KeyTree::Threshold {
                        script_type: PQ_THRESHOLD_SCRIPT_TYPE
                    }
                )
            }) {
                return Err(ParseError::KeyTreeMismatch);
            }
            Ok(())
        }
    }
}

fn parse_txout(
    value: u64,
    format: u8,
    scheme: u8,
    commitment: [u8; 32],
) -> Result<PqTxOut, ParseError> {
    let value = Zatoshis::from_u64(value).map_err(|_| ParseError::InvalidValue)?;
    let parameters =
        pq_parameters(format, scheme).ok_or(ParseError::UnknownFormat { format, scheme })?;
    Ok(PqTxOut::new(value, parameters, commitment))
}

/// Errors that can occur while parsing or updating a PQ PCZT section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseError {
    /// The section has more than 65,536 inputs.
    TooManyInputs,
    /// The input at this index spends the outpoint of an earlier input.
    DuplicatePrevout(usize),
    /// The input spends the null outpoint.
    NullPrevout,
    /// `required_time_lock_time` is less than 500,000,000.
    InvalidRequiredTimeLockTime,
    /// `required_height_lock_time` is 0 or at least 500,000,000.
    InvalidRequiredHeightLockTime,
    /// A key origin violates ZIP 374 / ZIP 48 field constraints (`account` or `index` >= 2^31,
    /// `scope` > 1, unknown ZIP 48 script type, mismatched `scheme`, or `mode` > 1).
    InvalidKeyOrigin,
    /// A value is above `MAX_MONEY`.
    InvalidValue,
    /// No rules define the format and scheme pair.
    UnknownFormat {
        /// The format byte.
        format: u8,
        /// The scheme byte.
        scheme: u8,
    },
    /// A body is longer than [`pq::MAX_BODY_BYTES`].
    BodyTooLarge,
    /// A body does not hash to its coin's commitment.
    BodyMismatch,
    /// The input's signature is not the parameter set's signature length.
    SignatureLength {
        /// The parameter set's signature length.
        expected: usize,
        /// The signature's length.
        actual: usize,
    },
    /// The input's `input_script` is longer than [`pq::MAX_INPUT_SCRIPT_BYTES`].
    InputScriptTooLarge,
    /// The input's `input_script` is not a push-only script whose final push matches the
    /// input's body and commitment.
    InvalidInputScript,
    /// A signature or key origin is keyed by a public key with the wrong length or a key
    /// that the body does not name.
    UnknownKey,
    /// A key origin is not in the key tree of its body (ZIP 333 for a single-key body,
    /// ZIP 48 for a threshold body).
    KeyTreeMismatch,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooManyInputs => f.write_str("a transaction has at most 65536 PQ inputs"),
            Self::DuplicatePrevout(index) => {
                write!(
                    f,
                    "PQ input {index} spends the outpoint of an earlier input"
                )
            }
            Self::NullPrevout => f.write_str("a PQ input cannot spend the null outpoint"),
            Self::InvalidRequiredTimeLockTime => {
                f.write_str("PQ input required_time_lock_time must be at least 500000000")
            }
            Self::InvalidRequiredHeightLockTime => f.write_str(
                "PQ input required_height_lock_time must be greater than 0 and less than 500000000",
            ),
            Self::InvalidKeyOrigin => f.write_str(
                "a PQ key origin has out-of-range account, index, scope, scheme, mode, or script type",
            ),
            Self::InvalidValue => f.write_str("a PQ value is above MAX_MONEY"),
            Self::UnknownFormat { format, scheme } => {
                write!(f, "PQ format {format} and scheme {scheme} are not defined")
            }
            Self::BodyTooLarge => write!(
                f,
                "the PQ body is over the {}-byte script limit",
                pq::MAX_BODY_BYTES
            ),
            Self::BodyMismatch => {
                f.write_str("the PQ body does not hash to its coin's commitment")
            }
            Self::SignatureLength { expected, actual } => write!(
                f,
                "the PQ signature is {actual} bytes, but signatures under its parameter set are {expected} bytes"
            ),
            Self::InputScriptTooLarge => write!(
                f,
                "the PQ input's input_script is over the {}-byte input limit",
                pq::MAX_INPUT_SCRIPT_BYTES
            ),
            Self::InvalidInputScript => f.write_str(
                "the PQ input's input_script is not a valid push-only script ending in its committed body",
            ),
            Self::UnknownKey => f.write_str(
                "a PQ signature or key origin is for a malformed key or a key the body does not name",
            ),
            Self::KeyTreeMismatch => f.write_str(
                "a PQ key origin is not in the key tree of its body (ZIP 333 for a single key, ZIP 48 for a threshold)",
            ),
        }
    }
}

impl core::error::Error for ParseError {}
