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
    Bundle, Input, KeyOrigin, Output, PQ_THRESHOLD_SCRIPT_TYPE, SHARED_AUTHORIZATION_KEY,
    SHARED_AUTHORIZATION_VALUE, body_matches_commitment, single_key_public_key_of,
};
use crate::transaction::v7::{PqTxOut, SharedPqError, pq_parameters};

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
    ///
    /// The inputs share one authorization if they carry the proprietary entry
    /// [`SHARED_AUTHORIZATION_KEY`]. Returns
    /// [`ParseError::SharedMarker`] if some inputs carry it and others do not. When they
    /// all do, this checks every condition of shared authorization that the section
    /// decides, and returns [`ParseError::SharedAuthorization`] for one it breaks (fewer
    /// than 2 or more than 512 inputs, sequence numbers that differ, coins locked
    /// differently or not format 0 and Bonsai, an empty first script, or a script on a
    /// later input) and [`ParseError::SharedLaterInput`] for a signature on a later input.
    /// The consensus branch and the legacy transparent inputs lie outside the section:
    /// check them with [`Bundle::check_shared_authorization`].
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
        let marked = inputs
            .iter()
            .filter(|input| input.is_marked_shared())
            .count();
        if marked != 0 && marked != inputs.len() {
            return Err(ParseError::SharedMarker);
        }
        let bundle = Self { inputs, outputs };
        bundle.check_shared_section()?;
        Ok(bundle)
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
    ///   public-key length, and every signature has the parameter set's signature length;
    /// - when `body` is present and is a single-key or threshold body, every key in
    ///   `partial_signatures` and `key_origins` is named by `body`;
    /// - `proprietary`, if it holds [`SHARED_AUTHORIZATION_KEY`],
    ///   holds [`SHARED_AUTHORIZATION_VALUE`] there.
    ///   Such an input may carry an empty `input_script`, as a later input of a shared
    ///   authorization does; [`Bundle::parse`] checks where in the section it sits.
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
        let shared = match proprietary.get(SHARED_AUTHORIZATION_KEY) {
            None => false,
            Some(value) if value[..] == SHARED_AUTHORIZATION_VALUE => true,
            Some(_) => return Err(ParseError::SharedMarker),
        };
        let coin = parse_txout(value, format, scheme, commitment)?;
        let expected_pk = coin.parameters().public_key_bytes();
        let expected_sig = coin.parameters().signature_bytes();

        check_body(body.as_deref(), &commitment)?;

        // A later input of a shared authorization carries an empty script.
        if let Some(bytes) = input_script
            .as_deref()
            .filter(|bytes| !(shared && bytes.is_empty()))
        {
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
        if key_origins.keys().any(|key| key.len() != expected_pk) {
            return Err(ParseError::UnknownKey);
        }
        check_body_keys(
            coin.parameters(),
            body.as_deref(),
            key_origins
                .keys()
                .chain(partial_signatures.keys())
                .map(Vec::as_slice),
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
    /// - every entry in `key_origins` has a public key of the parameter set's length;
    /// - when `body` is present and is a single-key or threshold body, every key in
    ///   `key_origins` is named by `body`.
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
        if key_origins.keys().any(|key| key.len() != expected_pk) {
            return Err(ParseError::UnknownKey);
        }
        check_body_keys(
            txout.parameters(),
            body.as_deref(),
            key_origins.keys().map(Vec::as_slice),
        )?;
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
pub(super) fn check_key_origin(origin: &KeyOrigin, expected_scheme: u8) -> Result<(), ParseError> {
    const HARDENED: u32 = 1 << 31;
    let path = origin.path();
    let shape_ok = match origin.zip_number() {
        333 => matches!(path, [_, _, 0 | 1, _]),
        48 => matches!(path, [_, _, PQ_THRESHOLD_SCRIPT_TYPE, 0 | 1, _]),
        _ => (2..=8).contains(&path.len()),
    };
    if !shape_ok
        || path.iter().any(|&element| element >= HARDENED)
        || origin.scheme() != expected_scheme
        || origin.mode() > 1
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

/// Checks key membership independently of the ZIP used to derive each key.
pub(super) fn check_body_keys<'a>(
    parameters: ParameterSet,
    body: Option<&[u8]>,
    keys: impl Iterator<Item = &'a [u8]>,
) -> Result<(), ParseError> {
    let Some(body) = body else {
        return Ok(());
    };
    let mut keys = keys.peekable();
    if keys.peek().is_none() {
        return Ok(());
    }
    let unknown = match classify_body(parameters, body) {
        BodyKind::Other => false,
        BodyKind::SingleKey(expected) => keys.any(|key| key != expected),
        BodyKind::Threshold(members) => keys.any(|key| !members.contains(key)),
    };
    if unknown {
        Err(ParseError::UnknownKey)
    } else {
        Ok(())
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
    /// A PQ key origin has an invalid path, scheme, or mode.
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
    /// Some inputs carry the shared authorization marker and others do not, or an input
    /// carries it with another value.
    SharedMarker,
    /// The inputs carry the shared authorization marker, and break a condition of shared
    /// authorization that the section decides.
    SharedAuthorization(SharedPqError),
    /// The input at this index, after the first, of a section whose inputs share one
    /// authorization carries a signature. Only the first input is signed.
    SharedLaterInput(usize),
    /// The proprietary key is reserved for the shared authorization marker, which only
    /// the Constructor sets.
    ReservedProprietaryKey,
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
                "a PQ key origin has an invalid path, scheme, or mode",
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
            Self::SharedMarker => f.write_str(
                "the shared authorization marker is not on every PQ input with its one value",
            ),
            Self::SharedAuthorization(e) => e.fmt(f),
            Self::SharedLaterInput(index) => write!(
                f,
                "PQ input {index} shares the first input's authorization but carries a signature"
            ),
            Self::ReservedProprietaryKey => {
                f.write_str("the proprietary key is reserved for the shared authorization marker")
            }
        }
    }
}

impl core::error::Error for ParseError {}
