use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use transparent::{address::Script, bundle::OutPoint, pq::output::commitment_to};
use zcash_protocol::{TxId, value::Zatoshis};
use zcash_script::pq;

use super::{Bundle, Input, KeyOrigin, KeyTree, Output, PQ_THRESHOLD_SCRIPT_TYPE};
use crate::transaction::v7::{PqTxOut, pq_parameters};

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
    /// Parses a PCZT input from its component parts.
    ///
    /// The coin is `value`, `format`, `scheme` and `commitment`. Parsing checks that the
    /// outpoint is not the null one, that the format and scheme pair is defined, that
    /// `body` fits [`pq::MAX_BODY_BYTES`] and hashes to the commitment, that every signature
    /// has the parameter set's signature length, and that a `scriptSig`, if present, fits
    /// [`pq::MAX_INPUT_SCRIPT_BYTES`], pushes `body` last and, with signatures, is the one
    /// the Spend Finalizer writes from those signatures. The PQ rules refuse a spend past
    /// either limit.
    ///
    /// Every signature and key origin must be keyed by a public key that `body` names
    /// ([`Input::signing_keys`]). Every key origin must name a ZIP 32 account and key index
    /// below 2^31, and be in the tree of the body's kind: ZIP 333 for a single-key body,
    /// ZIP 48 with the script type [`PQ_THRESHOLD_SCRIPT_TYPE`] for a threshold body.
    ///
    /// Parsing does not verify a signature or a `scriptSig`: that needs the transaction's
    /// effects. [`Bundle::sign`] verifies both, and [`Bundle::finalize_spends`] uses only
    /// the signatures that verify.
    #[allow(clippy::too_many_arguments)]
    pub fn parse(
        prevout_txid: [u8; 32],
        prevout_index: u32,
        sequence: Option<u32>,
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        body: Vec<u8>,
        key_origins: BTreeMap<Vec<u8>, KeyOrigin>,
        partial_signatures: BTreeMap<Vec<u8>, Vec<u8>>,
        script_sig: Option<Vec<u8>>,
        proprietary: BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, ParseError> {
        // Only a coinbase input names the null outpoint, and a v7 coinbase transaction
        // has no inputs.
        if OutPoint::new(prevout_txid, prevout_index) == OutPoint::NULL {
            return Err(ParseError::NullPrevout);
        }
        let coin = parse_txout(value, format, scheme, commitment)?;
        for key_origin in key_origins.values() {
            check_key_origin(Some(key_origin))?;
        }
        if body.len() > pq::MAX_BODY_BYTES {
            return Err(ParseError::BodyTooLarge);
        }
        if script_sig
            .as_ref()
            .is_some_and(|bytes| bytes.len() > pq::MAX_INPUT_SCRIPT_BYTES)
        {
            return Err(ParseError::ScriptSigTooLarge);
        }
        if commitment_to(&body) != commitment {
            return Err(ParseError::BodyMismatch);
        }
        // A spend reveals the committed script as its final push. A `scriptSig` that
        // reveals another script, or that the PQ rules cannot scan, cannot spend the coin.
        if script_sig.as_ref().is_some_and(|bytes| {
            !pq::SpendingInput::scan(bytes).is_ok_and(|scanned| scanned.body() == body)
        }) {
            return Err(ParseError::InvalidScriptSig);
        }
        for signature in partial_signatures.values() {
            let expected = coin.parameters().signature_bytes();
            if signature.len() != expected {
                return Err(ParseError::SignatureLength {
                    expected,
                    actual: signature.len(),
                });
            }
        }
        let input = Self {
            prevout_txid: TxId::from_bytes(prevout_txid),
            prevout_index,
            sequence,
            coin,
            body,
            key_origins,
            partial_signatures,
            script_sig: script_sig.map(|bytes| Script(zcash_script::script::Code(bytes))),
            proprietary,
        };
        // A signature or origin under a key the body does not name could never be used,
        // and a Signer could be steered into deriving a key the spend does not need.
        if input
            .key_origins
            .keys()
            .chain(input.partial_signatures.keys())
            .any(|key| !input.names_key(key))
        {
            return Err(ParseError::UnknownKey);
        }
        // A signer derives at the origin and compares the key with the body's, so an origin
        // in the other tree could never give one of the body's keys.
        if !input
            .key_origins
            .values()
            .all(|key_origin| input.uses_tree_of(key_origin))
        {
            return Err(ParseError::KeyTreeMismatch);
        }
        if !input.script_sig_agrees_with_signatures() {
            return Err(ParseError::ScriptSigMismatch);
        }
        Ok(input)
    }
}

impl Output {
    /// Parses a PCZT output from its component parts.
    ///
    /// The output is `value`, `format`, `scheme` and `commitment`. Parsing checks that
    /// the format and scheme pair is defined, and that a key origin, if present, names a
    /// ZIP 32 account and key index below 2^31 and is a ZIP 333 key: an output's key
    /// origin is never a ZIP 48 one ([`Output::set_key_origin`]).
    pub fn parse(
        value: u64,
        format: u8,
        scheme: u8,
        commitment: [u8; 32],
        key_origin: Option<KeyOrigin>,
        proprietary: BTreeMap<String, Vec<u8>>,
    ) -> Result<Self, ParseError> {
        check_key_origin(key_origin.as_ref())?;
        if key_origin
            .as_ref()
            .is_some_and(|origin| !matches!(origin.tree(), KeyTree::SingleKey { .. }))
        {
            return Err(ParseError::KeyTreeMismatch);
        }
        Ok(Self {
            txout: parse_txout(value, format, scheme, commitment)?,
            key_origin,
            proprietary,
        })
    }
}

/// Checks that a key origin names a ZIP 32 account and key index below 2^31 and, in ZIP 48,
/// the script type [`PQ_THRESHOLD_SCRIPT_TYPE`].
///
/// The key derivation uses the account and index as hardened child indices: it adds 2^31
/// to each and refuses a value that does not fit. ZIP 48 Revision 1 defines one script type
/// for PQ threshold keys, and a signer refuses to derive under any other. Parsing and the
/// Updater refuse such an origin first, so no Signer derives from one.
pub(super) fn check_key_origin(key_origin: Option<&KeyOrigin>) -> Result<(), ParseError> {
    const HARDENED: u32 = 1 << 31;
    let Some(origin) = key_origin else {
        return Ok(());
    };
    let script_type_ok = match origin.tree() {
        KeyTree::SingleKey { .. } => true,
        KeyTree::Threshold { script_type } => script_type == PQ_THRESHOLD_SCRIPT_TYPE,
    };
    if origin.account() >= HARDENED || origin.key_index() >= HARDENED || !script_type_ok {
        return Err(ParseError::InvalidKeyOrigin);
    }
    Ok(())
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
    /// The key origin's account or key index is 2^31 or more, or it is a ZIP 48 origin
    /// whose script type is not [`PQ_THRESHOLD_SCRIPT_TYPE`].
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
    /// The input's body is longer than [`pq::MAX_BODY_BYTES`].
    BodyTooLarge,
    /// The input's body does not hash to its coin's commitment.
    BodyMismatch,
    /// The input's signature is not the parameter set's signature length.
    SignatureLength {
        /// The parameter set's signature length.
        expected: usize,
        /// The signature's length.
        actual: usize,
    },
    /// The input's `scriptSig` is longer than [`pq::MAX_INPUT_SCRIPT_BYTES`].
    ScriptSigTooLarge,
    /// The input's `scriptSig` is not a push-only script whose final push is the input's
    /// body.
    InvalidScriptSig,
    /// The input has both signatures and a `scriptSig`, and the `scriptSig` is not the
    /// one that the Spend Finalizer writes from those signatures.
    ScriptSigMismatch,
    /// A signature or key origin is keyed by a public key that the input's body does not
    /// name.
    UnknownKey,
    /// A key origin is not in the key tree of the input's body (ZIP 333 for a single-key
    /// body, ZIP 48 for a threshold body), or an output's key origin is not a ZIP 333 key.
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
            Self::InvalidKeyOrigin => f.write_str(
                "a PQ key origin's account and key index must be below 2^31, and a threshold key origin's script type must be the ZIP 48 one",
            ),
            Self::InvalidValue => f.write_str("a PQ value is above MAX_MONEY"),
            Self::UnknownFormat { format, scheme } => {
                write!(f, "PQ format {format} and scheme {scheme} are not defined")
            }
            Self::BodyTooLarge => write!(
                f,
                "the PQ input's body is over the {}-byte script limit",
                pq::MAX_BODY_BYTES
            ),
            Self::BodyMismatch => {
                f.write_str("the PQ input's body does not hash to its coin's commitment")
            }
            Self::SignatureLength { expected, actual } => write!(
                f,
                "the PQ signature is {actual} bytes, but signatures under its parameter set are {expected} bytes"
            ),
            Self::ScriptSigTooLarge => write!(
                f,
                "the PQ input's scriptSig is over the {}-byte input limit",
                pq::MAX_INPUT_SCRIPT_BYTES
            ),
            Self::InvalidScriptSig => {
                f.write_str("the PQ input's scriptSig does not push its body last")
            }
            Self::ScriptSigMismatch => {
                f.write_str("the PQ input's scriptSig does not spend its signatures")
            }
            Self::UnknownKey => f.write_str(
                "a PQ signature or key origin is for a key the input's body does not name",
            ),
            Self::KeyTreeMismatch => f.write_str(
                "a PQ key origin is not in the key tree of its input's body (ZIP 333 for a single key, ZIP 48 for a threshold) or, for an output, not a ZIP 333 key",
            ),
        }
    }
}

impl core::error::Error for ParseError {}
