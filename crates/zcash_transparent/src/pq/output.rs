//! A PQ transparent output, carrying a format and a scheme, and the spends that satisfy it.
//!
//! A PQ output is not a script. It is a value, an output format, a signature scheme
//! within that format, and a commitment: the `SHA-256` of the script (the *body*) that a
//! spend must reveal and satisfy. In a v7 transaction these are fields of an entry in the
//! PQ output list of the transparent bundle (ZIP 248 type 0, variant 0), which
//! `zakura-primitives` encodes; this module holds what the spend rules need from them, [`PqOutput`].
//!
//! Format 0 is the only format defined so far: its commitment is always a thirty-two-byte
//! `SHA-256`. Its schemes are 1, Bonsai, and 2, hybrid Bonsai + Schnorr. A later format can change what the
//! commitment is without a new bundle type, and a later scheme can be added without a new
//! format. Within format 0 the scheme selects the parameter set and the signing context,
//! and each pair has its own [`signing_context`], which also names the network.
//!
//! Because a PQ output is never a legacy script, nothing about it is spendable under the
//! legacy rules: a node without these rules treats a non-zero PQ input or output count in
//! the transparent bundle as a decode error and rejects the transaction that carries it. No legacy script has a special meaning here; a legacy
//! output that happens to look like an old PQ output is an ordinary legacy output.
//!
//! Because the commitment covers the body alone, the same thirty-two bytes could appear in
//! outputs of two schemes once a second is defined. Those would be separate outputs,
//! separately funded, and the output alone decides which rules spend it, while the signing
//! context and the transaction's v7 signature digest both bind the pair a signature was
//! made for.
//!
//! The caller must supply a trusted previous output and a transaction checker bound to
//! that same output, amount and transaction, and must invoke these rules only where they
//! have been activated. The transaction-aware `TransactionData::prepare_pq_inputs` and
//! `PreparedPqInputs::verify` in `zakura-primitives` supply this context. This is a proposed library integration, not
//! node activation or relay policy.
//!
//! These rules take the signed message from the caller's digest callback, which must
//! supply the ZIP 248 sighash variant 0 digest for the input. That digest commits to every
//! effect of the transaction (through the transaction identifier), to every spent output,
//! and to the input's own position. It does not commit to the input scripts of other
//! inputs, and nothing here can check that the callback supplies it.
//!
//! The variant 0 digest does not depend on the hash type, so these checks themselves
//! require every non-empty signature to name `SIGHASH_ALL`, before a digest is requested.
//! That holds for `OP_CHECKBONSAISIG`, `OP_CHECKBONSAISIGVERIFY` and `OP_CHECKBONSAISIGADD` alike.
//! These rules take no legacy interpreter flags.
//!
//! No output rule can check the committed body, which is hidden until the spend:
//! committing to an unsatisfiable or anyone-can-spend body remains possible, and remains
//! the receiver's responsibility.

use core::fmt;

use zcash_protocol::consensus::NetworkType;
use zcash_script::{
    interpreter::CallbackTransactionSignatureChecker,
    pq,
    script::{self, Code},
};

use crate::util::sha256;

use super::ParameterSet;

/// The commitment length format 0 fixes.
pub const COMMITMENT_BYTES: usize = 32;

/// Fixed signing context, bound to the output format, its scheme, and the network.
///
/// Consensus branch identifiers are scoped to a network upgrade rather than to a network,
/// so no transaction digest separates mainnet from testnet; this context does.
///
/// The last two bytes are the format and the scheme within it. Both are here because the
/// scheme numbering restarts in each format, so two formats will reuse scheme numbers,
/// and a context that named only the scheme would let a signature made under one format
/// verify under another.
///
/// The scheme is what the context's last byte names, but the parameter set is what selects
/// it, which is sound only while the two are one to one, as [`ParameterSet::scheme`]
/// describes. A later format reusing a parameter set must take both the format and the
/// scheme here instead, or two pairs would share a context and the transaction's signature
/// digest would be left as the only thing binding a signature to the pair it was made for.
pub const fn signing_context(network: NetworkType, parameters: ParameterSet) -> &'static [u8] {
    match (network, parameters) {
        (NetworkType::Main, ParameterSet::Bonsai) => b"ZCASH/PQ/OUT/main\x00\x01",
        (NetworkType::Test, ParameterSet::Bonsai) => b"ZCASH/PQ/OUT/test\x00\x01",
        (NetworkType::Regtest, ParameterSet::Bonsai) => b"ZCASH/PQ/OUT/regtest\x00\x01",
        (NetworkType::Main, ParameterSet::BonsaiSchnorr) => b"ZCASH/PQ/OUT/main\x00\x02",
        (NetworkType::Test, ParameterSet::BonsaiSchnorr) => b"ZCASH/PQ/OUT/test\x00\x02",
        (NetworkType::Regtest, ParameterSet::BonsaiSchnorr) => b"ZCASH/PQ/OUT/regtest\x00\x02",
    }
}

/// A rejected body, commitment, or script evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The pushed script does not match the previous output's commitment.
    CommitmentMismatch,
    /// Bounded preliminary parsing or PQ execution rejected the input.
    Pq(pq::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CommitmentMismatch => f.write_str("PQ output commitment mismatch"),
            Self::Pq(error) => write!(f, "PQ input failed: {error}"),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Pq(error) => Some(error),
            _ => None,
        }
    }
}

impl From<pq::Error> for Error {
    fn from(error: pq::Error) -> Self {
        Self::Pq(error)
    }
}

/// A PQ output as the spend rules see it: the parameter set its format and scheme select,
/// and its commitment. Its source must be authenticated by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqOutput {
    parameters: ParameterSet,
    commitment: [u8; COMMITMENT_BYTES],
}

impl PqOutput {
    /// The output that commits to `commitment` under `parameters`.
    ///
    /// This is the spend-side view of a v7 PQ output, which carries its format,
    /// scheme and commitment as fields; decoding the output already rejects a pair no rules
    /// define, so no parsing is needed here. A sender does not use this: it writes the
    /// PQ output itself, through the transaction builder, from the commitment a
    /// recipient publishes in place of an address. Nothing here can check that a body
    /// exists for a commitment, so a wrong commitment makes an output nobody can spend,
    /// exactly as a wrong address does today.
    pub const fn new(parameters: ParameterSet, commitment: [u8; COMMITMENT_BYTES]) -> Self {
        Self {
            parameters,
            commitment,
        }
    }

    /// The output that commits to `body` under `parameters`.
    ///
    /// The body is both what the output commits to and what a spend executes, and it
    /// shares the PQ script-size bound, so a body no spend could execute is rejected. This
    /// checks size, not satisfiability.
    pub fn committing_to(parameters: ParameterSet, body: &Code) -> Result<Self, Error> {
        if body.0.len() > pq::MAX_SCRIPT_BYTES {
            return Err(pq::Error::from(script::Error::ScriptSize(None)).into());
        }
        Ok(Self::new(parameters, sha256::hash(&body.0)))
    }

    /// The parameter set this output's scheme selects.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The committed script's hash, under the algorithm this output's format fixes.
    pub fn commitment(&self) -> &[u8; COMMITMENT_BYTES] {
        &self.commitment
    }

    /// Authenticates the input's final pushed script against this output's commitment.
    ///
    /// `input` is the original serialized spending input. This is bounded parsing and
    /// authentication, not signature verification or activation. Failed authentication
    /// rejects; nothing falls back to another verifier.
    pub fn authenticate_spend<'a>(&self, input: &'a [u8]) -> Result<PqSpend<'a>, Error> {
        let scanned = pq::SpendingInput::scan(input)?;
        // Apply the script-size and stack-depth bounds before hashing, so an oversized
        // pushed script is rejected without hashing up to the whole input's worth of bytes.
        let arguments = scanned.pq_arguments()?;
        if sha256::hash(scanned.redeem_script()) != self.commitment {
            return Err(Error::CommitmentMismatch);
        }
        Ok(PqSpend {
            parameters: self.parameters,
            input: scanned,
            arguments,
        })
    }

    /// Verifies a spend of this output, authenticating the committed script first.
    ///
    /// `input` is the original serialized spending input, and `transaction` must be bound
    /// to this same output, amount and transaction. PQ execution has fixed rules,
    /// including absolute locktimes, canonical input pushes, a single final stack item and
    /// the shared operation-count limit, so it takes no legacy interpreter flags.
    ///
    /// The digest callback receives the executed script, which is exactly the script this
    /// output commits to. The v7 digest also commits to the previous output, hence directly
    /// to its format, scheme and commitment, and through the commitment to the body.
    ///
    /// A non-empty signature naming a hash type other than `SIGHASH_ALL` fails the spend,
    /// and no digest is requested for it; see [`super::script::verify_script`] for the order
    /// of the checks. Supplying the v7 digest remains the callback's duty; it returns `None`
    /// where there is none, and a non-empty signature with no digest fails the spend.
    pub fn verify_spend(
        &self,
        network: NetworkType,
        input: &[u8],
        transaction: &CallbackTransactionSignatureChecker<'_>,
    ) -> Result<bool, Error> {
        let selected = self.authenticate_spend(input)?;
        let parameters = selected.parameters;
        // Copy only an authenticated, size-bounded script.
        let body = Code(selected.body().to_vec());
        super::script::verify_script(
            parameters,
            selected.arguments,
            &body,
            signing_context(network, parameters),
            transaction,
            selected.input.input_bytes(),
        )
        .map_err(Error::from)
    }
}

/// Borrowed PQ script components, constructible only through commitment authentication.
pub struct PqSpend<'a> {
    parameters: ParameterSet,
    input: pq::SpendingInput<'a>,
    arguments: &'a [u8],
}

impl PqSpend<'_> {
    /// Parameter set selected by the authenticated output's scheme.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The authenticated script: what the output commits to, and all that executes.
    pub fn body(&self) -> &[u8] {
        self.input.redeem_script()
    }

    /// The most signature checks this spend can run: the checking opcodes in the committed
    /// body (inactive branches included), or what the input's byte budget pays for,
    /// whichever is fewer.
    ///
    /// Both are upper bounds. A body has no loops and no multisig, so each checking opcode
    /// runs at most once, and no check beyond the budget runs. So a 2-of-20 counts 2, and a
    /// body that checks one signature many times counts what its bytes pay for. Use this,
    /// not the legacy counter: that one stops at a PQ input's large pushes, and reads
    /// the PQ checking opcodes as unknown opcodes worth nothing.
    pub fn sig_op_count(&self) -> u32 {
        let opcodes = pq::signature_check_count(&Code(self.body().to_vec()));
        let budget = self
            .parameters
            .check_budget(self.input.input_bytes())
            .max_checks();
        opcodes.min(u32::try_from(budget).unwrap_or(u32::MAX))
    }
}

#[cfg(test)]
mod tests;
