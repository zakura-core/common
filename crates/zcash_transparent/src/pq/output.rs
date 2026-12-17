//! A PQ transparent output, carrying a format and a scheme, and the spends that satisfy it.
//!
//! A PQ output is not a script. It is a value, an output format, a signature scheme
//! within that format, and a commitment: the personalized `BLAKE2b-256` of the script (the *body*) that a
//! spend must reveal and satisfy (see [`commitment_to`]). In a v7 transaction these are fields of an entry in the
//! PQ output list of the transparent bundle (ZIP 248 type 0, variant 0), which
//! `zakura-primitives` encodes; this module holds what the spend rules need from them, [`PqOutput`].
//!
//! Format 0 is the only format defined so far: its commitment is always a thirty-two-byte
//! personalized `BLAKE2b-256`, and scheme 1, Bonsai, is its only scheme. A later format can change what the
//! commitment is without a new bundle type, and a later scheme can be added without a new
//! format. Within format 0 the scheme selects the parameter set. Every spend signs under
//! the same [`SIGNING_CONTEXT`], whatever its format, scheme or network.
//!
//! A PQ output is never a legacy script, so the legacy rules cannot spend it, and no legacy
//! script has a special meaning here.
//!
//! Because the commitment covers the body alone, the same thirty-two bytes could appear in
//! outputs of two schemes once a second is defined. Those would be separate outputs,
//! separately funded, and the output alone decides which rules spend it, while the
//! transaction's v7 signature digest binds the pair a signature was made for.
//!
//! The caller must supply a trusted previous output and a transaction checker bound to
//! that same output, amount and transaction, and must invoke these rules only where they
//! have been activated.
//!
//! These rules take the signed message from the caller's digest callback, which must
//! supply the digest that the input's sighash variant defines. Under variant 0 (ZIP 248)
//! the input signs alone: the digest commits to every effect of the transaction (through
//! the transaction identifier), to every spent output, and to the input's own position.
//! Under variant 1, shared authorization from NU9, the first PQ input's script authorizes
//! every PQ input, and its digest is the same for all of them: it commits to the
//! transaction identifier and every spent output but to no input's position. Neither
//! commits to the input scripts of other inputs, and nothing here can check that the
//! callback supplies the right one. A shared authorization must also run at least one
//! signature check, which [`PqOutput::verify_spend_counted`] reports.
//!
//! All three PQ signature opcodes request the digest with implicit `SIGHASH_ALL`.
//!
//! No output rule can check the committed body, which is hidden until the spend:
//! committing to an unsatisfiable or anyone-can-spend body remains possible, and remains
//! the receiver's responsibility.

use core::fmt;

use zcash_script::{interpreter::CallbackTransactionSignatureChecker, pq, script::Code};

use super::ParameterSet;

/// The commitment length format 0 fixes.
pub const COMMITMENT_BYTES: usize = 32;

/// The `BLAKE2b` personalization of a format 0 commitment.
pub const COMMITMENT_PERSONALIZATION: &[u8; 16] = b"ZcashIP273Script";

/// The format 0 commitment to `body`: `BLAKE2b-256` over the exact body bytes, personalized
/// with [`COMMITMENT_PERSONALIZATION`].
///
/// The personalization keeps the commitment apart from every other hash of the same bytes,
/// such as a pay-to-script hash of an identical script on another chain, and matches the
/// personalized `BLAKE2b-256` the transaction digests already use.
pub fn commitment_to(body: &[u8]) -> [u8; COMMITMENT_BYTES] {
    blake2b_simd::Params::new()
        .hash_length(COMMITMENT_BYTES)
        .personal(COMMITMENT_PERSONALIZATION)
        .hash(body)
        .as_bytes()
        .try_into()
        .expect("the hash length is COMMITMENT_BYTES")
}

/// The signing context of every PQ spend: the six bytes `ZcashT`, for a Zcash transparent
/// spend.
///
/// It names what the signature authorizes, so these signatures stay apart from anything
/// else the same key might sign. It is the same on every network and for every format and
/// scheme. Like transparent, Sapling and Orchard signatures before it, a PQ signature signs
/// the transaction's signature digest and does not name the network. The v7 PQ signature
/// digest already commits to the spent coin, its value, format, scheme and commitment, and
/// Bonsai's own hashes already identify the scheme, so the context repeats neither.
pub const SIGNING_CONTEXT: &[u8] = b"ZcashT";

// The first digest stage fits one 128-byte BLAKE2b block: a 20-byte randomizer,
// 40-byte public key, two framing bytes, context and 32-byte transaction digest.
const _: () = assert!(20 + 40 + 2 + SIGNING_CONTEXT.len() + 32 <= 128);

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
    /// This is the spend-side view of a v7 PQ output, which carries its format, scheme and
    /// commitment as fields; decoding the output already rejects a pair no rules define, so
    /// no parsing is needed here. The caller takes both from the trusted previous output.
    /// Nothing here can check that a body exists for a commitment, so a wrong commitment
    /// makes an output nobody can spend, exactly as a wrong address does today.
    pub const fn new(parameters: ParameterSet, commitment: [u8; COMMITMENT_BYTES]) -> Self {
        Self {
            parameters,
            commitment,
        }
    }

    /// The output that commits to `body` under `parameters`.
    ///
    /// This calls [`pq::check_body`] before committing funds to the script.
    /// A body that passes these checks may still have no successful spend.
    pub fn committing_to(parameters: ParameterSet, body: &Code) -> Result<Self, Error> {
        pq::check_body(body)?;
        Ok(Self::new(parameters, commitment_to(&body.0)))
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
        // The scan applies the script-size and stack-depth bounds, so an oversized pushed
        // script is rejected without hashing up to the whole input's worth of bytes.
        let scanned = pq::SpendingInput::scan(input)?;
        if commitment_to(scanned.body()) != self.commitment {
            return Err(Error::CommitmentMismatch);
        }
        Ok(PqSpend {
            parameters: self.parameters,
            input: scanned,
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
    /// If the callback returns `None`, verification of a non-empty signature fails.
    ///
    /// Only `Ok(true)` authorizes the spend. `Ok(false)` is a script that ended false, such
    /// as a threshold short of signatures, and the caller rejects it like an error.
    ///
    /// [`Self::verify_spend_counted`] runs the same verification and also reports how many
    /// signature checks ran.
    pub fn verify_spend(
        &self,
        input: &[u8],
        transaction: &CallbackTransactionSignatureChecker<'_>,
    ) -> Result<bool, Error> {
        self.verify_spend_counted(input, transaction)
            .map(|outcome| outcome.success)
    }

    /// Runs exactly the verification of [`Self::verify_spend`], with the same results and
    /// errors, and also reports how many PQ checking opcodes ran with a non-empty
    /// signature.
    ///
    /// Only a [`ScriptOutcome::success`] of `true` authorizes the spend. A shared
    /// authorization of several post-quantum inputs also needs
    /// [`ScriptOutcome::signature_checks`] to be at least one, so that the spend is bound
    /// to the transaction's signature digest; an individual spend does not.
    ///
    /// [`ScriptOutcome::success`]: zcash_script::pq::ScriptOutcome::success
    /// [`ScriptOutcome::signature_checks`]: zcash_script::pq::ScriptOutcome::signature_checks
    pub fn verify_spend_counted(
        &self,
        input: &[u8],
        transaction: &CallbackTransactionSignatureChecker<'_>,
    ) -> Result<pq::ScriptOutcome, Error> {
        let selected = self.authenticate_spend(input)?;
        let parameters = selected.parameters;
        // Copy only an authenticated, size-bounded script.
        let body = Code(selected.body().to_vec());
        super::script::verify_script(
            parameters,
            selected.input.arguments(),
            &body,
            SIGNING_CONTEXT,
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
}

impl PqSpend<'_> {
    /// Parameter set selected by the authenticated output's scheme.
    pub fn parameters(&self) -> ParameterSet {
        self.parameters
    }

    /// The authenticated script: what the output commits to, and all that executes.
    pub fn body(&self) -> &[u8] {
        self.input.body()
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
