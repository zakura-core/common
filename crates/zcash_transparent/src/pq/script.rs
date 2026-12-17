//! Library-level PQ script execution under the output's signature scheme.
//!
//! The caller authenticates the spending script, selects this path explicitly, and
//! supplies the real transaction digest callback. The context is also caller-supplied:
//! this module deliberately does not freeze a protocol context or address.
//! All three PQ signature opcodes use the one signing mode of sighash variants 0 and 1,
//! `SIGHASH_ALL`.
//! Supplying the digest the spending transaction defines remains the digest callback's
//! responsibility.
//! Use [`super::output::PqOutput::verify_spend`] to authenticate a script against the
//! output that commits to it before selecting PQ execution and its fixed context.

use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, Error},
    pq,
    script::Code,
    signature::HashType,
};

use super::ParameterSet;

// Keep this private: callers enter through verify_script, which selects the
// bounded PQ parser and shared evaluator together.
struct Checker<'a, 'tx> {
    transaction: &'a CallbackTransactionSignatureChecker<'tx>,
    context: &'a [u8],
    parameters: ParameterSet,
}

impl pq::SignatureChecker for Checker<'_, '_> {
    fn check_signature(
        &self,
        argument: &[u8],
        public_key: &[u8],
        program: &Code,
    ) -> Result<bool, Error> {
        // Encoding errors abort even when the signature is empty. An empty signature
        // with a well-formed key deliberately pushes false without doing cryptography.
        // A false result for a non-empty one, including a missing digest, aborts the
        // spend in the evaluator, which also charges it to the input's budget first.
        // A key of any other length aborts, so an executed check accepts only this
        // parameter set's keys.
        if public_key.len() != self.parameters.public_key_bytes() {
            return Err(Error::PubKeyType);
        }
        if argument.is_empty() {
            return Ok(false);
        }
        if argument.len() != self.parameters.signature_bytes() {
            return Err(Error::PqSignatureSize);
        }
        let hash_type = HashType::from_bits(i32::from(pq::SIGHASH_ALL), true)
            .expect("SIGHASH_ALL is a valid hash type");
        let Some(digest) = (self.transaction.sighash)(program, &hash_type) else {
            return Ok(false);
        };
        Ok(super::verify(self.parameters, public_key, &digest, self.context, argument).is_ok())
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        self.transaction.check_lock_time(lock_time)
    }
}

/// Executes a supplied script under the PQ script rules, checking signatures with `parameters`.
///
/// It runs the script with `CHECKPQSIG`, `CHECKPQSIGVERIFY` and `CHECKPQSIGADD`;
/// the legacy `CHECKSIG`, `CHECKSIGVERIFY` and multisig opcodes are invalid. It does not
/// authenticate an output commitment, which [`super::output::PqOutput::verify_spend`] does
/// first. Each check given a non-empty signature costs [`ParameterSet::signature_bytes`] of
/// `input_bytes`, the length of the input script the arguments came from, body included, and
/// the script fails once its checks cost more or number more than
/// [`MAX_INPUT_CHECKS`](zcash_script::pq::MAX_INPUT_CHECKS). That bounds the checks a block
/// can demand by its size, about one ordinary block's worth whatever the scripts do.
///
/// Malformed signatures and keys abort, and so does a non-empty signature
/// that is cryptographically incorrect or has no digest. Only an empty signature with a
/// valid-length key is false.
///
/// The callback supplies the v7 digest for this input.
///
/// The result also counts the checks that ran with a non-empty signature; see
/// [`pq::eval_script_counted`].
pub(super) fn verify_script(
    parameters: ParameterSet,
    arguments: &[u8],
    program: &Code,
    context: &[u8],
    transaction: &CallbackTransactionSignatureChecker<'_>,
    input_bytes: usize,
) -> Result<pq::ScriptOutcome, pq::Error> {
    pq::eval_script_counted(
        arguments,
        program,
        &Checker {
            transaction,
            context,
            parameters,
        },
        parameters.check_budget(input_bytes),
    )
}
