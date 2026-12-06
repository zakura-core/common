//! Library-level PQ script execution under the output's signature scheme.
//!
//! The caller authenticates the spending script, selects this path explicitly, and
//! supplies the real transaction digest callback. The context is also caller-supplied:
//! this module deliberately does not freeze a protocol context or address.
//! The hash type byte of every non-empty signature that reaches an executed check is
//! decoded strictly and must be `SIGHASH_ALL`, under all three checking opcodes of a PQ
//! script: `OP_CHECKPQSIG`, `OP_CHECKPQSIGVERIFY` and `OP_CHECKPQSIGADD`.
//! Supplying the digest the spending transaction defines remains the digest callback's
//! responsibility.
//! Use [`super::output::PqOutput::verify_spend`] to authenticate a script against the
//! output that commits to it before selecting PQ execution and its fixed context.

use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, Error},
    pq,
    script::Code,
    signature::{self, HashType},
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
        if argument.len() != self.parameters.signature_bytes() + 1 {
            return Err(Error::PqSignatureSize);
        }
        // The evaluator has already required this byte to be `SIGHASH_ALL`, so the
        // callback is asked for that digest only.
        let hash_type =
            HashType::from_bits(i32::from(argument[self.parameters.signature_bytes()]), true)
                .map_err(|e| Error::from(signature::Error::from(e)))?;
        let Some(digest) = (self.transaction.sighash)(program, &hash_type) else {
            return Ok(false);
        };
        Ok(super::verify(
            self.parameters,
            public_key,
            &digest,
            self.context,
            &argument[..self.parameters.signature_bytes()],
        )
        .is_ok())
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        self.transaction.check_lock_time(lock_time)
    }
}

/// Executes a supplied script under the PQ script rules, checking signatures with `parameters`.
///
/// It runs the script with `CHECKPQSIG`, `CHECKPQSIGVERIFY` and `CHECKPQSIGADD`, and
/// refuses every opcode outside the PQ opcode table of [`zcash_script::pq`], the legacy
/// `CHECKSIG`, `CHECKSIGVERIFY` and multisig opcodes among them. It does not
/// authenticate an output commitment, which [`super::output::PqOutput::verify_spend`] does
/// first. Each check given a non-empty signature costs [`ParameterSet::signature_bytes`] of
/// `input_bytes`, the length of the input script the arguments came from, body included, and
/// the script fails once its checks cost more or number more than
/// [`MAX_INPUT_CHECKS`](zcash_script::pq::MAX_INPUT_CHECKS). That bounds the checks a block
/// can demand by its size, about one ordinary block's worth whatever the scripts do.
///
/// Malformed signatures, keys, and hash type bytes abort, and so does a non-empty signature
/// that is cryptographically incorrect or has no digest. Only an empty signature with a
/// valid-length key is false.
///
/// A non-empty signature naming a defined hash type other than `SIGHASH_ALL` aborts with
/// [`SigHashNotAll`](zcash_script::interpreter::Error::SigHashNotAll), before any digest
/// is requested and after the check has been charged to the budget, so a spend that is
/// also over budget reports the budget. `transaction` must supply the v7 digest for the
/// input; nothing here can check that it does.
pub(super) fn verify_script(
    parameters: ParameterSet,
    arguments: &[u8],
    program: &Code,
    context: &[u8],
    transaction: &CallbackTransactionSignatureChecker<'_>,
    input_bytes: usize,
) -> Result<bool, pq::Error> {
    pq::eval_script(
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
