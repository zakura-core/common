//! Library-level PQ script execution under SLH-DSA.
//!
//! The caller authenticates the spending script, selects this path explicitly, and
//! supplies the real transaction digest callback. The context is also caller-supplied:
//! this module deliberately does not freeze a protocol context, marker, or address.
//! The hash type byte of every non-empty signature that reaches an executed check is
//! decoded strictly, and the caller's [`SignedHashTypes`] then says which of the six
//! defined hash types that signature may name. The rule applies to all three checking
//! opcodes of a PQ script: `OP_CHECKSIG`, `OP_CHECKSIGVERIFY` and `OP_CHECKSIGADD`.
//! Transaction-dependent rules (including SINGLE's corresponding output) remain the digest
//! callback's responsibility, as does supplying the digest the transaction's version
//! defines.
//! Use [`super::output::parse_output`] and [`super::output::PqOutput::verify_spend`] to
//! authenticate a script against the output that commits to it before selecting PQ
//! execution and its fixed context.

use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, Error, Flags, SignatureChecker},
    pq,
    script::Code,
    signature::{self, HashType},
};

use super::ParameterSet;

/// The hash types a signature in a PQ spend may name, which the version of the spending
/// transaction decides.
///
/// This is a rule of its own, checked here, and not left to the digest callback: a digest
/// that does not depend on the hash type would otherwise verify under every hash type
/// byte, and anyone relaying the transaction could change that byte without invalidating
/// the signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignedHashTypes {
    /// The six hash types of ZIP 244: `SIGHASH_ALL`, `SIGHASH_NONE` and `SIGHASH_SINGLE`,
    /// each with or without `SIGHASH_ANYONECANPAY`. For a transaction whose signature
    /// digest is defined per hash type, as the ZIP 244 digest of a v5 transaction is.
    Zip244,
    /// `SIGHASH_ALL` only. For a v7 transaction. An input that signs by itself uses
    /// sighash variant 0 of ZIP 248, and inputs that share one authorization use the
    /// group digest of a proposed follow-up to it. Each digest commits to every effect of
    /// the transaction and to every spent output, and does not depend on the hash type.
    ///
    /// ZIP 248 states this rule for the legacy checking opcodes. Here it covers
    /// `OP_CHECKSIGADD` as well, the third checking opcode of a PQ script. A byte that is
    /// none of the six defined hash types is reported as an undefined hash type, where the
    /// legacy evaluator's `SigHashAllOnly` flag reports it as not `SIGHASH_ALL`: the spend
    /// is invalid either way, and only the error differs.
    AllOnly,
}

// Keep this private: callers enter through verify_script, which selects the
// bounded PQ parser and shared evaluator together.
struct Checker<'a, 'tx> {
    transaction: &'a CallbackTransactionSignatureChecker<'tx>,
    context: &'a [u8],
    parameters: ParameterSet,
    hash_types: SignedHashTypes,
}

impl SignatureChecker for Checker<'_, '_> {
    fn check_signature(
        &self,
        argument: &[u8],
        public_key: &[u8],
        _flags: Flags,
        program: &Code,
    ) -> Result<bool, Error> {
        // Encoding errors abort even when the signature is empty. An empty signature
        // with a well-formed key deliberately pushes false without doing cryptography.
        // A false result for a non-empty one, including a missing digest, aborts the
        // spend in the evaluator, which also charges it to the input's budget first.
        // A key of any other length aborts, so no body can mix algorithms: an ECDSA
        // branch parses, then kills the spend if it is ever taken.
        if public_key.len() != self.parameters.public_key_bytes() {
            return Err(Error::PubKeyType);
        }
        if argument.is_empty() {
            return Ok(false);
        }
        if argument.len() != self.parameters.signature_bytes() + 1 {
            return Err(Error::PqSignatureSize);
        }
        let hash_type =
            HashType::from_bits(i32::from(argument[self.parameters.signature_bytes()]), true)
                .map_err(|e| Error::from(signature::Error::from(e)))?;
        // After the strict decode, so a byte that is no hash type at all is reported as
        // that, and before any digest is requested, so the rule does not depend on what
        // the callback does with a hash type it should never have been asked about. The
        // evaluator has already charged this check to the input's budget by now, as it
        // charges every check given a non-empty signature before the signature is examined.
        match self.hash_types {
            SignedHashTypes::Zip244 => {}
            SignedHashTypes::AllOnly => {
                if hash_type.raw_bits() != i32::from(crate::sighash::SIGHASH_ALL) {
                    return Err(Error::SigHashNotAll);
                }
            }
        }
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

    fn check_sig(&self, _: &signature::Decoded, _: &[u8], _: &Code) -> bool {
        // There is no ECDSA fallback in the PQ path.
        false
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        self.transaction.check_lock_time(lock_time)
    }
}

/// Executes a supplied script using SLH-DSA under the PQ script rules.
///
/// This library-only harness parses actual serialized input pushes and runs the script with
/// `CHECKSIG`, `CHECKSIGVERIFY` and `CHECKSIGADD`; multisig opcodes are invalid. It does not
/// authenticate an output commitment or activate PQ transactions. Each check given a
/// non-empty signature costs [`ParameterSet::signature_bytes`] of `input_bytes`, the whole
/// serialized input the arguments came from, revealed script included, and the script fails
/// once its checks cost more. That bounds the checks a block can demand by its size, about
/// one ordinary block's worth whatever the scripts do.
/// The private verifier cannot be passed to a legacy evaluator by callers.
///
/// Malformed signatures, keys, and selectors abort, and so does a non-empty signature
/// that is cryptographically incorrect or has no digest (such as `SIGHASH_SINGLE` without
/// a corresponding output). Only an empty signature with a valid-length key is false.
///
/// `hash_types` says which hash types a non-empty signature may name. A signature naming
/// a defined hash type outside that set aborts with
/// [`SigHashNotAll`](zcash_script::interpreter::Error::SigHashNotAll), before any digest
/// is requested and after the check has been charged to the budget, so a spend that is
/// also over budget reports the budget. An empty signature names no hash type and is
/// unaffected. `transaction` must still supply the digest that the spending transaction's
/// version defines for the input; nothing here can check that it does.
pub fn verify_script(
    parameters: ParameterSet,
    arguments: &[u8],
    program: &Code,
    context: &[u8],
    hash_types: SignedHashTypes,
    transaction: &CallbackTransactionSignatureChecker<'_>,
    input_bytes: usize,
) -> Result<bool, pq::Error> {
    if context.len() > 255 {
        return Err(pq::Error::ContextSize);
    }
    pq::eval_script(
        arguments,
        program,
        &Checker {
            transaction,
            context,
            parameters,
            hash_types,
        },
        parameters.check_budget(input_bytes),
    )
}
