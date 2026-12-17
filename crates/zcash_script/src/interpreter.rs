//! Execution of opcodes

use alloc::vec::Vec;
use core::num::TryFromIntError;
use core::slice::Iter;

use thiserror::Error;

#[cfg(feature = "signature-validation")]
use crate::external::pubkey::PubKey;
use crate::{num, script, signature};

/// Any error that can happen during interpretation of a single opcode.
#[allow(missing_docs)]
#[derive(Clone, PartialEq, Eq, Debug, Error)]
pub enum Error {
    #[error("OP_RETURN encountered")]
    OpReturn,

    /// __NB__: This doesn’t take an “actual count” argument, because `OpCount` depends on
    ///         conditional execution and thus can only be checked incrementally. However, we could
    ///         statically check a “minimum operation count” for a script, which could then include
    ///         the minimum in the error.
    #[error("operation count exceeded maxmimum of {}", MAX_OP_COUNT)]
    OpCount,

    #[error("stack depth exceeded maxmimum of {} entries", MAX_STACK_DEPTH)]
    StackSize(Option<TryFromIntError>),

    #[error(
        "signature count wasn’t in the range 1..={}{}",
        MAX_PUBKEY_COUNT,
        .0.map_or("", |e| ": {e}")
    )]
    SigCount(Option<TryFromIntError>),

    #[error(
        "public key count wasn’t in the range 1..={}{}",
        MAX_PUBKEY_COUNT,
        .0.map_or("", |e| ": {e}")
    )]
    PubKeyCount(Option<TryFromIntError>),

    // Failed verify operations
    #[error("verify operation failed")]
    Verify,

    // Logical/Format/Canonical errors
    #[error("bad opcode encountered")]
    BadOpcode,

    #[error("{}", .0.map_or("invalid stack operation encountered", |(elem, max)| "tried to retrieve element {elem} from a stack with {max} elements"))]
    InvalidStackOperation(Option<(usize, usize)>),

    #[error("unbalanced conditional encountered")]
    UnbalancedConditional,

    // OP_CHECKLOCKTIMEVERIFY
    #[error("negative lock time encountered")]
    NegativeLockTime,

    #[error("unsatisfied locktime condition")]
    UnsatisfiedLockTime,

    #[error("signature encoding error: {0}")]
    SignatureEncoding(signature::Error),

    #[error("non-minimal data encountered when minimal data required")]
    MinimalData,

    #[error("signature null dummy error")]
    SigNullDummy,

    #[error("public key type error")]
    PubKeyType,

    /// A PQ signature had a length other than its scheme's fixed one.
    #[error("invalid PQ signature length")]
    PqSignatureSize,

    /// The PQ evaluator bounds bytes as well as the legacy item count.
    #[error("PQ script stack byte limit exceeded")]
    StackBytes,

    /// `OP_CHECKSIG` and `OP_CHECKSIGVERIFY` are invalid anywhere in a PQ script, executed
    /// or not: a PQ script checks signatures only with its own opcodes, so a legacy opcode
    /// never takes a second meaning there.
    #[error("OP_CHECKSIG and OP_CHECKSIGVERIFY are invalid in PQ scripts; use OP_CHECKPQSIG")]
    PqLegacyCheckSig,

    /// `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` are invalid anywhere in a PQ
    /// script: they check ECDSA signatures, which a PQ coin must never accept, and they
    /// cannot say in advance how many checks they will run.
    #[error("multisig opcodes are invalid in PQ scripts; use OP_CHECKPQSIGADD")]
    PqMultisig,

    /// `OP_RIPEMD160`, `OP_SHA1` and `OP_HASH160` are invalid anywhere in a PQ script,
    /// executed or not. Their 160-bit results give about 2^80 resistance to collisions and
    /// to a quantum preimage search, against about 2^128 for the SHA-256 commitment.
    #[error("OP_RIPEMD160, OP_SHA1 and OP_HASH160 are invalid in PQ scripts; use OP_SHA256")]
    Pq160BitHash,

    /// `OP_2DUP`, `OP_3DUP`, `OP_OVER`, `OP_2OVER`, `OP_PICK` and `OP_TUCK` are invalid
    /// anywhere in a PQ script, executed or not. `OP_DUP` and `OP_IFDUP` are the only
    /// opcodes that copy a stack item there.
    #[error("copy opcodes other than OP_DUP and OP_IFDUP are invalid in PQ scripts")]
    PqCopyOpcode,

    /// An executed `OP_DUP` or `OP_IFDUP` in a PQ script found an item longer than 520
    /// bytes, the legacy limit on a stack element. A PQ input may push items up to a
    /// signature's length, but these copy at most what a legacy script could; `OP_IFDUP`
    /// refuses such an item even when it is false.
    #[error("OP_DUP and OP_IFDUP take at most 520 bytes in a PQ script")]
    PqDupSize,

    /// An executed `OP_SHA256`, `OP_HASH256`, `OP_EQUAL`, `OP_EQUALVERIFY` or `OP_VERIFY`
    /// in a PQ script would read an item longer than 520 bytes, the legacy limit on a stack
    /// element, or an executed `OP_SWAP`, `OP_ROT`, `OP_2SWAP`, `OP_2ROT` or `OP_ROLL` would
    /// reorder one. A signature-size argument can be consumed by a PQ check, not hashed,
    /// compared, reordered or tested for truth by an opcode; only the final result's truth is
    /// read whatever its length, once per input. The error carries the opcode that failed.
    #[error("this opcode takes items of at most 520 bytes in a PQ script")]
    PqOperandSize,

    /// A PQ spend ran more signature checks than its input pays for.
    #[error("PQ signature checks exceed the input's byte budget")]
    PqCheckBudget,

    /// A non-empty PQ signature failed. Only an empty signature may evaluate to false.
    #[error("non-empty PQ signature failed")]
    PqNullFail,

    /// A PQ `IF` or `NOTIF` was given something other than an empty item or `0x01`, so a
    /// third party could have swapped it for another value of the same truth.
    #[error("PQ IF/NOTIF argument must be empty or 0x01")]
    PqMinimalIf,

    // softfork safeness
    #[error("discouraged upgradable NOP encountered")]
    DiscourageUpgradableNOPs,

    /// A nonempty signature without the `SIGHASH_ALL` hash type, where only that hash
    /// type is allowed: under [`Flags::SigHashAllOnly`] in this evaluator, or in a
    /// post-quantum spend, which allows `SIGHASH_ALL` alone and takes no flags.
    #[error("signature hash type is not SIGHASH_ALL")]
    SigHashNotAll,

    // extensions (these don’t exist in C++, and thus map to `UnknownError`)
    /// Corresponds to the `scriptnum_error` exception in C++.
    #[error("script number error: {0}")]
    Num(num::Error),
}

impl Error {
    /// Convert errors that don’t exist in the C++ code into the cases that do.
    pub(crate) fn normalize(&self) -> Self {
        match self {
            Self::InvalidStackOperation(Some(_)) => Self::InvalidStackOperation(None),
            Self::SignatureEncoding(sig_err) => match sig_err {
                signature::Error::SigHashType(Some(_)) => {
                    Self::from(signature::Error::SigHashType(None))
                }
                signature::Error::SigDER(Some(_)) => Self::from(signature::Error::SigDER(None)),
                _ => self.clone(),
            },
            Self::StackSize(Some(_)) => Self::StackSize(None),
            Self::SigCount(Some(_)) => Self::SigCount(None),
            Self::PubKeyCount(Some(_)) => Self::PubKeyCount(None),
            _ => self.clone(),
        }
    }
}

impl From<num::Error> for Error {
    fn from(value: num::Error) -> Self {
        Error::Num(value)
    }
}

impl From<signature::Error> for Error {
    fn from(value: signature::Error) -> Self {
        Error::SignatureEncoding(value)
    }
}

/// Threshold for lock_time: below this value it is interpreted as block number,
/// otherwise as UNIX timestamp.
const LOCKTIME_THRESHOLD: i64 = 500_000_000; // Tue Nov  5 00:53:20 1985 UTC

/// The maximum number of operations allowed in a script component.
pub(crate) const MAX_OP_COUNT: u8 = 201;

/// The maximum number of pubkeys (and signatures, by implication) allowed in CHECKMULTISIG.
pub(crate) const MAX_PUBKEY_COUNT: u8 = 20;

bitflags::bitflags! {
    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    /// Script verification flags
    pub struct Flags: u32 {
        /// Evaluate P2SH subscripts (softfork safe,
        /// [BIP16](https://github.com/bitcoin/bips/blob/master/bip-0016.mediawiki).
        const P2SH = 1 << 0;

        /// Passing a non-strict-DER signature or one with undefined hashtype to a checksig operation causes script failure.
        /// Evaluating a pubkey that is not (0x04 + 64 bytes) or (0x02 or 0x03 + 32 bytes) by checksig causes script failure.
        /// (softfork safe, but not used or intended as a consensus rule).
        const StrictEnc = 1 << 1;

        /// Passing a non-strict-DER signature or one with S > order/2 to a checksig operation causes script failure
        /// (softfork safe, [BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 5).
        const LowS = 1 << 3;

        /// verify dummy stack item consumed by CHECKMULTISIG is of zero-length (softfork safe, [BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 7).
        const NullDummy = 1 << 4;

        /// Using a non-push operator in the scriptSig causes script failure (softfork safe, [BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 2).
        const SigPushOnly = 1 << 5;

        /// Require minimal encodings for all push operations (OP_0... OP_16, OP_1NEGATE where possible, direct
        /// pushes up to 75 bytes, OP_PUSHDATA1 up to 255 bytes, OP_PUSHDATA2 for anything larger). Evaluating
        /// any other push causes the script to fail ([BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 3).
        /// In addition, whenever a stack element is interpreted as a number, it must be of minimal length ([BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 4).
        /// (softfork safe)
        const MinimalData = 1 << 6;

        /// Discourage use of NOPs reserved for upgrades (NOP1-10)
        ///
        /// Provided so that nodes can avoid accepting or mining transactions
        /// containing executed NOP's whose meaning may change after a soft-fork,
        /// thus rendering the script invalid; with this flag set executing
        /// discouraged NOPs fails the script. This verification flag will never be
        /// a mandatory flag applied to scripts in a block. NOPs that are not
        /// executed, e.g.  within an unexecuted IF ENDIF block, are *not* rejected.
        const DiscourageUpgradableNOPs = 1 << 7;

        /// Require that only a single stack element remains after evaluation. This changes the success criterion from
        /// "At least one stack element must remain, and when interpreted as a boolean, it must be true" to
        /// "Exactly one stack element must remain, and when interpreted as a boolean, it must be true".
        /// (softfork safe, [BIP62](https://github.com/bitcoin/bips/blob/master/bip-0062.mediawiki) rule 6)
        /// Note: CLEANSTACK should never be used without P2SH.
        const CleanStack = 1 << 8;

        /// Verify CHECKLOCKTIMEVERIFY
        ///
        /// See [BIP65](https://github.com/bitcoin/bips/blob/master/bip-0065.mediawiki) for details.
        const CHECKLOCKTIMEVERIFY = 1 << 9;

        /// Require the `SIGHASH_ALL` hash type for every nonempty signature passed to a
        /// checksig operation, whether or not the operation goes on to check it.
        ///
        /// This is the consensus rule for transparent inputs of a v7 transaction signed with
        /// sighash variant 0 ([ZIP 248](https://zips.z.cash/zip-0248)) or, for PQ inputs,
        /// the shared variant 1: neither digest depends on the hash type, so any other hash
        /// type would be malleable.
        const SigHashAllOnly = 1 << 10;
    }
}

/// This verifies that a signature is correct for the given pubkey and script code.
pub trait SignatureChecker {
    /// Check that the signature is valid.
    fn check_sig(
        &self,
        script_sig: &signature::Decoded,
        vch_pub_key: &[u8],
        script_code: &script::Code,
    ) -> bool;

    /// Return true if the lock time argument is more recent than the time the script was evaluated.
    fn check_lock_time(&self, lock_time: i64) -> bool;
}

/// A signature checker that always fails. This is helpful in testing cases that don’t involve
/// `CHECK*SIG`.
pub struct NullSignatureChecker();

impl SignatureChecker for NullSignatureChecker {
    fn check_sig(
        &self,
        _script_sig: &signature::Decoded,
        _vch_pub_key: &[u8],
        _script_code: &script::Code,
    ) -> bool {
        false
    }

    fn check_lock_time(&self, _lock_time: i64) -> bool {
        false
    }
}

/// A signature checker that uses a callback to get necessary information about the transaction
/// involved.
///
/// The type and its lock-time rule are available without `signature-validation`, for checkers
/// that verify other signature schemes; only its ECDSA [`SignatureChecker`] impl needs it.
#[derive(Copy, Clone)]
pub struct CallbackTransactionSignatureChecker<'a> {
    /// The callback to be used to calculate the sighash.
    pub sighash: SighashCalculator<'a>,
    /// This is stored as an `i64` instead of the `u32` used by transactions to avoid partial
    /// conversions when reading from the stack.
    pub lock_time: i64,
    /// Whether this is the final UTXO in the transaction.
    pub is_final: bool,
}

/// Treat a stack entry as a generalized boolean. Anything other than 0 and -0 (minimal encoding not
/// required) is treated as `true`.
pub(crate) fn cast_to_bool(vch: &[u8]) -> bool {
    for i in 0..vch.len() {
        if vch[i] != 0 {
            // Can be negative zero
            if i == vch.len() - 1 && vch[i] == 0x80 {
                return false;
            }
            return true;
        }
    }
    false
}

/// Script is a stack machine (like Forth) that evaluates a predicate returning a bool indicating
/// valid or not.  There are no loops.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stack<T> {
    items: Vec<T>,
    /// The sum of the items' [`StackItem::payload_len`]. Every change to `items` goes through
    /// the methods below, which keep it exact, so the post-quantum stack-byte limit is checked
    /// without rescanning the stack after each opcode.
    payload_bytes: usize,
}

mod sealed {
    /// An element of a [`super::Stack`]. Public only so that it can bound `Stack`'s
    /// methods; this module is private, so no other crate can name or implement it.
    pub trait StackItem {
        /// Returns the bytes this element counts toward its stack's payload total.
        fn payload_len(&self) -> usize;
    }
}
use sealed::StackItem;

impl StackItem for Vec<u8> {
    fn payload_len(&self) -> usize {
        self.len()
    }
}

/// Conditional flags carry no payload.
impl StackItem for bool {
    fn payload_len(&self) -> usize {
        0
    }
}

// NB: This isn’t in `impl Stack`, because that requires us to specify type parameters, even though
//     this value doesn’t care about them.
/// The maximum number of elements allowed in the _combined_ stack and altstack.
pub(crate) const MAX_STACK_DEPTH: usize = 1000;

/// Wraps a Vec (or whatever underlying implementation we choose in a way that matches the C++ impl
/// and provides us some decent chaining)
impl<T: StackItem> Stack<T> {
    /// Creates an empty stack.
    pub(crate) fn new() -> Self {
        Stack {
            items: vec![],
            payload_bytes: 0,
        }
    }

    /// Fail if the Stack doesn’t contain at least `min` elements.
    pub(crate) fn check_len(&self, min: usize) -> Result<(), Error> {
        let len = self.items.len();
        if min <= len {
            Ok(())
        } else {
            Err(Error::InvalidStackOperation(Some((min - 1, len))))
        }
    }

    fn rindex(&self, i: usize) -> Result<usize, Error> {
        let len = self.items.len();
        if i < len {
            Ok(len - i - 1)
        } else {
            Err(Error::InvalidStackOperation(Some((i, len))))
        }
    }

    /// Gets an element from the stack without removing it., counting from the right. I.e.,
    /// `rget(0)` returns the top element.
    pub(crate) fn rget(&self, i: usize) -> Result<&T, Error> {
        let idx = self.rindex(i)?;
        self.items
            .get(idx)
            .ok_or(Error::InvalidStackOperation(None))
    }

    /// Removes and returns the top element from the stack.
    pub(crate) fn pop(&mut self) -> Result<T, Error> {
        let value = self
            .items
            .pop()
            .ok_or(Error::InvalidStackOperation(Some((0, self.items.len()))))?;
        self.payload_bytes -= value.payload_len();
        Ok(value)
    }

    /// Adds a new element to the top of the stack.
    pub(crate) fn push(&mut self, value: T) {
        self.payload_bytes += value.payload_len();
        self.items.push(value)
    }

    /// Returns the number of elements in the stack.
    pub(crate) fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns an iterator over the stack.
    fn iter(&self) -> Iter<'_, T> {
        self.items.iter()
    }

    /// Returns a reference to the last element of the stack.
    pub(crate) fn last(&self) -> Result<&T, Error> {
        self.items
            .last()
            .ok_or(Error::InvalidStackOperation(Some((0, self.items.len()))))
    }

    /// Removes an element from the stack, counting from the right.
    pub(crate) fn rremove(&mut self, start: usize) -> Result<T, Error> {
        let value = self.rindex(start).map(|rstart| self.items.remove(rstart))?;
        self.payload_bytes -= value.payload_len();
        Ok(value)
    }

    /// Inserts an element at the given index, counting from the right.
    pub(crate) fn rinsert(&mut self, i: usize, element: T) -> Result<(), Error> {
        let ri = self.rindex(i)?;
        self.payload_bytes += element.payload_len();
        self.items.insert(ri, element);
        Ok(())
    }

    // higher-level operations

    /// Perform a unary operation on the top stack element.
    pub(crate) fn unop(&mut self, op: impl FnOnce(T) -> Result<T, Error>) -> Result<(), Error> {
        self.pop().and_then(op).map(|res| self.push(res))
    }

    /// Call a binary function on the top two stack elements.
    pub(crate) fn binfn<R>(
        &mut self,
        op: impl FnOnce(T, T) -> Result<R, Error>,
    ) -> Result<R, Error> {
        let x2 = self.pop()?;
        let x1 = self.pop()?;
        op(x1, x2)
    }

    /// Perform a binary operation on the top two stack elements.
    pub(crate) fn binop(&mut self, op: impl FnOnce(T, T) -> Result<T, Error>) -> Result<(), Error> {
        self.binfn(op).map(|res| self.push(res))
    }
}

impl Stack<bool> {
    /// Returns a mutable reference to the last element of the stack.
    ///
    /// Only conditional flags, which carry no payload, can be changed in place, so this cannot
    /// make the payload total stale.
    pub(crate) fn last_mut(&mut self) -> Result<&mut bool, Error> {
        let len = self.items.len();
        self.items
            .last_mut()
            .ok_or(Error::InvalidStackOperation(Some((0, len))))
    }
}

impl<T: StackItem + Clone> Stack<T> {
    /// Returns the last element of the stack as well as the remainder of the stack.
    pub(crate) fn split_last(&self) -> Result<(&T, Stack<T>), Error> {
        self.items
            .split_last()
            .ok_or(Error::InvalidStackOperation(Some((0, self.items.len()))))
            .map(|(last, rem)| {
                (
                    last,
                    Stack {
                        items: rem.to_vec(),
                        payload_bytes: self.payload_bytes - last.payload_len(),
                    },
                )
            })
    }

    /// Copies the element at `i` (from the right) onto the top of the stack.
    pub(crate) fn repush(&mut self, i: usize) -> Result<(), Error> {
        self.rget(i).cloned().map(|v| self.push(v))
    }

    /// Moves the element at `i` (from the right) onto the top of the stack.
    pub(crate) fn move_to_top(&mut self, i: usize) -> Result<(), Error> {
        self.rremove(i).map(|v| self.push(v.clone()))
    }
}

/// This holds the various components that need to be carried between individual opcode evaluations.
///
/// **NB**: This intentionally doesn’t provide a `Clone` impl, to prevent resuse of old state.
#[derive(Debug, PartialEq, Eq)]
pub struct State {
    /// The primary evaluation stack.
    pub(crate) stack: Stack<Vec<u8>>,
    /// A secondary stack that elements can be moved to temporarily.
    pub(crate) altstack: Stack<Vec<u8>>,
    /// We keep track of how many operations have executed so far to prevent expensive-to-verify
    /// scripts
    op_count: u8,
    /// This keeps track of the conditional flags at each nesting level during execution. If we're
    /// in a branch of execution where *any* of these conditionals are false, we ignore opcodes
    /// unless those opcodes direct control flow (OP_IF, OP_ELSE, etc.).
    pub(crate) vexec: Stack<bool>,
}

impl State {
    /// Creates a state with an initial stack, but other components empty.
    pub(crate) fn initial(stack: Stack<Vec<u8>>) -> Self {
        Self::from_parts(stack, Stack::new(), 0, Stack::new())
    }

    /// Bumps the current `op_count` by one and errors if it exceeds `MAX_OP_COUNT`.
    pub(crate) fn increment_op_count(&mut self, by: u8) -> Result<(), Error> {
        self.op_count += by;
        if self.op_count <= MAX_OP_COUNT {
            Ok(())
        } else {
            Err(Error::OpCount)
        }
    }

    /// Create an arbitrary state.
    pub(crate) fn from_parts(
        stack: Stack<Vec<u8>>,
        altstack: Stack<Vec<u8>>,
        op_count: u8,
        vexec: Stack<bool>,
    ) -> Self {
        State {
            stack,
            altstack,
            op_count,
            vexec,
        }
    }

    /// Extract the altstack from the state.
    pub(crate) fn altstack(&self) -> &Stack<Vec<u8>> {
        &self.altstack
    }

    /// Fails if the primary and alternate stacks together hold more than `limit` payload
    /// bytes. Runs after every opcode, so it reads the stacks' running totals rather than
    /// summing their items.
    pub(crate) fn check_stack_bytes(&self, limit: usize) -> Result<(), Error> {
        if self.stack.payload_bytes + self.altstack.payload_bytes <= limit {
            Ok(())
        } else {
            Err(Error::StackBytes)
        }
    }
}

/// Are we in an executing branch of the script?
pub(crate) fn should_exec(vexec: &Stack<bool>) -> bool {
    vexec.iter().all(|value| *value)
}

/// All signature hashes are 32 bytes, since they are either:
/// - a SHA-256 output (for v1 or v2 transactions).
/// - a BLAKE2b-256 output (for v3 and above transactions).
pub(crate) const SIGHASH_SIZE: usize = 32;

/// A function which is called to obtain the sighash.
///    - script_code: the scriptCode being validated. Note that this not always
///      matches script_sig, i.e. for P2SH.
///    - hash_type: the hash type being used.
///
/// The `extern "C"` function that calls this doesn’t give much opportunity for rich failure
/// reporting, but returning `None` indicates _some_ failure to produce the desired hash.
pub type SighashCalculator<'a> =
    &'a dyn Fn(&script::Code, &signature::HashType) -> Option<[u8; SIGHASH_SIZE]>;

#[cfg(feature = "signature-validation")]
impl SignatureChecker for CallbackTransactionSignatureChecker<'_> {
    fn check_sig(
        &self,
        sig: &signature::Decoded,
        vch_pub_key: &[u8],
        script_code: &script::Code,
    ) -> bool {
        let pubkey = PubKey(vch_pub_key);

        pubkey.is_valid()
            && (self.sighash)(script_code, sig.sighash_type())
                .map(|sighash| pubkey.verify(&sighash, sig.sig()))
                .unwrap_or(false)
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        CallbackTransactionSignatureChecker::check_lock_time(self, lock_time)
    }
}

impl CallbackTransactionSignatureChecker<'_> {
    /// Whether `lock_time`, from `CHECKLOCKTIMEVERIFY`, is satisfied by this input: it is the
    /// same kind of lock time as the transaction's and no later, and the input is not final.
    pub fn check_lock_time(&self, lock_time: i64) -> bool {
        // There are two kinds of nLockTime: lock-by-blockheight
        // and lock-by-blocktime, distinguished by whether
        // nLockTime < LOCKTIME_THRESHOLD.
        //
        // We want to compare apples to apples, so fail the script
        // unless the type of nLockTime being tested is the same as
        // the nLockTime in the transaction.
        if self.lock_time < LOCKTIME_THRESHOLD && lock_time >= LOCKTIME_THRESHOLD
            || self.lock_time >= LOCKTIME_THRESHOLD && lock_time < LOCKTIME_THRESHOLD
            // Now that we know we're comparing apples-to-apples, the
            // comparison is a simple numeric one.
            || lock_time > self.lock_time
        {
            false
            // Finally the nLockTime feature can be disabled and thus
            // CHECKLOCKTIMEVERIFY bypassed if every txin has been
            // finalized by setting nSequence to maxint. The
            // transaction would be allowed into the blockchain, making
            // the opcode ineffective.
            //
            // Testing if this vin is not final is sufficient to
            // prevent this condition. Alternatively we could test all
            // inputs, but testing just this input minimizes the data
            // required to prove correct CHECKLOCKTIMEVERIFY execution.
        } else {
            !self.is_final
        }
    }
}

#[cfg(test)]
mod sighash_all_only_tests {
    use alloc::vec::Vec;

    use super::{Error, Flags, NullSignatureChecker};
    use crate::script::{self, Code};

    const OP_0: u8 = 0x00;
    const OP_1: u8 = 0x51;
    const OP_2: u8 = 0x52;
    const OP_IF: u8 = 0x63;
    const OP_ENDIF: u8 = 0x68;
    const OP_EQUAL: u8 = 0x87;
    const OP_NOT: u8 = 0x91;
    const OP_HASH160: u8 = 0xa9;
    const OP_CHECKSIG: u8 = 0xac;
    const OP_CHECKSIGVERIFY: u8 = 0xad;
    const OP_CHECKMULTISIG: u8 = 0xae;
    const OP_CHECKMULTISIGVERIFY: u8 = 0xaf;

    /// A push of a well-formed DER signature with `hash_type`, which the null checker
    /// rejects.
    fn sig(hash_type: u8) -> Vec<u8> {
        let mut der = const_hex::decode(
            "304502207fa7a6d1e0ee81132a269ad84e68d695483745cde8b541e3bf630749894e342a022100c1f7ab20e13e22fb95281a870f3dcf38d782e53023ee313d741ad0cfbc0c5090",
        )
        .unwrap();
        der.push(hash_type);
        let mut push = alloc::vec![u8::try_from(der.len()).unwrap()];
        push.extend_from_slice(&der);
        push
    }

    fn eval(sig: Vec<u8>, pub_key: Vec<u8>, flags: Flags) -> Result<bool, script::Error> {
        script::Raw::from_raw_parts(sig, pub_key)
            .eval(flags, &NullSignatureChecker())
            .map_err(|(_, e)| e)
    }

    fn is_not_all(result: Result<bool, script::Error>) -> bool {
        matches!(
            result,
            Err(script::Error::Interpreter(_, Error::SigHashNotAll))
        )
    }

    fn is_verify_failure(result: Result<bool, script::Error>) -> bool {
        matches!(result, Err(script::Error::Interpreter(_, Error::Verify)))
    }

    /// A push of `data`, which must be shorter than `OP_PUSHDATA1` needs.
    fn push(data: &[u8]) -> Vec<u8> {
        [&[u8::try_from(data.len()).unwrap()][..], data].concat()
    }

    /// `<sig> <bad pubkey> CHECKSIG NOT` succeeds because the check fails; the hash type
    /// rule applies anyway, since the signature was supplied to `CHECKSIG`.
    #[test]
    fn checksig_rejects_other_hash_types_even_when_unchecked() {
        let pub_key = alloc::vec![1, 0x00, OP_CHECKSIG, OP_NOT];
        for hash_type in [0x02, 0x03, 0x81, 0x00] {
            assert_eq!(
                eval(sig(hash_type), pub_key.clone(), Flags::empty()),
                Ok(true)
            );
            assert!(is_not_all(eval(
                sig(hash_type),
                pub_key.clone(),
                Flags::SigHashAllOnly
            )));
        }
        assert_eq!(
            eval(sig(0x01), pub_key.clone(), Flags::SigHashAllOnly),
            Ok(true)
        );
        // An empty signature carries no hash type.
        assert_eq!(
            eval(alloc::vec![OP_0], pub_key, Flags::SigHashAllOnly),
            Ok(true)
        );
    }

    /// In a 2-of-2 `CHECKMULTISIG` whose first check fails, the second signature is never
    /// checked, but it was still supplied.
    #[test]
    fn checkmultisig_checks_every_supplied_signature() {
        let pub_key = alloc::vec![OP_2, 1, 0x00, 1, 0x00, OP_2, OP_CHECKMULTISIG, OP_NOT];
        let sigs = |second: u8| [alloc::vec![OP_0], sig(0x01), sig(second)].concat();
        assert_eq!(eval(sigs(0x81), pub_key.clone(), Flags::empty()), Ok(true));
        assert!(is_not_all(eval(
            sigs(0x81),
            pub_key.clone(),
            Flags::SigHashAllOnly
        )));
        assert_eq!(eval(sigs(0x01), pub_key, Flags::SigHashAllOnly), Ok(true));
    }

    /// `CHECKSIGVERIFY` applies the rule before it verifies, so a signature with another
    /// hash type fails with `SigHashNotAll` rather than with the failed verification.
    #[test]
    fn checksigverify_rejects_other_hash_types() {
        let pub_key = alloc::vec![1, 0x00, OP_CHECKSIGVERIFY, OP_1];
        assert!(is_verify_failure(eval(
            sig(0x81),
            pub_key.clone(),
            Flags::empty()
        )));
        assert!(is_not_all(eval(
            sig(0x81),
            pub_key.clone(),
            Flags::SigHashAllOnly
        )));
        assert!(is_verify_failure(eval(
            sig(0x01),
            pub_key,
            Flags::SigHashAllOnly
        )));
    }

    #[test]
    fn checkmultisigverify_rejects_other_hash_types() {
        let pub_key = alloc::vec![OP_1, 1, 0x00, OP_1, OP_CHECKMULTISIGVERIFY, OP_1];
        let sigs = |hash_type: u8| [alloc::vec![OP_0], sig(hash_type)].concat();
        assert!(is_verify_failure(eval(
            sigs(0x82),
            pub_key.clone(),
            Flags::empty()
        )));
        assert!(is_not_all(eval(
            sigs(0x82),
            pub_key.clone(),
            Flags::SigHashAllOnly
        )));
        assert!(is_verify_failure(eval(
            sigs(0x01),
            pub_key,
            Flags::SigHashAllOnly
        )));
    }

    /// The `CHECKMULTISIG` dummy element is not a signature, so its last byte is not a
    /// hash type.
    #[test]
    fn checkmultisig_does_not_check_the_dummy_element() {
        let pub_key = alloc::vec![OP_1, 1, 0x00, OP_1, OP_CHECKMULTISIG, OP_NOT];
        let sigs = [sig(0x81), alloc::vec![OP_0]].concat();
        assert_eq!(eval(sigs, pub_key, Flags::SigHashAllOnly), Ok(true));
    }

    /// The rule applies to the signatures checked by a P2SH redeem script, which only runs
    /// under `P2SH`.
    #[test]
    fn p2sh_redeem_script_signatures_are_checked() {
        use ripemd::{Digest, Ripemd160};
        use sha2::Sha256;

        let redeem = alloc::vec![1, 0x00, OP_CHECKSIG, OP_NOT];
        let script_sig = [sig(0x81), push(&redeem)].concat();
        let pub_key = [
            &[OP_HASH160][..],
            &push(&Ripemd160::digest(Sha256::digest(&redeem))),
            &[OP_EQUAL],
        ]
        .concat();
        assert_eq!(
            eval(script_sig.clone(), pub_key.clone(), Flags::P2SH),
            Ok(true)
        );
        assert_eq!(
            eval(script_sig.clone(), pub_key.clone(), Flags::SigHashAllOnly),
            Ok(true)
        );
        assert!(is_not_all(eval(
            script_sig,
            pub_key,
            Flags::P2SH | Flags::SigHashAllOnly
        )));
    }

    /// A signature is only supplied to a checksig operation that executes: in an
    /// `OP_IF` branch that is not taken, the operation does not run.
    #[test]
    fn signatures_in_unexecuted_branches_are_not_checked() {
        let branch =
            |condition: u8| alloc::vec![condition, OP_IF, 1, 0x00, OP_CHECKSIG, OP_NOT, OP_ENDIF];
        assert_eq!(
            eval(sig(0x81), branch(OP_0), Flags::SigHashAllOnly),
            Ok(true)
        );
        assert!(is_not_all(eval(
            sig(0x81),
            branch(OP_1),
            Flags::SigHashAllOnly
        )));
    }

    #[test]
    fn code_is_unaffected_without_checksig() {
        let pub_key = Code(alloc::vec![OP_NOT]);
        assert_eq!(
            eval(alloc::vec![OP_0], pub_key.0, Flags::SigHashAllOnly),
            Ok(true)
        );
    }
}

#[cfg(test)]
mod stack_payload_tests {
    use alloc::{vec, vec::Vec};

    use super::Stack;

    /// Asserts that the running payload total equals the sum of the items' lengths.
    fn assert_exact(stack: &Stack<Vec<u8>>) {
        assert_eq!(
            stack.payload_bytes,
            stack.iter().map(Vec::len).sum::<usize>()
        );
    }

    /// Every method that adds, removes or replaces an item keeps the total exact.
    #[test]
    fn payload_total_tracks_every_change() {
        let mut stack = Stack::new();
        for len in [3, 0, 7, 1, 5] {
            stack.push(vec![0; len]);
            assert_exact(&stack);
        }
        stack.repush(2).unwrap();
        assert_exact(&stack);
        stack.move_to_top(4).unwrap();
        assert_exact(&stack);
        stack.rinsert(3, vec![0; 11]).unwrap();
        assert_exact(&stack);
        stack.rremove(1).unwrap();
        assert_exact(&stack);
        stack.unop(|item| Ok(vec![0; item.len() + 2])).unwrap();
        assert_exact(&stack);
        stack.binop(|a, b| Ok([a, b].concat())).unwrap();
        assert_exact(&stack);
        let (last, rest) = stack.split_last().unwrap();
        assert_eq!(rest.payload_bytes + last.len(), stack.payload_bytes);
        assert_exact(&rest);
        while stack.len() > 0 {
            stack.pop().unwrap();
            assert_exact(&stack);
        }
        assert_eq!(stack.payload_bytes, 0);
    }
}
