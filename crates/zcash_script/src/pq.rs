//! Explicit, library-only execution of a spending script with large PQ arguments.
//!
//! This is not output validation: the caller must authenticate the supplied spending
//! script and select its verifier. There is no output marker, script commitment,
//! P2SH expansion, address format, or network activation here. Legacy parsers and
//! evaluators keep their existing limits even when this feature is enabled.
//!
//! Only the push-only input has larger items. The spending program uses the existing
//! opcode parser and shared execution loop. These provisional harness limits are not proposed
//! consensus limits; transaction/block work and relay qualification remain separate.
//!
//! Unlike the legacy evaluator, this one requires a canonical input, because ZIP 248 leaves
//! the serialized input out of the transaction identifier and a third party could otherwise
//! edit someone else's spend and keep it valid:
//!
//! - every item the input pushes, and every push the script executes, uses its shortest
//!   encoding;
//! - every item read as a number is minimally encoded, so `1` has one spelling;
//! - `IF` and `NOTIF` take only an empty item or `0x01`, so a true `OP_1` cannot become
//!   `OP_2`, nor a false `OP_0` a pushed `0x00` or `0x80` (Bitcoin's `MINIMALIF`);
//! - execution ends with exactly one item on the stack.
//!
//! An item a script reads only for its truth elsewhere, through `VERIFY`, `IFDUP` or as the
//! final result, is not constrained; a script that takes such an item from its input
//! accepts every value of the same truth.
//!
//! A PQ script checks signatures only with opcodes of its own, which no legacy script
//! defines: [`OP_CHECKBONSAISIG`], [`OP_CHECKBONSAISIGVERIFY`] and [`OP_CHECKBONSAISIGADD`].
//! Their bytes are unknown opcodes to the legacy evaluator, which fails a script that
//! executes one. The legacy `CHECKSIG`, `CHECKSIGVERIFY`, `CHECKMULTISIG` and
//! `CHECKMULTISIGVERIFY` are invalid wherever they appear in a PQ script, executed or not,
//! so no opcode means one thing in a legacy script and another here.
//!
//! The signature checks a spend may run are bounded by its size. A legacy script can check
//! one signature many times, by copying it or through the key trials of `CHECKMULTISIG`,
//! so the number of checks a block demands is not bounded by how many signatures fit in it.
//! Here:
//!
//! - `CHECKBONSAISIGADD` (Bitcoin's BIP 342 `CHECKSIGADD`) is the threshold primitive. A k-of-n
//!   gives every key its own slot, and each slot holds a signature or an empty item, so it
//!   runs exactly k checks for k signatures.
//! - A non-empty signature that fails makes the spend invalid; only an empty one is false.
//! - Every check run with a non-empty signature costs [`CheckBudget`]'s per-check bytes, one
//!   signature's worth, and a spend whose checks cost more than its input is invalid. An
//!   honest check is paid for by its own signature; a copy is a check with no bytes behind
//!   it. So a block can never demand more checks than its size divided by the signature
//!   size, however its scripts are written.
//!
//! ## How a spend runs
//!
//! The caller first finds the script with [`SpendingInput::scan`] and checks it against the
//! output's commitment. [`eval_script`] then runs it on the shared legacy interpreter, with
//! the PQ rules added around it:
//!
//! 1. `parse_input_stack` reads the input's pushes onto the starting stack, refusing
//!    anything that is not a push in its shortest encoding.
//! 2. The shared parser decodes each opcode of the script, and
//!    `PqInstruction::from_parsed_opcode` gives it its PQ meaning: the unknown bytes `0xba`
//!    to `0xbc` become Bonsai checks (`BonsaiCheckOpcode`), the legacy signature checks are
//!    refused (`reject_legacy_signature_checks`), and every other opcode keeps its legacy
//!    meaning.
//! 3. The shared evaluation loop runs those instructions. A Bonsai check goes to
//!    `BudgetedChecker`, which charges it to the spend's [`CheckBudget`] and requires
//!    `SIGHASH_ALL` before the caller's [`SignatureChecker`] does the cryptography. An
//!    executed `IF` or `NOTIF` must take an empty item or `0x01`
//!    (`reject_non_minimal_if_argument`).
//! 4. The spend is valid only if exactly one item is left, and it is true.

use alloc::vec::Vec;
use core::cell::Cell;

use crate::{
    Opcode,
    interpreter::{self, Flags, Stack},
    num,
    opcode::{self, Bad, Control, Evaluable as _, Operation, PossiblyBad, PushValue},
    script, signature,
};

/// `OP_CHECKBONSAISIG` `(sig pubkey -- bool)`: checks a PQ signature, pushing whether it signed.
///
/// A failure at any of the three PQ checking opcodes names the opcode as
/// [`Bad::Unknown`] holding its byte, since only PQ scripts define it.
///
/// Only PQ scripts define it. Legacy scripts decode it as an unknown opcode, which fails
/// when executed.
pub const OP_CHECKBONSAISIG: u8 = 0xba;
/// `OP_CHECKBONSAISIGVERIFY` `(sig pubkey --)`: [`OP_CHECKBONSAISIG`], then fails unless it
/// signed.
///
/// Only PQ scripts define it; legacy scripts decode it as an unknown opcode.
pub const OP_CHECKBONSAISIGVERIFY: u8 = 0xbb;
/// `OP_CHECKBONSAISIGADD` `(sig n pubkey -- n')`: checks a PQ signature and adds one to `n` when
/// it signed, as Bitcoin's BIP 342 `CHECKSIGADD` does.
///
/// Only PQ scripts define it; legacy scripts decode it as an unknown opcode.
pub const OP_CHECKBONSAISIGADD: u8 = 0xbc;

/// The only hash type a non-empty PQ signature may name, in its last byte.
pub const SIGHASH_ALL: u8 = 0x01;

/// Provisional serialized authorization bound, including every push and the final
/// pushed script. Room for about sixty full signatures, so it also caps a threshold
/// spend at about sixty signers; it is a byte bound, not a final consensus parameter.
pub const MAX_INPUT_BYTES: usize = 512 * 1024;
/// One Bonsai signature and its one-byte signing-mode selector, the largest argument a
/// defined scheme needs.
pub const MAX_PUSH_BYTES: usize = 7_813;
/// Combined primary and alternate stack payload bytes, checked after every opcode.
pub const MAX_STACK_BYTES: usize = 1024 * 1024;
/// Spending scripts retain the existing script-size bound.
pub const MAX_SCRIPT_BYTES: usize = script::Code::MAX_SIZE;

/// Failure before or during PQ script execution.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    /// The serialized input exceeds the harness bound.
    #[error("PQ input exceeds {MAX_INPUT_BYTES} bytes")]
    InputSize,
    /// A declared pushed item exceeds the bound, before allocating its payload.
    #[error("PQ push exceeds {MAX_PUSH_BYTES} bytes")]
    PushSize,
    /// A pushed item is encoded with a longer push than its payload needs.
    #[error("PQ input push is not minimally encoded")]
    PushEncoding,
    /// A push length or payload runs past the end of the input.
    #[error("truncated PQ input push")]
    TruncatedPush,
    /// The input contains an instruction other than a push.
    #[error("PQ input must be push-only")]
    NotPushOnly,
    /// The input has no final pushed redeem script.
    #[error("input has no redeem script")]
    MissingScript,
    /// The signing context exceeds 255 bytes.
    #[error("signing context exceeds 255 bytes")]
    ContextSize,
    /// Existing script parsing or execution rules rejected the spending program.
    #[error("spending script failed: {0}")]
    Script(#[from] script::Error),
}

/// Checks the signatures and absolute locktimes of a PQ spend.
///
/// The PQ evaluator calls this for [`OP_CHECKBONSAISIG`], [`OP_CHECKBONSAISIGVERIFY`] and
/// [`OP_CHECKBONSAISIGADD`], and nothing else: a PQ script has no opcode that reaches the legacy
/// [`interpreter::SignatureChecker`].
pub trait SignatureChecker {
    /// Checks `signature` against `public_key` for a spend of `script_code`.
    ///
    /// A non-empty `signature` ends with its hash type byte. The evaluator has already
    /// decoded that byte strictly and required it to be [`SIGHASH_ALL`], so an implementer
    /// cannot forget the rule: the digest a PQ spend signs does not depend on the hash type,
    /// and any other byte would let a third party edit the signature without invalidating it.
    ///
    /// An empty `signature` is how a key declines to sign: return `Ok(false)` for it, without
    /// cryptography, once the key is known to be well formed. Any `Err` aborts the spend.
    ///
    /// The evaluator charges every non-empty signature to the input's [`CheckBudget`] before
    /// calling this, and aborts the spend with [`interpreter::Error::PqNullFail`] when this
    /// returns false for one.
    fn check_signature(
        &self,
        signature: &[u8],
        public_key: &[u8],
        script_code: &script::Code,
    ) -> Result<bool, interpreter::Error>;

    /// Return true if the lock time argument is more recent than the time the script was
    /// evaluated, as [`interpreter::SignatureChecker::check_lock_time`] does.
    fn check_lock_time(&self, lock_time: i64) -> bool;
}

/// Accepts no signature and no locktime, like its legacy namesake.
impl SignatureChecker for interpreter::NullSignatureChecker {
    fn check_signature(
        &self,
        _: &[u8],
        _: &[u8],
        _: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        Ok(false)
    }

    fn check_lock_time(&self, _: i64) -> bool {
        false
    }
}

/// The signature checks a spend may run: its input's bytes, one signature's worth per check.
///
/// Only checks given a non-empty signature are charged; an empty one runs no cryptography.
/// The input is the whole serialized spending input, including the revealed script, so a
/// spend can raise its budget only by carrying bytes, at the same rate a real signature
/// would. That is what bounds a block's checks by its size, whatever its scripts do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckBudget {
    max_checks: usize,
}

impl CheckBudget {
    /// The budget of an input of `input_bytes`, where each check costs `signature_bytes`.
    pub const fn new(input_bytes: usize, signature_bytes: core::num::NonZeroUsize) -> Self {
        Self {
            max_checks: input_bytes / signature_bytes.get(),
        }
    }

    /// The most checks with a non-empty signature a spend under this budget may run.
    pub const fn max_checks(&self) -> usize {
        self.max_checks
    }
}

/// The caller's [`SignatureChecker`], wrapped with the rules every Bonsai check opcode
/// shares: a non-empty signature is charged to the spend's budget before any cryptography
/// runs, must name `SIGHASH_ALL`, and must then be valid.
struct BudgetedChecker<'a> {
    /// The checker the caller supplied, which does the cryptography and the locktime.
    caller_checker: &'a dyn SignatureChecker,
    /// How many more checks with a non-empty signature this spend may run.
    checks_left: Cell<usize>,
}

impl BudgetedChecker<'_> {
    /// Checks one signature for a Bonsai check opcode, returning whether the key signed.
    ///
    /// An empty `signature` is the key declining to sign: it is free and returns false.
    /// A non-empty one is charged to the budget, must name `SIGHASH_ALL`, and aborts the
    /// spend if it does not verify, so for a non-empty signature the only result is `true`.
    fn charge_and_check(
        &self,
        signature: &[u8],
        public_key: &[u8],
        script_code: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        let Some(&hash_type_byte) = signature.last() else {
            // The caller's checker still sees the declined signature, so a malformed key
            // aborts whether or not it signed.
            return self
                .caller_checker
                .check_signature(signature, public_key, script_code)
                .map(|_| false);
        };
        // Charge first, so a check over budget never reaches the cryptography.
        let checks_left = self
            .checks_left
            .get()
            .checked_sub(1)
            .ok_or(interpreter::Error::PqCheckBudget)?;
        self.checks_left.set(checks_left);
        // After the charge, so a check over budget reports the budget whatever its hash type,
        // and before the caller's checker, so every implementer gets the rule. Decoded
        // strictly first, so a byte that is no hash type at all is reported as that.
        let hash_type = signature::HashType::from_bits(i32::from(hash_type_byte), true)
            .map_err(|e| interpreter::Error::from(signature::Error::from(e)))?;
        if hash_type.raw_bits() != i32::from(SIGHASH_ALL) {
            return Err(interpreter::Error::SigHashNotAll);
        }
        if self
            .caller_checker
            .check_signature(signature, public_key, script_code)?
        {
            Ok(true)
        } else {
            Err(interpreter::Error::PqNullFail)
        }
    }
}

/// What the shared opcodes see: the caller's locktime check, and no signature check at all.
impl interpreter::SignatureChecker for BudgetedChecker<'_> {
    /// Never true. A PQ script has no opcode that reaches it, since the legacy checking
    /// opcodes are refused before evaluation; a path that did would fail rather than run a
    /// check outside the budget.
    fn check_sig(&self, _: &signature::Decoded, _: &[u8], _: &script::Code) -> bool {
        false
    }

    fn check_lock_time(&self, lock_time: i64) -> bool {
        self.caller_checker.check_lock_time(lock_time)
    }
}

/// One of the three signature-checking opcodes only PQ scripts define, `0xba` to `0xbc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BonsaiCheckOpcode {
    /// [`OP_CHECKBONSAISIG`].
    Sig,
    /// [`OP_CHECKBONSAISIGVERIFY`].
    SigVerify,
    /// [`OP_CHECKBONSAISIGADD`].
    SigAdd,
}

impl BonsaiCheckOpcode {
    /// The Bonsai check opcode `byte` encodes, if any. The shared parser decodes these
    /// bytes as unknown opcodes, since no legacy script defines them.
    fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            OP_CHECKBONSAISIG => Some(Self::Sig),
            OP_CHECKBONSAISIGVERIFY => Some(Self::SigVerify),
            OP_CHECKBONSAISIGADD => Some(Self::SigAdd),
            _ => None,
        }
    }

    fn byte(self) -> u8 {
        match self {
            Self::Sig => OP_CHECKBONSAISIG,
            Self::SigVerify => OP_CHECKBONSAISIGVERIFY,
            Self::SigAdd => OP_CHECKBONSAISIGADD,
        }
    }

    /// Pops this opcode's arguments from `stack`, checks the signature with `checker`, and
    /// pushes the result.
    ///
    /// An empty signature is false and runs no cryptography. A non-empty one has to be
    /// valid, as [`BudgetedChecker`] enforces, so `CHECKBONSAISIGADD`'s count is exactly the number of
    /// signatures supplied. Its `n` is a number of at most four bytes, as for any arithmetic.
    fn run_on_stack(
        self,
        checker: &BudgetedChecker<'_>,
        script: &script::Code,
        flags: Flags,
        stack: &mut Stack<Vec<u8>>,
    ) -> Result<(), interpreter::Error> {
        match self {
            // (sig pubkey -- bool) and (sig pubkey --)
            Self::Sig | Self::SigVerify => {
                let public_key = stack.pop()?;
                let signature = stack.pop()?;
                let signed = checker.charge_and_check(&signature, &public_key, script)?;
                if self == Self::Sig {
                    stack.push(if signed { alloc::vec![1] } else { Vec::new() });
                    Ok(())
                } else if signed {
                    Ok(())
                } else {
                    Err(interpreter::Error::Verify)
                }
            }
            // (sig n pubkey -- n')
            Self::SigAdd => {
                stack.check_len(3)?;
                let public_key = stack.pop()?;
                let count = num::parse(&stack.pop()?, flags.contains(Flags::MinimalData), None)?;
                let signature = stack.pop()?;
                let signed = checker.charge_and_check(&signature, &public_key, script)?;
                stack.push(num::serialize(count + i64::from(signed)));
                Ok(())
            }
        }
    }
}

/// An instruction of a PQ script: an opcode with its legacy meaning, or a Bonsai signature
/// check bound to the spend's budgeted checker.
///
/// [`PqInstruction::from_parsed_opcode`] builds one from each opcode the shared parser
/// decodes, and the shared evaluation loop runs it through [`opcode::Evaluable`]. Mapping
/// here leaves the shared loop, opcode tables and legacy decoding untouched: `0xba` to
/// `0xbc` stay unknown opcodes everywhere else.
#[derive(Clone)]
enum PqInstruction<'a> {
    /// An opcode a PQ script shares with legacy scripts, run with its legacy meaning.
    SharedOpcode(PossiblyBad),
    /// A Bonsai signature check, charged to and checked by the spend's checker.
    BonsaiCheck(BonsaiCheckOpcode, &'a BudgetedChecker<'a>),
}

impl<'a> PqInstruction<'a> {
    /// Gives an opcode decoded by the shared parser its meaning in a PQ script.
    ///
    /// The bytes `0xba` to `0xbc`, which the shared parser decodes as unknown opcodes,
    /// become Bonsai checks bound to `checker`. The legacy signature checks are refused.
    /// Every other opcode keeps its legacy meaning; other unknown bytes still fail when
    /// executed.
    fn from_parsed_opcode(
        op: PossiblyBad,
        checker: &'a BudgetedChecker<'a>,
    ) -> Result<Self, script::Error> {
        match op {
            PossiblyBad::Bad(Bad::Unknown(byte)) => match BonsaiCheckOpcode::from_byte(byte) {
                Some(check) => Ok(Self::BonsaiCheck(check, checker)),
                None => Ok(Self::SharedOpcode(op)),
            },
            op => Self::restrict(op),
        }
    }
}

/// Refuses the legacy signature-checking opcodes, which are invalid anywhere in a PQ
/// script, executed or not, and returns every other opcode unchanged.
///
/// A PQ script checks signatures only with the Bonsai check opcodes, so no opcode means one
/// thing in a legacy script and another here, and a PQ coin has no path to an ECDSA check.
fn reject_legacy_signature_checks(op: PossiblyBad) -> Result<PossiblyBad, script::Error> {
    match op {
        PossiblyBad::Good(Opcode::Operation(
            Operation::OP_CHECKSIG | Operation::OP_CHECKSIGVERIFY,
        )) => Err(script::Error::Interpreter(
            Some(op),
            interpreter::Error::PqLegacyCheckSig,
        )),
        PossiblyBad::Good(Opcode::Operation(
            Operation::OP_CHECKMULTISIG | Operation::OP_CHECKMULTISIGVERIFY,
        )) => Err(script::Error::Interpreter(
            Some(op),
            interpreter::Error::PqMultisig,
        )),
        op => Ok(op),
    }
}

/// Fails an executed `IF` or `NOTIF` whose argument is anything but an empty item or
/// `0x01` (Bitcoin's `MINIMALIF`), so a third party cannot swap the spender's branch choice
/// for another value of the same truth.
///
/// An `IF` in a branch that does not execute reads nothing, and a missing argument is the
/// shared evaluator's error to report.
fn reject_non_minimal_if_argument(state: &interpreter::State) -> Result<(), interpreter::Error> {
    if interpreter::should_exec(&state.vexec)
        && state
            .stack
            .rget(0)
            .is_ok_and(|argument| !matches!(argument.as_slice(), [] | [1]))
    {
        return Err(interpreter::Error::PqMinimalIf);
    }
    Ok(())
}

impl From<PqInstruction<'_>> for PossiblyBad {
    fn from(instruction: PqInstruction<'_>) -> Self {
        match instruction {
            PqInstruction::SharedOpcode(op) => op,
            PqInstruction::BonsaiCheck(check, _) => PossiblyBad::Bad(Bad::Unknown(check.byte())),
        }
    }
}

impl opcode::Evaluable for PqInstruction<'_> {
    fn byte_len(&self) -> usize {
        match self {
            Self::SharedOpcode(op) => op.byte_len(),
            Self::BonsaiCheck(..) => 1,
        }
    }

    fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::SharedOpcode(op) => op.to_bytes(),
            Self::BonsaiCheck(check, _) => alloc::vec![check.byte()],
        }
    }

    /// Refuses the legacy signature checks wherever they appear, executed or not, as a
    /// disabled opcode is; see [`reject_legacy_signature_checks`].
    ///
    /// This cannot bind a Bonsai check to a checker, so it leaves those bytes unknown
    /// opcodes, which fail when executed; [`PqInstruction::from_parsed_opcode`] is what
    /// defines them.
    fn restrict(op: PossiblyBad) -> Result<Self, script::Error> {
        reject_legacy_signature_checks(op).map(Self::SharedOpcode)
    }

    fn eval(
        &self,
        flags: Flags,
        script: &script::Code,
        checker: &dyn interpreter::SignatureChecker,
        mut state: interpreter::State,
    ) -> Result<interpreter::State, interpreter::Error> {
        match self {
            Self::SharedOpcode(
                op @ PossiblyBad::Good(Opcode::Control(Control::OP_IF | Control::OP_NOTIF)),
            ) => {
                reject_non_minimal_if_argument(&state)?;
                op.eval(flags, script, checker, state)
            }
            Self::SharedOpcode(op) => op.eval(flags, script, checker, state),
            Self::BonsaiCheck(check, budgeted_checker) => {
                // An operation like any other, counted whether or not its branch executes.
                state.increment_op_count(1)?;
                if interpreter::should_exec(&state.vexec) {
                    check.run_on_stack(budgeted_checker, script, flags, &mut state.stack)?;
                }
                Ok(state)
            }
        }
    }

    fn extract_push_value(&self) -> Result<&PushValue, script::Error> {
        match self {
            Self::SharedOpcode(op) => op.extract_push_value(),
            Self::BonsaiCheck(..) => Err(script::Error::Interpreter(
                Some(self.clone().into()),
                interpreter::Error::BadOpcode,
            )),
        }
    }

    fn sig_op_count(&self, last_opcode: Option<PossiblyBad>) -> u32 {
        match self {
            Self::SharedOpcode(op) => op.sig_op_count(last_opcode),
            Self::BonsaiCheck(..) => 1,
        }
    }
}

/// Counts the signature checks a PQ script can run: every `CHECKBONSAISIG`, `CHECKBONSAISIGVERIFY`
/// and `CHECKBONSAISIGADD`, in every branch.
///
/// Scripts have no loops, and a PQ script has no other checking opcode, so each of these
/// runs at most once and this is an upper bound, not an estimate. The legacy counter reads
/// these bytes as unknown opcodes and counts nothing for them, so it must not be used for a
/// PQ script. Counting stops where parsing does; such a script cannot be spent.
pub fn signature_check_count(program: &script::Code) -> u32 {
    let mut count = 0;
    for instruction in program.parse() {
        match instruction {
            Ok(PossiblyBad::Bad(Bad::Unknown(byte)))
                if BonsaiCheckOpcode::from_byte(byte).is_some() =>
            {
                count += 1
            }
            Ok(_) | Err(opcode::Error::Disabled(_)) => {}
            Err(opcode::Error::Read { .. } | opcode::Error::PushSize(_)) => break,
        }
    }
    count
}

// Large pushes borrow their payload; small integer opcodes store one decoded byte.
// Preliminary scanning never allocates an argument stack or copies pushed payloads.
enum PushedValue<'a> {
    Bytes(&'a [u8]),
    Small(u8),
}

impl PushedValue<'_> {
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Bytes(bytes) => bytes,
            Self::Small(value) => core::slice::from_ref(value),
        }
    }
}

fn read_push(mut bytes: &[u8], limit: usize) -> Result<(PushedValue<'_>, &[u8]), Error> {
    let (&opcode, rest) = bytes.split_first().ok_or(Error::TruncatedPush)?;
    bytes = rest;
    let value = match opcode {
        0x00 => PushedValue::Bytes(&[]),
        0x4f => PushedValue::Small(0x81),
        0x51..=0x60 => PushedValue::Small(opcode - 0x50),
        0x01..=0x4e => {
            let length = match opcode {
                0x01..=0x4b => usize::from(opcode),
                _ => {
                    let width = match opcode {
                        0x4c => 1,
                        0x4d => 2,
                        _ => 4,
                    };
                    let (prefix, rest) =
                        bytes.split_at_checked(width).ok_or(Error::TruncatedPush)?;
                    bytes = rest;
                    let mut encoded = [0; 4];
                    encoded[..width].copy_from_slice(prefix);
                    usize::try_from(u32::from_le_bytes(encoded)).map_err(|_| Error::PushSize)?
                }
            };
            if length > limit {
                return Err(Error::PushSize);
            }
            let (value, rest) = bytes.split_at_checked(length).ok_or(Error::TruncatedPush)?;
            bytes = rest;
            if !is_minimal_push(opcode, value) {
                return Err(Error::PushEncoding);
            }
            PushedValue::Bytes(value)
        }
        _ => return Err(Error::NotPushOnly),
    };
    Ok((value, bytes))
}

/// Whether this payload has no shorter encoding, mirroring `LargeValue::is_minimal_push`
/// and the legacy `MinimalData` rule: a wider length prefix than the payload needs, or a
/// one-byte payload that `OP_1NEGATE` or `OP_1`..`OP_16` would have pushed, is not minimal.
fn is_minimal_push(opcode: u8, value: &[u8]) -> bool {
    match opcode {
        0x4c => 0x4c <= value.len(),
        0x4d => 0x100 <= value.len(),
        0x4e => 0x10000 <= value.len(),
        // A direct push. Note that a single zero byte is minimal: `OP_0` pushes no bytes.
        _ => match value {
            [byte] => *byte != 0x81 && (*byte < 1 || 16 < *byte),
            _ => true,
        },
    }
}

/// Reads the spending input's pushes onto a fresh stack, bottom first, the stack the script
/// starts from.
///
/// The input must be push-only, each push in its shortest encoding and at most
/// [`MAX_PUSH_BYTES`], and it may push at most the shared stack-depth limit of items.
fn parse_input_stack(mut bytes: &[u8]) -> Result<Stack<Vec<u8>>, Error> {
    if bytes.len() > MAX_INPUT_BYTES {
        return Err(Error::InputSize);
    }
    let mut stack = Stack::new();
    while !bytes.is_empty() {
        let (value, rest) = read_push(bytes, MAX_PUSH_BYTES)?;
        bytes = rest;
        if stack.len() == interpreter::MAX_STACK_DEPTH {
            return Err(
                script::Error::Interpreter(None, interpreter::Error::StackSize(None)).into(),
            );
        }
        stack.push(value.as_bytes().to_vec());
    }
    Ok(stack)
}

/// A nonexecuting, allocation-free scan of push-only input and its final item.
///
/// This is preliminary parsing, not authorization or legacy validation. The full
/// input is bounded by [`MAX_INPUT_BYTES`]; payload lengths must fit that input.
/// No PQ argument-size or stack-depth rules are selected until the caller has
/// matched the final item against the output's commitment.
pub struct SpendingInput<'a> {
    arguments: &'a [u8],
    redeem_script: PushedValue<'a>,
    pushes: usize,
    len: usize,
}

impl<'a> SpendingInput<'a> {
    /// Locates the final pushed value without executing any input instructions.
    pub fn scan(input: &'a [u8]) -> Result<Self, Error> {
        if input.len() > MAX_INPUT_BYTES {
            return Err(Error::InputSize);
        }
        let mut remaining = input;
        let mut last = None;
        let mut pushes = 0;
        while !remaining.is_empty() {
            let arguments = &input[..input.len() - remaining.len()];
            let (value, rest) = read_push(remaining, MAX_INPUT_BYTES)?;
            remaining = rest;
            last = Some((arguments, value));
            pushes += 1;
        }
        let (arguments, redeem_script) = last.ok_or(Error::MissingScript)?;
        Ok(Self {
            arguments,
            redeem_script,
            pushes,
            len: input.len(),
        })
    }

    /// The whole serialized input's length, revealed script included: what a
    /// [`CheckBudget`] for this spend is made from.
    pub fn input_bytes(&self) -> usize {
        self.len
    }

    /// Returns the final pushed item, the script the output commits to.
    pub fn redeem_script(&self) -> &[u8] {
        self.redeem_script.as_bytes()
    }

    /// Returns the original argument bytes after checking PQ envelope bounds.
    ///
    /// Call only after authenticating the redeem script and selecting PQ. The
    /// final script counts towards both input size and stack depth. The returned
    /// arguments still require the PQ evaluator's per-item and execution checks.
    pub fn pq_arguments(&self) -> Result<&'a [u8], Error> {
        if self.redeem_script().len() > MAX_SCRIPT_BYTES {
            return Err(script::Error::ScriptSize(Some(self.redeem_script().len())).into());
        }
        if self.pushes > interpreter::MAX_STACK_DEPTH {
            return Err(
                script::Error::Interpreter(None, interpreter::Error::StackSize(None)).into(),
            );
        }
        Ok(self.arguments)
    }
}

/// Parses bounded serialized arguments, then executes the authenticated program.
///
/// The caller selects the verifier; no script bytes can select or downgrade it.
/// This executes the supplied program directly, without an outer P2SH evaluation.
/// A false final stack item returns `Ok(false)`; parsing/encoding errors, failed VERIFY
/// operations, a failed non-empty signature and a check over `budget` abort. Unlike the
/// legacy evaluator, a final stack holding anything other than exactly one item aborts, so
/// leftover or prepended arguments are rejected rather than ignored. Non-minimal pushes in
/// the input abort before execution. Absolute locktimes use the caller's checker. No
/// relay-policy flags are added.
///
/// `budget` should come from the whole serialized input, which `input` here (the arguments
/// alone) is not; see [`SpendingInput::input_bytes`].
pub fn eval_script(
    input: &[u8],
    program: &script::Code,
    checker: &dyn SignatureChecker,
    budget: CheckBudget,
) -> Result<bool, Error> {
    // Bound both byte streams before allocating argument values or executing anything.
    if input.len() > MAX_INPUT_BYTES {
        return Err(Error::InputSize);
    }
    if program.0.len() > script::Code::MAX_SIZE {
        return Err(script::Error::ScriptSize(Some(program.0.len())).into());
    }
    let budgeted_checker = BudgetedChecker {
        caller_checker: checker,
        checks_left: Cell::new(budget.max_checks()),
    };
    // The shared parser decodes each opcode, and the PQ meaning is given to it just before
    // the shared loop runs it, so every opcode is mapped, in executed branches or not.
    let pq_instructions = program.parse().map(|parsed| {
        parsed
            .map_err(script::Error::Opcode)
            .and_then(|op| PqInstruction::from_parsed_opcode(op, &budgeted_checker))
    });
    let stack = script::iter::eval(
        pq_instructions,
        // Locktimes have to mean what they say, and numbers and the script's own pushes
        // have one encoding each. Every other legacy flag is either specific to ECDSA or
        // multisig, relay policy, or a rule this evaluator already applies unconditionally.
        Flags::CHECKLOCKTIMEVERIFY | Flags::MinimalData,
        program,
        parse_input_stack(input)?,
        &budgeted_checker,
        script::iter::AdditionalStackByteLimit::Limited(MAX_STACK_BYTES),
    )?;
    // Exactly one item, so neither an extra argument nor an unconsumed result can be
    // ignored. The legacy evaluator applies this only as the optional `CleanStack` policy.
    if stack.len() != 1 {
        return Err(script::Error::CleanStack.into());
    }
    Ok(stack
        .last()
        .is_ok_and(|item| interpreter::cast_to_bool(item)))
}

#[cfg(test)]
mod check_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::NullSignatureChecker;

    /// No check with a non-empty signature may run.
    const NO_CHECKS: CheckBudget = CheckBudget::new(0, core::num::NonZeroUsize::MIN);

    /// The shortest encoding of a `length`-byte payload, as the PQ rules require.
    fn push(length: usize) -> Vec<u8> {
        let mut input = if length < 0x4c {
            vec![length as u8]
        } else if length < 0x100 {
            vec![0x4c, length as u8]
        } else if length < 0x10000 {
            let mut bytes = vec![0x4d];
            bytes.extend_from_slice(&(length as u16).to_le_bytes());
            bytes
        } else {
            let mut bytes = vec![0x4e];
            bytes.extend_from_slice(&(length as u32).to_le_bytes());
            bytes
        };
        let prefix = input.len();
        input.resize(prefix + length, 1);
        input
    }

    /// The number of items an ordinary legacy run of this program would leave behind.
    fn final_items(input: &[u8], program: &script::Code) -> Option<usize> {
        script::iter::eval(
            program
                .parse()
                .map(|instruction| instruction.map_err(script::Error::Opcode)),
            Flags::CHECKLOCKTIMEVERIFY,
            program,
            parse_input_stack(input).ok()?,
            &NullSignatureChecker(),
            script::iter::AdditionalStackByteLimit::None,
        )
        .ok()
        .map(|stack| stack.len())
    }

    #[test]
    fn preliminary_scan_borrows_payloads_and_decodes_small_pushes() {
        let mut input = push(MAX_PUSH_BYTES);
        let prefix = input.len();
        input.extend_from_slice(&[0x02, 0x51, 0x75]);
        let scanned = SpendingInput::scan(&input).unwrap();
        assert!(core::ptr::eq(
            scanned.redeem_script().as_ptr(),
            input[prefix + 1..].as_ptr()
        ));
        assert_eq!(scanned.pq_arguments().unwrap(), &input[..prefix]);
        for (opcode, expected) in [
            (0x00, &[][..]),
            (0x4f, &[0x81][..]),
            (0x51, &[1][..]),
            (0x60, &[16][..]),
        ] {
            let bytes = [opcode];
            assert_eq!(
                SpendingInput::scan(&bytes).unwrap().redeem_script(),
                expected
            );
        }
        let over_argument_limit = push(MAX_PUSH_BYTES + 1);
        assert!(SpendingInput::scan(&over_argument_limit).is_ok());
        assert!(matches!(
            SpendingInput::scan(&[0x4e, 255, 255, 255, 255]),
            Err(Error::PushSize)
        ));
    }

    #[test]
    fn serialized_push_bounds_and_truncation() {
        let drop_then_true = script::Code(vec![0x75, 0x51]);
        let check =
            |input: &[u8]| eval_script(input, &drop_then_true, &NullSignatureChecker(), NO_CHECKS);
        assert_eq!(check(&push(MAX_PUSH_BYTES)), Ok(true));
        assert_eq!(check(&push(MAX_PUSH_BYTES + 1)), Err(Error::PushSize));
        assert_eq!(check(&[0x4e, 255, 255, 255, 255]), Err(Error::PushSize));
        for input in [&[0x4d][..], &[0x4d, 1], &[0x4d, 1, 0]] {
            assert_eq!(check(input), Err(Error::TruncatedPush));
        }
        assert_eq!(check(&vec![0; MAX_INPUT_BYTES + 1]), Err(Error::InputSize));
        assert_eq!(check(&[0x76]), Err(Error::NotPushOnly));
    }

    #[test]
    fn longer_than_necessary_push_encodings_are_rejected() {
        let drop_then_true = script::Code(vec![0x75, 0x51]);
        let check =
            |input: &[u8]| eval_script(input, &drop_then_true, &NullSignatureChecker(), NO_CHECKS);
        // The same single payload byte, encoded four ways. Only the direct push is minimal.
        assert_eq!(check(&[0x01, 0x20]), Ok(true));
        for wider in [
            vec![0x4c, 1, 0x20],
            vec![0x4d, 1, 0, 0x20],
            vec![0x4e, 1, 0, 0, 0, 0x20],
        ] {
            assert_eq!(check(&wider), Err(Error::PushEncoding));
            assert_eq!(
                SpendingInput::scan(&wider).map(|_| ()),
                Err(Error::PushEncoding),
                "a non-minimal push must not even reach commitment authentication"
            );
        }
        // A one-byte payload that a small-integer opcode would have pushed.
        for value in [0x01, 0x10, 0x81] {
            assert_eq!(check(&[0x01, value]), Err(Error::PushEncoding));
        }
        // A single zero byte is minimal: OP_0 pushes an empty item, not a zero byte.
        assert_eq!(check(&[0x01, 0x00]), Ok(true));
        // Boundaries: each wider prefix becomes minimal exactly at its own length.
        assert_eq!(check(&push(0x4b)), Ok(true));
        assert_eq!(check(&push(0x4c)), Ok(true));
        assert_eq!(check(&push(0xff)), Ok(true));
        assert_eq!(check(&push(0x100)), Ok(true));
        let mut barely_short = vec![0x4c, 0x4b];
        barely_short.resize(2 + 0x4b, 1);
        assert_eq!(check(&barely_short), Err(Error::PushEncoding));
        let mut two_byte_prefix = vec![0x4d, 0xff, 0x00];
        two_byte_prefix.resize(3 + 0xff, 1);
        assert_eq!(check(&two_byte_prefix), Err(Error::PushEncoding));
    }

    #[test]
    fn extra_and_leftover_stack_items_are_rejected() {
        let true_script = script::Code(vec![0x51]);
        let check = |input: &[u8], program: &script::Code| {
            eval_script(input, program, &NullSignatureChecker(), NO_CHECKS)
        };
        let clean_stack = Err(Error::Script(script::Error::CleanStack));
        assert_eq!(check(&[], &true_script), Ok(true));
        // An argument the program never consumes, which the legacy evaluator would ignore.
        assert_eq!(check(&[0x51], &true_script), clean_stack);
        assert_eq!(check(&[0x00], &true_script), clean_stack);
        // Prepending a junk push to someone else's otherwise valid input.
        assert_eq!(check(&[0x51], &script::Code(vec![])), Ok(true));
        assert_eq!(check(&[0x51, 0x51], &script::Code(vec![])), clean_stack);
        // An empty final stack is rejected, where the legacy evaluator returns false.
        assert_eq!(check(&[], &script::Code(vec![])), clean_stack);
        assert_eq!(check(&[0x51], &script::Code(vec![0x75])), clean_stack);
        // A result left beside a consumed argument.
        assert_eq!(check(&[0x51, 0x51], &script::Code(vec![0x75])), Ok(true));
    }

    #[test]
    fn ordinary_programs_keep_legacy_results_and_errors() {
        let mut programs = vec![
            vec![],
            vec![0],
            vec![0x51],
            vec![0x75],    // DROP can underflow or expose a different final value.
            vec![0, 0x69], // A false VERIFY aborts.
            vec![0x51, 0x63, 0x51], // An unclosed conditional aborts.
            vec![0, 0x63, 0, 0x67, 0x51, 0x68], // ELSE selects the true branch.
            vec![0, 0x63, 0x7e, 0x68, 0x51], // Disabled opcodes abort even in inactive branches.
            vec![0x4d, 2, 0, 1], // Truncated program push.
            push(521),     // Larger PQ arguments do not relax pushes inside the program.
        ];
        for count in [201, 202] {
            let mut program = vec![0x61; count]; // NOP at either side of the operation limit.
            program.push(0x51);
            programs.push(program);
        }
        for program in programs {
            for input in [vec![], vec![0], vec![0x51], vec![0, 0x51], push(520)] {
                let legacy = script::Raw::from_raw_parts(input.clone(), program.clone())
                    .eval(Flags::CHECKLOCKTIMEVERIFY, &NullSignatureChecker())
                    .map_err(|(_, error)| Error::Script(error));
                // Identical results and errors, except that the PQ rules additionally
                // require a single final item where the legacy evaluator ignores the rest.
                let expected = match final_items(&input, &script::Code(program.clone())) {
                    Some(1) => legacy,
                    Some(_) => Err(Error::Script(script::Error::CleanStack)),
                    None => legacy,
                };
                assert_eq!(
                    eval_script(
                        &input,
                        &script::Code(program.clone()),
                        &NullSignatureChecker(),
                        NO_CHECKS,
                    ),
                    expected,
                    "input {input:?}, program {program:?}",
                );
            }
        }
    }

    #[test]
    fn shared_signature_operation_budget_stops_before_the_extra_check() {
        struct CountingChecker(core::cell::Cell<usize>);
        impl SignatureChecker for CountingChecker {
            fn check_signature(
                &self,
                _: &[u8],
                _: &[u8],
                _: &script::Code,
            ) -> Result<bool, interpreter::Error> {
                self.0.set(self.0.get() + 1);
                Ok(true)
            }
            fn check_lock_time(&self, _: i64) -> bool {
                unreachable!()
            }
        }
        for count in [201, 202] {
            let checker = CountingChecker(core::cell::Cell::new(0));
            let code = script::Code([0, 0, OP_CHECKBONSAISIG].repeat(count));
            let result = eval_script(&[], &code, &checker, NO_CHECKS);
            if count == 201 {
                // Each check leaves its own result behind, which the clean-stack rule
                // rejects only after the budget has allowed exactly 201 operations.
                assert_eq!(result, Err(Error::Script(script::Error::CleanStack)));
            } else {
                assert!(matches!(
                    result,
                    Err(Error::Script(script::Error::Interpreter(
                        _,
                        interpreter::Error::OpCount
                    )))
                ));
            }
            assert_eq!(checker.0.get(), 201);
        }
    }

    #[test]
    fn complete_serialized_input_fits_at_the_byte_boundary() {
        let mut input = Vec::new();
        // Reserve a final empty redeem-script push, independently of argument size.
        while input.len() + MAX_PUSH_BYTES + 10 < MAX_INPUT_BYTES {
            input.extend(push(MAX_PUSH_BYTES));
        }
        // One filler push, then the one-byte empty push that ends the input exactly.
        input.extend(push(MAX_INPUT_BYTES - input.len() - 1 - 3));
        input.extend(push(0));
        assert_eq!(input.len(), MAX_INPUT_BYTES);
        let scanned = SpendingInput::scan(&input).unwrap();
        assert!(scanned.pq_arguments().is_ok());
        // Drop down to a single item, since every pushed argument stays on the stack.
        let program = script::Code(vec![0x75; scanned.pushes - 1]);
        assert_eq!(
            eval_script(&input, &program, &NullSignatureChecker(), NO_CHECKS),
            Ok(true)
        );
        input.push(0);
        assert!(matches!(SpendingInput::scan(&input), Err(Error::InputSize)));
        assert_eq!(
            eval_script(&input, &program, &NullSignatureChecker(), NO_CHECKS),
            Err(Error::InputSize)
        );
    }

    #[test]
    fn additional_stack_byte_limit_counts_main_and_alternate_payloads() {
        let input = push(MAX_PUSH_BYTES);
        let copies = MAX_STACK_BYTES / MAX_PUSH_BYTES;
        // DUP twice, then 3DUP up to the byte bound, so the copies fit in the
        // 201-operation limit.
        let triples = (copies - 3) / 3;
        let items = 3 + 3 * triples;
        let mut duplicates = vec![0x76, 0x76];
        duplicates.extend(vec![0x6f; triples]);
        let mut program = duplicates.clone();
        // 2DROP, then DROP if needed, back down to a single item.
        program.extend(vec![0x6d; (items - 1) / 2]);
        program.extend(vec![0x75; (items - 1) % 2]);
        assert_eq!(
            eval_script(
                &input,
                &script::Code(program),
                &NullSignatureChecker(),
                NO_CHECKS
            ),
            Ok(true)
        );
        let mut program = duplicates;
        program.push(0x6b); // TOALTSTACK must not free the payload budget.
        program.extend_from_slice(&[0x6f, 0x6a]); // 3DUP crosses the bound before RETURN.
        assert!(matches!(
            eval_script(
                &input,
                &script::Code(program),
                &NullSignatureChecker(),
                NO_CHECKS
            ),
            Err(Error::Script(script::Error::Interpreter(
                Some(_),
                interpreter::Error::StackBytes
            )))
        ));
        assert!(
            eval_script(
                &vec![0; 1001],
                &script::Code(vec![0x51]),
                &NullSignatureChecker(),
                NO_CHECKS,
            )
            .is_err()
        );
    }

    #[test]
    fn a_third_party_cannot_respell_an_if_argument_or_a_number() {
        let error = |input: &[u8], program: &[u8]| match eval_script(
            input,
            &script::Code(program.to_vec()),
            &NullSignatureChecker(),
            NO_CHECKS,
        ) {
            Err(Error::Script(script::Error::Interpreter(_, error))) => Some(error),
            _ => None,
        };
        // IF 1 ELSE 1 ENDIF: both branches pass, so under legacy rules any argument does,
        // and a third party could respell the spender's choice without invalidating it.
        for opcode in [0x63, 0x64] {
            let program = [opcode, 0x51, 0x67, 0x51, 0x68];
            for canonical in [&[0x00][..], &[0x51]] {
                let run = eval_script(
                    canonical,
                    &script::Code(program.to_vec()),
                    &NullSignatureChecker(),
                    NO_CHECKS,
                );
                assert_eq!(run, Ok(true));
            }
            for respelled in [
                &[0x52][..],
                &[0x60],
                &[0x4f],
                &[0x01, 0x00],
                &[0x01, 0x80],
                &[0x02, 0x01, 0x00],
            ] {
                assert_eq!(
                    error(respelled, &program),
                    Some(interpreter::Error::PqMinimalIf),
                    "{opcode:#x} with {respelled:?}"
                );
            }
        }
        // An IF that does not execute reads nothing, so its would-be argument is not judged.
        assert_eq!(
            eval_script(
                &[],
                &script::Code(vec![0x00, 0x63, 0x52, 0x63, 0x68, 0x68, 0x51]),
                &NullSignatureChecker(),
                NO_CHECKS
            ),
            Ok(true)
        );
        // A number from the input has one spelling: 1 is OP_1, not 0x01 0x00.
        let one_equals = [0x51, 0x9c];
        assert_eq!(
            eval_script(
                &[0x51],
                &script::Code(one_equals.to_vec()),
                &NullSignatureChecker(),
                NO_CHECKS
            ),
            Ok(true)
        );
        assert!(matches!(
            error(&[0x02, 0x01, 0x00], &one_equals),
            Some(interpreter::Error::Num(_))
        ));
        // And the committed script spells its own pushes the shortest way.
        assert_eq!(
            error(&[], &[0x4c, 0x01, 0x20, 0x75, 0x51]),
            Some(interpreter::Error::MinimalData)
        );
    }
}
