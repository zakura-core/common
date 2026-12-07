//! Evaluation of the scripts that spend post-quantum (PQ) transparent outputs.
//!
//! The caller authenticates the script against the output's commitment and supplies the
//! verifier. This module only runs the script. Legacy parsers and evaluators keep their
//! existing limits.
//!
//! Only the push-only input may hold larger items, up to [`MAX_ARGUMENT_BYTES`] each, so that it
//! can carry PQ signatures. The script itself keeps the existing opcode parser, size limit and
//! shared execution loop.
//!
//! ## The PQ script language
//!
//! A PQ script may contain only the opcodes of a closed table: pushes, the four branch
//! opcodes, fifteen shared operations with their legacy meaning, `CHECKLOCKTIMEVERIFY`
//! and the three PQ checks (see `defines` for the table). Any other byte in opcode position
//! makes the script invalid wherever it appears, in a branch that executes or in one that
//! does not. The bytes a push carries are data, not opcodes.
//!
//! Zcash changes consensus rules by network upgrade, so an opcode that does nothing today
//! has no value as a soft-fork hook. An opcode that is valid today, executed or skipped,
//! fixes its meaning for every script already committed to; an opcode that invalidates a
//! script wherever it appears can gain a meaning in a later upgrade without changing what
//! any existing coin's script does. The table therefore leaves out every no-op, every
//! reserved and unknown byte, `RETURN`, the alternate stack, every copy opcode except `DUP`,
//! every hash except `SHA256`, the comparisons that would let a third party respell a
//! threshold, and the legacy signature checks.
//!
//! The PQ checks are the only opcodes no legacy script defines: [`OP_CHECKPQSIG`],
//! [`OP_CHECKPQSIGVERIFY`] and [`OP_CHECKPQSIGADD`]. Their bytes are unknown opcodes to the
//! legacy evaluator, which fails a script that executes one. No opcode means one thing in a
//! legacy script and another here.
//!
//! These rules depend on the script alone, so [`check_language`] applies them before any of
//! it runs:
//!
//! - every byte in opcode position is in the table;
//! - every push uses its shortest encoding and carries at most 520 bytes, executed or not;
//! - every `IF` or `NOTIF` has exactly one matching `ENDIF` and at most one `ELSE`.
//!
//! No spend can satisfy a script that breaks one of them, so a wallet checks a script with
//! [`check_language`] before it commits to it.
//!
//! ## Bounded work outside the signature checks
//!
//! An argument may hold [`MAX_ARGUMENT_BYTES`], fifteen times the 520 bytes a legacy item may
//! hold. Only the input supplies an item longer than [`MAX_COPY_BYTES`]; no opcode in the
//! table makes one:
//!
//! - every push in the script carries at most 520 bytes, executed or not;
//! - `DUP`, the only opcode that copies an item, fails on an item longer than
//!   [`MAX_COPY_BYTES`];
//! - `SWAP` moves an item and `DROP` removes one, at any size, so neither adds bytes;
//! - every other opcode that pushes an item pushes at most 32 bytes: a hash, a number of at
//!   most 5 bytes or a truth value;
//! - the table has no alternate stack, so no item leaves the stack and comes back.
//!
//! So a script holds one copy of each larger argument. `SHA256` and `EQUAL` remove the items
//! they read, so each hashes or compares that argument at most once. `SIZE` leaves its
//! operand on the stack and pushes only its length, and `CHECKLOCKTIMEVERIFY` refuses an
//! operand longer than 5 bytes. Every other item a script hashes or copies is at most 520
//! bytes, as in a legacy script.
//!
//! ## Canonical spends
//!
//! Unlike the legacy evaluator, this one requires a canonical input, because ZIP 248 leaves
//! the serialized input out of the transaction identifier and a third party could otherwise
//! edit someone else's spend and keep it valid:
//!
//! - every item the input pushes, and every push in the script, uses its shortest encoding;
//! - every item read as a number is minimally encoded, so `1` has one spelling;
//! - `IF` and `NOTIF` take only an empty item or `0x01`, so a true `OP_1` cannot become
//!   `OP_2`, nor a false `OP_0` a pushed `0x00` or `0x80` (Bitcoin's `MINIMALIF`);
//! - execution ends with exactly one item on the stack, and the spend succeeds only if that
//!   item is exactly `0x01`, so a true argument left as the result cannot be respelled.
//!
//! An item a script reads only for its truth through `VERIFY` is not constrained; a script
//! that takes such an item from its input accepts every value of the same truth.
//!
//! The signature checks a spend may run are bounded by its size. A legacy script can check
//! one signature many times, by copying it or through the key trials of `CHECKMULTISIG`,
//! so the number of checks a block demands is not bounded by how many signatures fit in it.
//! Here:
//!
//! - `CHECKPQSIGADD` (Bitcoin's BIP 342 `CHECKSIGADD`) is the threshold primitive. A k-of-n
//!   gives every key its own slot, and each slot holds a signature or an empty item, so it
//!   runs exactly k checks for k signatures.
//! - A non-empty signature that fails makes the spend invalid; only an empty one is false.
//! - Every check run with a non-empty signature costs [`CheckBudget`]'s per-check bytes, one
//!   signature's worth, and a spend whose checks cost more than its input is invalid. An
//!   honest check is paid for by its own signature. A script cannot copy a signature, which
//!   is longer than [`MAX_COPY_BYTES`], and any other bytes that pay for a second check of
//!   one signature cost as much as a signature. So a block can never demand more checks
//!   than its size divided by the signature size, however its scripts are written.
//! - No input runs more than [`MAX_INPUT_CHECKS`] such checks, however large it is. Legacy
//!   consensus caps a `CHECKMULTISIG` threshold at twenty keys; a PQ script has no such
//!   opcode, so the cap is on the input. It also bounds how many checks one input runs in
//!   sequence, and so how much of a block's verification it can keep from running in
//!   parallel.
//!
//! ## How a spend runs
//!
//! The caller first finds the script with [`SpendingInput::scan`] and checks it against the
//! output's commitment. [`eval_script`] then runs it on the shared legacy interpreter, with
//! the PQ rules added around it:
//!
//! 1. [`check_language`] checks the script against the PQ script language, before anything
//!    runs.
//! 2. `parse_input_stack` reads the input's pushes onto the starting stack, refusing
//!    anything that is not a push in its shortest encoding.
//! 3. The shared parser decodes each opcode of the script, and
//!    `PqInstruction::from_parsed_opcode` gives it its PQ meaning: the unknown bytes `0xba`
//!    to `0xbc` become PQ checks (`PqCheckOpcode`), and every other opcode keeps its legacy
//!    meaning.
//! 4. The shared evaluation loop runs those instructions. A PQ check goes to
//!    `BudgetedChecker`, which charges it to the spend's [`CheckBudget`] and requires
//!    `SIGHASH_ALL` before the caller's [`SignatureChecker`] does the cryptography. An
//!    executed `IF` or `NOTIF` must take an empty item or `0x01`
//!    (`reject_non_minimal_if_argument`), and an executed `DUP` must copy at most
//!    [`MAX_COPY_BYTES`] (`reject_large_copy`).
//! 5. The spend is valid only if exactly one item is left, and it is exactly `0x01`.

use alloc::vec::Vec;
use core::cell::Cell;

use crate::{
    Opcode,
    interpreter::{self, Flags, Stack},
    num,
    opcode::{self, Bad, Control, Operation, PossiblyBad},
    script, signature,
};

/// `OP_CHECKPQSIG` `(sig pubkey -- bool)`: checks a PQ signature, pushing whether it signed.
///
/// A failure at any of the three PQ checking opcodes names the opcode as
/// [`Bad::Unknown`] holding its byte, since only PQ scripts define it.
///
/// Only PQ scripts define it. Legacy scripts decode it as an unknown opcode, which fails
/// when executed.
pub const OP_CHECKPQSIG: u8 = 0xba;
/// `OP_CHECKPQSIGVERIFY` `(sig pubkey --)`: [`OP_CHECKPQSIG`], then fails unless it
/// signed.
///
/// Only PQ scripts define it; legacy scripts decode it as an unknown opcode.
pub const OP_CHECKPQSIGVERIFY: u8 = 0xbb;
/// `OP_CHECKPQSIGADD` `(sig n pubkey -- n')`: checks a PQ signature and adds one to `n` when
/// it signed, as Bitcoin's BIP 342 `CHECKSIGADD` does.
///
/// Only PQ scripts define it; legacy scripts decode it as an unknown opcode.
pub const OP_CHECKPQSIGADD: u8 = 0xbc;

/// The only hash type a non-empty PQ signature may name, in its last byte.
pub const SIGHASH_ALL: u8 = 0x01;

/// The largest input script, including all arguments and the final pushed body.
/// It fits twenty Bonsai signature pushes and a maximum-size body, or twenty-two
/// pushes with a smaller body. [`MAX_INPUT_CHECKS`] still limits checks to twenty.
pub const MAX_INPUT_SCRIPT_BYTES: usize = 170 * 1024;
/// One Bonsai signature and its hash type byte, the largest argument an input script may push.
pub const MAX_ARGUMENT_BYTES: usize = 7_813;
/// The largest item `DUP` may copy in a PQ script: 520 bytes, the largest item a legacy script
/// may push.
///
/// `DUP` is the only opcode in the PQ script language that copies an item. So a script holds
/// one copy of each argument longer than this, and hashes or compares that argument at most
/// once. Per byte of input, a script then hashes no more than a legacy script with 520-byte
/// items can.
pub const MAX_COPY_BYTES: usize = 520;
const _: () = assert!(MAX_COPY_BYTES == opcode::push_value::LargeValue::MAX_SIZE);
/// Combined primary and alternate stack payload bytes, checked after every opcode.
///
/// No script in the current PQ script language reaches this bound, because `DUP` copies at
/// most [`MAX_COPY_BYTES`]. The bound still holds for any opcode a later upgrade adds.
pub const MAX_STACK_BYTES: usize = 1024 * 1024;
/// The largest body, the script an output commits to. It keeps the existing script-size
/// bound.
pub const MAX_BODY_BYTES: usize = script::Code::MAX_SIZE;
/// The most checks with a non-empty signature one input may run, whatever its size.
pub const MAX_INPUT_CHECKS: usize = 20;

/// Failure before or during PQ script execution.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    /// The input script exceeds [`MAX_INPUT_SCRIPT_BYTES`].
    #[error("PQ input exceeds {MAX_INPUT_SCRIPT_BYTES} bytes")]
    InputSize,
    /// A declared pushed item exceeds the bound, before allocating its payload.
    #[error("PQ push exceeds {MAX_ARGUMENT_BYTES} bytes")]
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
    /// The input script pushes nothing, so it has no body.
    #[error("PQ input script has no push")]
    MissingBody,
    /// The script holds, in opcode position, a byte that the PQ script language does not
    /// define. The script is invalid whether or not that byte would execute.
    #[error("opcode {0:#04x} is not defined in PQ scripts")]
    UndefinedOpcode(u8),
    /// Existing script parsing or execution rules rejected the spending program.
    #[error("spending script failed: {0}")]
    Script(#[from] script::Error),
}

/// Checks the signatures and absolute locktimes of a PQ spend.
///
/// The PQ evaluator calls [`SignatureChecker::check_signature`] for [`OP_CHECKPQSIG`],
/// [`OP_CHECKPQSIGVERIFY`] and [`OP_CHECKPQSIGADD`] only, and
/// [`SignatureChecker::check_lock_time`] for `CHECKLOCKTIMEVERIFY`. No PQ opcode reaches the
/// legacy [`interpreter::SignatureChecker`]'s signature check.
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

    /// Returns whether the spending transaction satisfies a `CHECKLOCKTIMEVERIFY` argument of
    /// `lock_time`: the transaction's lock time is of the same kind (height or time) and at
    /// least `lock_time`, and the input is not final. This is the rule the legacy
    /// `CallbackTransactionSignatureChecker` applies.
    fn check_lock_time(&self, lock_time: i64) -> bool;
}

/// Accepts no signature and no locktime, like its legacy namesake. Test-only, because it
/// skips the key check the trait requires.
#[cfg(test)]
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

/// The signature checks a spend may run: one per signature's worth of its input script, and
/// never more than [`MAX_INPUT_CHECKS`].
///
/// Only checks given a non-empty signature are charged; an empty one runs no cryptography.
/// The bytes counted are the whole input script, arguments and body, without its length
/// prefix, so a spend can raise its budget only by carrying bytes, at the same rate a real
/// signature would. That is what bounds a block's checks by its size, whatever its scripts do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckBudget {
    max_checks: usize,
}

impl CheckBudget {
    /// The budget of an input script of `input_bytes`, where each check costs
    /// `signature_bytes`, capped at [`MAX_INPUT_CHECKS`].
    pub const fn new(input_bytes: usize, signature_bytes: core::num::NonZeroUsize) -> Self {
        let by_size = input_bytes / signature_bytes.get();
        Self {
            max_checks: if by_size < MAX_INPUT_CHECKS {
                by_size
            } else {
                MAX_INPUT_CHECKS
            },
        }
    }

    /// The most checks with a non-empty signature a spend under this budget may run.
    pub const fn max_checks(&self) -> usize {
        self.max_checks
    }
}

/// The caller's [`SignatureChecker`], wrapped with the rules every PQ check opcode
/// shares: a non-empty signature is charged to the spend's budget before any cryptography
/// runs, must name `SIGHASH_ALL`, and must then be valid.
struct BudgetedChecker<'a> {
    /// The checker the caller supplied, which does the cryptography and the locktime.
    caller_checker: &'a dyn SignatureChecker,
    /// How many more checks with a non-empty signature this spend may run.
    checks_left: Cell<usize>,
}

impl BudgetedChecker<'_> {
    /// Checks one signature for a PQ check opcode, returning whether the key signed.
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
enum PqCheckOpcode {
    /// [`OP_CHECKPQSIG`].
    Sig,
    /// [`OP_CHECKPQSIGVERIFY`].
    SigVerify,
    /// [`OP_CHECKPQSIGADD`].
    SigAdd,
}

impl PqCheckOpcode {
    /// The PQ check opcode `byte` encodes, if any. The shared parser decodes these
    /// bytes as unknown opcodes, since no legacy script defines them.
    fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            OP_CHECKPQSIG => Some(Self::Sig),
            OP_CHECKPQSIGVERIFY => Some(Self::SigVerify),
            OP_CHECKPQSIGADD => Some(Self::SigAdd),
            _ => None,
        }
    }

    fn byte(self) -> u8 {
        match self {
            Self::Sig => OP_CHECKPQSIG,
            Self::SigVerify => OP_CHECKPQSIGVERIFY,
            Self::SigAdd => OP_CHECKPQSIGADD,
        }
    }

    /// Pops this opcode's arguments from `stack`, checks the signature with `checker`, and
    /// pushes the result.
    ///
    /// An empty signature is false and runs no cryptography. A non-empty one has to be
    /// valid, as [`BudgetedChecker`] enforces, so `CHECKPQSIGADD`'s count is exactly the number of
    /// signatures supplied. Its `n` is a minimally encoded number of at most four bytes.
    fn run_on_stack(
        self,
        checker: &BudgetedChecker<'_>,
        script: &script::Code,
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
                let count = num::parse(&stack.pop()?, true, None)?;
                let signature = stack.pop()?;
                let signed = checker.charge_and_check(&signature, &public_key, script)?;
                stack.push(num::serialize(count + i64::from(signed)));
                Ok(())
            }
        }
    }
}

/// An instruction of a PQ script: an opcode with its legacy meaning, or a PQ signature
/// check bound to the spend's budgeted checker.
///
/// [`PqInstruction::from_parsed_opcode`] builds one from each opcode the shared parser
/// decodes, and the shared evaluation loop runs it as a [`script::iter::Instruction`].
/// Mapping here leaves the opcode tables and legacy decoding unchanged: `0xba` to `0xbc`
/// stay unknown opcodes everywhere else.
#[derive(Clone)]
enum PqInstruction<'a> {
    /// An opcode a PQ script shares with legacy scripts, run with its legacy meaning.
    SharedOpcode(PossiblyBad),
    /// A PQ signature check, charged to and checked by the spend's checker.
    PqCheck(PqCheckOpcode, &'a BudgetedChecker<'a>),
}

impl<'a> PqInstruction<'a> {
    /// Gives an opcode decoded by the shared parser its meaning in a PQ script.
    ///
    /// The bytes `0xba` to `0xbc`, which the shared parser decodes as unknown opcodes,
    /// become PQ checks bound to `checker`. Every other opcode keeps its legacy meaning.
    /// `check_language` has already refused every opcode outside the PQ script language,
    /// the legacy signature checks among them.
    fn from_parsed_opcode(op: PossiblyBad, checker: &'a BudgetedChecker<'a>) -> Self {
        match op {
            PossiblyBad::Bad(Bad::Unknown(byte)) => match PqCheckOpcode::from_byte(byte) {
                Some(check) => Self::PqCheck(check, checker),
                None => Self::SharedOpcode(op),
            },
            op => Self::SharedOpcode(op),
        }
    }
}

/// Whether the PQ script language defines `byte` in opcode position. This is the PQ opcode
/// table; every other byte makes a script invalid wherever it appears, executed or not.
///
/// The bytes a push carries are data, so only the first byte of each instruction is looked
/// up here.
const fn defines(byte: u8) -> bool {
    matches!(
        byte,
        // OP_0, the direct pushes of 1 to 75 bytes, OP_PUSHDATA1 and OP_PUSHDATA2. A script
        // pushes at most 520 bytes, which OP_PUSHDATA4 is never the shortest encoding of.
        0x00..=0x4d
        // OP_1NEGATE and OP_1 to OP_16. OP_RESERVED (0x50) sits between them and is not a push.
        | 0x4f
        | 0x51..=0x60
        // OP_IF, OP_NOTIF, OP_ELSE and OP_ENDIF, in the grammar `check_language` enforces.
        | 0x63
        | 0x64
        | 0x67
        | 0x68
        // OP_VERIFY.
        | 0x69
        // OP_DROP, OP_DUP (copying at most MAX_COPY_BYTES) and OP_SWAP.
        | 0x75
        | 0x76
        | 0x7c
        // OP_SIZE.
        | 0x82
        // OP_EQUAL and OP_EQUALVERIFY.
        | 0x87
        | 0x88
        // OP_NOT, OP_0NOTEQUAL and OP_ADD. Numeric operands are minimally encoded numbers of
        // at most four bytes; a result may take five.
        | 0x91..=0x93
        // OP_BOOLAND, OP_BOOLOR, OP_NUMEQUAL and OP_NUMEQUALVERIFY.
        | 0x9a..=0x9d
        // OP_SHA256, the only hash.
        | 0xa8
        // OP_CHECKLOCKTIMEVERIFY. It reads its operand without removing it, as a minimally
        // encoded, non-negative number of at most five bytes: the one operand that may take
        // five, so that every 32-bit lock time fits.
        | 0xb1
        // OP_CHECKPQSIG, OP_CHECKPQSIGVERIFY and OP_CHECKPQSIGADD.
        | OP_CHECKPQSIG..=OP_CHECKPQSIGADD
    )
}

/// Reads `program` one instruction at a time, as the PQ script language reads it, in every
/// branch.
///
/// Each item is the next instruction, or the error of the first instruction that breaks a
/// rule of the language that applies to one instruction alone: a byte in opcode position that
/// the language does not [`defines`], or a push that carries more than 520 bytes, runs past
/// the end of the script or does not use its shortest encoding. The walk ends after that
/// error. [`check_language`] and [`signature_check_count`] both read a script through this
/// walk, so a count stops exactly where the language check fails.
fn language_instructions(
    program: &script::Code,
) -> impl Iterator<Item = Result<PossiblyBad, Error>> + '_ {
    let mut rest = &program.0[..];
    core::iter::from_fn(move || {
        let &byte = rest.first()?;
        if !defines(byte) {
            rest = &[];
            return Some(Err(Error::UndefinedOpcode(byte)));
        }
        // The parser skips the bytes a push carries, so those are never looked up.
        let (parsed, remaining) = PossiblyBad::parse(rest);
        rest = remaining;
        let instruction = match parsed {
            // A push of more than 520 bytes, or one that runs past the end, fails here.
            Err(error) => Err(script::Error::Opcode(error).into()),
            Ok(op) => match op {
                // The legacy rule applies to executed pushes only. Here a skipped push needs
                // the same single spelling, so no byte string is valid in a skipped branch
                // alone.
                PossiblyBad::Good(Opcode::PushValue(ref push)) if !push.is_minimal_push() => Err(
                    script::Error::Interpreter(Some(op), interpreter::Error::MinimalData).into(),
                ),
                op => Ok(op),
            },
        };
        if instruction.is_err() {
            rest = &[];
        }
        Some(instruction)
    })
}

/// Checks the rules of the PQ script language that depend on `program` alone. They hold in
/// every branch, whether or not it would execute:
///
/// - every byte in opcode position is in the PQ opcode table;
/// - every push carries at most 520 bytes, lies within the script and uses its shortest
///   encoding;
/// - every `IF` or `NOTIF` has exactly one matching `ENDIF` and at most one `ELSE`, and no
///   `ELSE` or `ENDIF` lacks an `IF` or `NOTIF`.
///
/// [`eval_script`] applies these rules before any of the script runs, so no spend can
/// satisfy a script that breaks one. A wallet applies them before it commits to a script.
/// This does not check the script's size, [`MAX_BODY_BYTES`].
pub fn check_language(program: &script::Code) -> Result<(), Error> {
    // Whether each open `IF` or `NOTIF`, innermost last, has had its `ELSE`.
    let mut open_branches: Vec<bool> = Vec::new();
    let unbalanced =
        |op| script::Error::Interpreter(Some(op), interpreter::Error::UnbalancedConditional);
    for instruction in language_instructions(program) {
        let op = instruction?;
        match op {
            PossiblyBad::Good(Opcode::Control(Control::OP_IF | Control::OP_NOTIF)) => {
                open_branches.push(false)
            }
            // A second `ELSE` would toggle the branch again; at most one is allowed.
            PossiblyBad::Good(Opcode::Control(Control::OP_ELSE)) => {
                match open_branches.last_mut() {
                    Some(had_else @ false) => *had_else = true,
                    _ => return Err(unbalanced(op).into()),
                }
            }
            PossiblyBad::Good(Opcode::Control(Control::OP_ENDIF)) => {
                open_branches.pop().ok_or_else(|| unbalanced(op))?;
            }
            _ => {}
        }
    }
    match open_branches.len() {
        0 => Ok(()),
        open => Err(script::Error::UnclosedConditional(open).into()),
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

/// Fails an executed `DUP` of an item longer than [`MAX_COPY_BYTES`].
///
/// `DUP` is the only opcode in the PQ script language that copies an item, so this bounds
/// every copy a script makes: an argument up to [`MAX_ARGUMENT_BYTES`] has one copy on the
/// stack, and `SHA256` hashes it at most once. A `DUP` in a branch that does not execute
/// copies nothing, and a missing item is the shared evaluator's error to report.
fn reject_large_copy(state: &interpreter::State) -> Result<(), interpreter::Error> {
    if interpreter::should_exec(&state.vexec)
        && state
            .stack
            .rget(0)
            .is_ok_and(|item| item.len() > MAX_COPY_BYTES)
    {
        return Err(interpreter::Error::PqCopySize);
    }
    Ok(())
}

impl From<PqInstruction<'_>> for PossiblyBad {
    fn from(instruction: PqInstruction<'_>) -> Self {
        match instruction {
            PqInstruction::SharedOpcode(op) => op,
            PqInstruction::PqCheck(check, _) => PossiblyBad::Bad(Bad::Unknown(check.byte())),
        }
    }
}

impl script::iter::Instruction for PqInstruction<'_> {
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
                opcode::Evaluable::eval(op, flags, script, checker, state)
            }
            Self::SharedOpcode(op @ PossiblyBad::Good(Opcode::Operation(Operation::OP_DUP))) => {
                reject_large_copy(&state)?;
                opcode::Evaluable::eval(op, flags, script, checker, state)
            }
            Self::SharedOpcode(op) => opcode::Evaluable::eval(op, flags, script, checker, state),
            Self::PqCheck(check, budgeted_checker) => {
                // An operation like any other, counted whether or not its branch executes.
                state.increment_op_count(1)?;
                if interpreter::should_exec(&state.vexec) {
                    check.run_on_stack(budgeted_checker, script, &mut state.stack)?;
                }
                Ok(state)
            }
        }
    }
}

/// Counts the signature checks a PQ script can run: every `CHECKPQSIG`, `CHECKPQSIGVERIFY`
/// and `CHECKPQSIGADD`, in every branch.
///
/// Scripts have no loops, and a PQ script has no other checking opcode, so each of these
/// runs at most once and this is an upper bound, not an estimate. The legacy counter reads
/// these bytes as unknown opcodes and counts nothing for them, so it must not be used for a
/// PQ script.
///
/// Counting reads the script as [`check_language`] does and stops where that check fails: at
/// the first byte in opcode position that the language does not define, or the first push
/// that carries more than 520 bytes, runs past the end or does not use its shortest encoding.
/// No spend can satisfy such a script.
pub fn signature_check_count(program: &script::Code) -> u32 {
    let checks = language_instructions(program)
        .map_while(Result::ok)
        .filter(|op| {
            matches!(op, PossiblyBad::Bad(Bad::Unknown(byte))
                if PqCheckOpcode::from_byte(*byte).is_some())
        })
        .count();
    // Saturates, though a script of at most `MAX_BODY_BYTES` holds far fewer opcodes.
    u32::try_from(checks).unwrap_or(u32::MAX)
}

// Large pushes borrow their payload; small integer opcodes store one decoded byte.
// Scanning never allocates an argument stack or copies pushed payloads.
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
        // Everything else, OP_RESERVED (0x50) included, is not a push. The legacy push-only
        // rule counts 0x50 as one; an input script here may not hold it anywhere.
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
/// [`MAX_ARGUMENT_BYTES`], and it may push at most the shared stack-depth limit of items.
fn parse_input_stack(mut bytes: &[u8]) -> Result<Stack<Vec<u8>>, Error> {
    if bytes.len() > MAX_INPUT_SCRIPT_BYTES {
        return Err(Error::InputSize);
    }
    let mut stack = Stack::new();
    while !bytes.is_empty() {
        let (value, rest) = read_push(bytes, MAX_ARGUMENT_BYTES)?;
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

/// A non-executing, allocation-free scan of a push-only input script, which finds the body it
/// reveals in its final push.
///
/// A spend runs in three steps: [`SpendingInput::scan`], then the caller checks
/// [`SpendingInput::body`] against the output's commitment, then [`eval_script`] runs the
/// body on [`SpendingInput::arguments`].
pub struct SpendingInput<'a> {
    arguments: &'a [u8],
    body: PushedValue<'a>,
    len: usize,
}

impl<'a> SpendingInput<'a> {
    /// Locates the final pushed value without executing any input instructions.
    ///
    /// Checks only what is cheap, so a caller can run it before hashing the script: the
    /// input fits [`MAX_INPUT_SCRIPT_BYTES`], every push is minimal, there are at most the shared
    /// stack-depth limit of pushes, the script's own included, and the script fits
    /// [`MAX_BODY_BYTES`]. A push here may be as long as the input, because the script can
    /// be longer than [`MAX_ARGUMENT_BYTES`]; [`eval_script`] applies that bound to the arguments.
    pub fn scan(input: &'a [u8]) -> Result<Self, Error> {
        if input.len() > MAX_INPUT_SCRIPT_BYTES {
            return Err(Error::InputSize);
        }
        let mut remaining = input;
        let mut last = None;
        let mut pushes = 0;
        while !remaining.is_empty() {
            if pushes == interpreter::MAX_STACK_DEPTH {
                return Err(
                    script::Error::Interpreter(None, interpreter::Error::StackSize(None)).into(),
                );
            }
            let arguments = &input[..input.len() - remaining.len()];
            let (value, rest) = read_push(remaining, MAX_INPUT_SCRIPT_BYTES)?;
            remaining = rest;
            last = Some((arguments, value));
            pushes += 1;
        }
        let (arguments, body) = last.ok_or(Error::MissingBody)?;
        if body.as_bytes().len() > MAX_BODY_BYTES {
            return Err(script::Error::ScriptSize(Some(body.as_bytes().len())).into());
        }
        Ok(Self {
            arguments,
            body,
            len: input.len(),
        })
    }

    /// The input script's length, arguments and body included, without its length prefix:
    /// what a [`CheckBudget`] for this spend is made from.
    pub fn input_bytes(&self) -> usize {
        self.len
    }

    /// Returns the final pushed item, the body: the script the output commits to.
    pub fn body(&self) -> &[u8] {
        self.body.as_bytes()
    }

    /// Returns the argument bytes, everything before the final push. They still go through
    /// [`eval_script`]'s per-push and execution rules.
    pub fn arguments(&self) -> &'a [u8] {
        self.arguments
    }
}

/// Parses bounded serialized arguments, then executes the authenticated program.
///
/// The caller selects the verifier; no script bytes can select or downgrade it.
/// `Ok(true)` means the script ended with the single item `0x01`. Any other single final
/// item, false or true, returns `Ok(false)`. A program outside the PQ script language aborts
/// before anything runs; parsing/encoding errors, failed VERIFY operations, a `DUP` of more
/// than [`MAX_COPY_BYTES`], a failed non-empty signature and a check over `budget` abort.
/// Unlike the legacy evaluator, a final stack holding anything other than exactly one item
/// aborts, so leftover or prepended arguments are rejected rather than ignored. Non-minimal
/// pushes in the input abort before execution. Absolute locktimes use the caller's checker.
/// No relay-policy flags are added.
///
/// `budget` should come from the whole input script, which `input` here (the arguments
/// alone) is not; see [`SpendingInput::input_bytes`].
pub fn eval_script(
    input: &[u8],
    program: &script::Code,
    checker: &dyn SignatureChecker,
    budget: CheckBudget,
) -> Result<bool, Error> {
    let stack = execute(input, program, checker, budget)?;
    // Exactly one item, so neither an extra argument nor an unconsumed result can be
    // ignored. The legacy evaluator applies this only as the optional `CleanStack` policy.
    if stack.len() != 1 {
        return Err(script::Error::CleanStack.into());
    }
    // And that item is exactly `0x01`, the true result every comparison and check pushes.
    // Any other true value, such as an argument the script leaves as its result, has many
    // spellings, so a third party could respell it.
    Ok(stack.last().is_ok_and(|item| item.as_slice() == [1]))
}

/// Runs `program` on the arguments `input` pushes, as [`eval_script`] does, and returns the
/// final stack, before the rules on that stack apply.
fn execute(
    input: &[u8],
    program: &script::Code,
    checker: &dyn SignatureChecker,
    budget: CheckBudget,
) -> Result<Stack<Vec<u8>>, Error> {
    // Bound both byte streams before allocating argument values or executing anything.
    if input.len() > MAX_INPUT_SCRIPT_BYTES {
        return Err(Error::InputSize);
    }
    if program.0.len() > MAX_BODY_BYTES {
        return Err(script::Error::ScriptSize(Some(program.0.len())).into());
    }
    // The language rules hold for every instruction, including those in branches that
    // never execute, so they are checked before anything runs.
    check_language(program)?;
    let budgeted_checker = BudgetedChecker {
        caller_checker: checker,
        checks_left: Cell::new(budget.max_checks()),
    };
    // The shared parser decodes each opcode, and the PQ meaning is given to it just before
    // the shared loop runs it, so every opcode is mapped, in executed branches or not.
    let pq_instructions = program.parse().map(|parsed| {
        parsed
            .map_err(script::Error::Opcode)
            .map(|op| PqInstruction::from_parsed_opcode(op, &budgeted_checker))
    });
    Ok(script::iter::eval(
        pq_instructions,
        // Locktimes have to mean what they say, and numbers and the script's own pushes
        // have one encoding each. Every other legacy flag is either specific to ECDSA or
        // multisig, relay policy, or a rule this evaluator already applies unconditionally.
        Flags::CHECKLOCKTIMEVERIFY | Flags::MinimalData,
        program,
        parse_input_stack(input)?,
        &budgeted_checker,
        Some(MAX_STACK_BYTES),
    )?)
}

#[cfg(test)]
mod check_tests;

#[cfg(test)]
mod language_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::NullSignatureChecker;

    /// No check with a non-empty signature may run.
    const NO_CHECKS: CheckBudget = CheckBudget::new(0, core::num::NonZeroUsize::MIN);

    /// The shortest push of a `length`-byte payload of `0x01` bytes.
    fn push_len(length: usize) -> Vec<u8> {
        check_tests::push(&vec![1; length])
    }

    /// The stack an ordinary legacy run of this program would leave behind.
    fn legacy_final_stack(input: &[u8], program: &script::Code) -> Option<Stack<Vec<u8>>> {
        script::iter::eval(
            program
                .parse()
                .map(|instruction| instruction.map_err(script::Error::Opcode)),
            Flags::CHECKLOCKTIMEVERIFY,
            program,
            parse_input_stack(input).ok()?,
            &NullSignatureChecker(),
            None,
        )
        .ok()
    }

    #[test]
    fn scan_borrows_payloads_and_decodes_small_pushes() {
        let mut input = push_len(MAX_ARGUMENT_BYTES);
        let prefix = input.len();
        input.extend_from_slice(&[0x02, 0x51, 0x75]);
        let scanned = SpendingInput::scan(&input).unwrap();
        assert!(core::ptr::eq(
            scanned.body().as_ptr(),
            input[prefix + 1..].as_ptr()
        ));
        assert_eq!(scanned.arguments(), &input[..prefix]);
        for (opcode, expected) in [
            (0x00, &[][..]),
            (0x4f, &[0x81][..]),
            (0x51, &[1][..]),
            (0x60, &[16][..]),
        ] {
            let bytes = [opcode];
            assert_eq!(SpendingInput::scan(&bytes).unwrap().body(), expected);
        }
        let over_argument_limit = push_len(MAX_ARGUMENT_BYTES + 1);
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
        assert_eq!(check(&push_len(MAX_ARGUMENT_BYTES)), Ok(true));
        assert_eq!(
            check(&push_len(MAX_ARGUMENT_BYTES + 1)),
            Err(Error::PushSize)
        );
        assert_eq!(check(&[0x4e, 255, 255, 255, 255]), Err(Error::PushSize));
        for input in [&[0x4d][..], &[0x4d, 1], &[0x4d, 1, 0]] {
            assert_eq!(check(input), Err(Error::TruncatedPush));
        }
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
        assert_eq!(check(&push_len(0x4b)), Ok(true));
        assert_eq!(check(&push_len(0x4c)), Ok(true));
        assert_eq!(check(&push_len(0xff)), Ok(true));
        assert_eq!(check(&push_len(0x100)), Ok(true));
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
    fn programs_in_the_language_keep_legacy_results_and_errors() {
        let mut programs = vec![
            vec![],
            vec![0],
            vec![0x51],
            vec![0x75],    // DROP can underflow or expose a different final value.
            vec![0, 0x69], // A false VERIFY aborts.
            vec![0x51, 0x63, 0x51], // An unclosed conditional aborts.
            vec![0, 0x63, 0, 0x67, 0x51, 0x68], // ELSE selects the true branch.
            vec![0x4d, 2, 0, 1], // Truncated program push.
            push_len(521), // Larger PQ arguments do not relax pushes inside the program.
        ];
        for count in [201, 202] {
            // DROP at either side of the operation limit; pushes do not count.
            let mut program = [0x00, 0x75].repeat(count);
            program.push(0x51);
            programs.push(program);
        }
        for program in programs {
            for input in [vec![], vec![0], vec![0x51], vec![0, 0x51], push_len(520)] {
                let legacy = script::Raw::from_raw_parts(input.clone(), program.clone())
                    .eval(Flags::CHECKLOCKTIMEVERIFY, &NullSignatureChecker())
                    .map_err(|(_, error)| Error::Script(error));
                // Identical results and errors, except that the PQ rules additionally
                // require a single final item, where the legacy evaluator ignores the rest,
                // and succeed only if that item is exactly 0x01, where the legacy evaluator
                // takes any true item.
                let expected = match legacy_final_stack(&input, &script::Code(program.clone())) {
                    Some(stack) if stack.len() == 1 => {
                        Ok(stack.last().is_ok_and(|item| item.as_slice() == [1]))
                    }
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
    fn executed_pq_checks_stop_at_the_operation_limit() {
        struct CountingChecker(core::cell::Cell<usize>);
        impl SignatureChecker for CountingChecker {
            fn check_signature(
                &self,
                _: &[u8],
                _: &[u8],
                _: &script::Code,
            ) -> Result<bool, interpreter::Error> {
                self.0.set(self.0.get() + 1);
                Ok(false)
            }
            fn check_lock_time(&self, _: i64) -> bool {
                unreachable!()
            }
        }
        for count in [201, 202] {
            let checker = CountingChecker(core::cell::Cell::new(0));
            let code = script::Code([0, 0, OP_CHECKPQSIG].repeat(count));
            let result = eval_script(&[], &code, &checker, NO_CHECKS);
            if count == 201 {
                // Each check leaves its own result behind, which the clean-stack rule
                // rejects only after all 201 operations ran.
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
    fn twenty_signature_pushes_fit_with_a_maximum_size_body() {
        let mut input = push_len(MAX_ARGUMENT_BYTES).repeat(20);
        input.extend(push_len(MAX_BODY_BYTES));
        assert_eq!(input.len(), 166_323);
        let scanned = SpendingInput::scan(&input).unwrap();
        assert_eq!(scanned.body().len(), MAX_BODY_BYTES);
        assert_eq!(parse_input_stack(scanned.arguments()).unwrap().len(), 20);
    }

    #[test]
    fn complete_serialized_input_fits_at_the_byte_boundary() {
        let mut input = Vec::new();
        let mut full_pushes = 0;
        // Stop a few hundred bytes short, room for a filler push and the revealed script.
        while input.len() + MAX_ARGUMENT_BYTES + 400 < MAX_INPUT_SCRIPT_BYTES {
            input.extend(push_len(MAX_ARGUMENT_BYTES));
            full_pushes += 1;
        }
        // The script drops every argument and ends with OP_1, and a filler push with a
        // three-byte prefix makes the input end exactly at the bound.
        let mut program = vec![0x75; full_pushes + 1];
        program.push(0x51);
        let revealed = check_tests::push(&program);
        input.extend(push_len(
            MAX_INPUT_SCRIPT_BYTES - input.len() - 3 - revealed.len(),
        ));
        input.extend(revealed);
        assert_eq!(full_pushes, 22);
        assert_eq!(input.len(), 174_080);
        let scanned = SpendingInput::scan(&input).unwrap();
        assert_eq!(scanned.body(), &program[..]);
        let check = |input: &[u8]| {
            eval_script(
                input,
                &script::Code(program.clone()),
                &NullSignatureChecker(),
                NO_CHECKS,
            )
        };
        assert_eq!(check(scanned.arguments()), Ok(true));
        input.push(0);
        assert!(matches!(SpendingInput::scan(&input), Err(Error::InputSize)));
        assert_eq!(check(&input), Err(Error::InputSize));
    }

    #[test]
    fn additional_stack_byte_limit_counts_main_and_alternate_payloads() {
        // No PQ script reaches MAX_STACK_BYTES, since DUP copies at most MAX_COPY_BYTES and
        // no other opcode in the language copies. The bound stays for opcodes a later
        // upgrade adds, so run the shared loop under it with the legacy copy opcodes.
        let run = |program: &[u8]| {
            let program = script::Code(program.to_vec());
            script::iter::eval(
                program
                    .parse()
                    .map(|instruction| instruction.map_err(script::Error::Opcode)),
                Flags::CHECKLOCKTIMEVERIFY,
                &program,
                parse_input_stack(&push_len(MAX_ARGUMENT_BYTES)).unwrap(),
                &NullSignatureChecker(),
                Some(MAX_STACK_BYTES),
            )
        };
        let copies = MAX_STACK_BYTES / MAX_ARGUMENT_BYTES;
        // DUP twice, then 3DUP up to the byte bound, so the copies fit in the
        // 201-operation limit.
        let triples = (copies - 3) / 3;
        let mut duplicates = vec![0x76, 0x76];
        duplicates.extend(vec![0x6f; triples]);
        assert!(run(&duplicates).is_ok());
        let mut program = duplicates;
        program.push(0x6b); // TOALTSTACK must not free the payload budget.
        program.push(0x6f); // 3DUP crosses the bound.
        assert!(matches!(
            run(&program),
            Err(script::Error::Interpreter(
                Some(_),
                interpreter::Error::StackBytes
            ))
        ));
        // A PQ script cannot even begin to make these copies.
        assert_eq!(
            eval_script(
                &push_len(MAX_ARGUMENT_BYTES),
                &script::Code(program),
                &NullSignatureChecker(),
                NO_CHECKS
            ),
            Err(Error::UndefinedOpcode(0x6f))
        );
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
