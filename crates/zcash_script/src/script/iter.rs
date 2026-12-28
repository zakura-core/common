//! Much of the code is common between the script components, so this provides operations on
//! iterators that can be shared.

use alloc::vec::Vec;

use crate::{
    interpreter, opcode,
    script::{self, Evaluable},
};

/// Evaluate an entire script.
pub fn eval_script<T: script::Evaluable, U: script::Evaluable>(
    sig: &T,
    pub_key: &U,
    flags: interpreter::Flags,
    checker: &dyn interpreter::SignatureChecker,
) -> Result<bool, (script::ComponentType, script::Error)> {
    if flags.contains(interpreter::Flags::SigPushOnly) && !sig.is_push_only() {
        Err((script::ComponentType::Sig, script::Error::SigPushOnly))
    } else {
        let data_stack = sig
            .eval(flags, checker, interpreter::Stack::new())
            .map_err(|e| (script::ComponentType::Sig, e))?;
        let pub_key_stack = pub_key
            .eval(flags, checker, data_stack.clone())
            .map_err(|e| (script::ComponentType::PubKey, e))?;
        if pub_key_stack
            .last()
            .is_ok_and(|v| interpreter::cast_to_bool(v))
        {
            if flags.contains(interpreter::Flags::P2SH) && pub_key.is_pay_to_script_hash() {
                // script_sig must be literals-only or validation fails
                if sig.is_push_only() {
                    data_stack
                        .split_last()
                        .map_err(|_| script::Error::MissingRedeemScript)
                        .and_then(|(pub_key_2, remaining_stack)| {
                            script::Code(pub_key_2.clone()).eval(flags, checker, remaining_stack)
                        })
                        .map(|p2sh_stack| {
                            if p2sh_stack
                                .last()
                                .is_ok_and(|v| interpreter::cast_to_bool(v))
                            {
                                Some(p2sh_stack)
                            } else {
                                None
                            }
                        })
                        .map_err(|e| (script::ComponentType::Redeem, e))
                } else {
                    Err((script::ComponentType::Sig, script::Error::SigPushOnly))
                }
            } else {
                Ok(Some(pub_key_stack))
            }
            .and_then(|mresult_stack| {
                match mresult_stack {
                    None => Ok(false),
                    Some(result_stack) => {
                        // The CLEANSTACK check is only performed after potential P2SH evaluation, as the
                        // non-P2SH evaluation of a P2SH script will obviously not result in a clean stack
                        // (the P2SH inputs remain).
                        if flags.contains(interpreter::Flags::CleanStack) {
                            // Disallow CLEANSTACK without P2SH, because Bitcoin did.
                            assert!(flags.contains(interpreter::Flags::P2SH));
                            if result_stack.len() == 1 {
                                Ok(true)
                            } else {
                                Err((script::ComponentType::Redeem, script::Error::CleanStack))
                            }
                        } else {
                            Ok(true)
                        }
                    }
                }
            })
        } else {
            Ok(false)
        }
    }
}

/// Fails if `state`'s stacks hold more than `stack_byte_limit` payload bytes, when there is one.
fn check_stack_bytes(
    state: &interpreter::State,
    stack_byte_limit: Option<usize>,
) -> Result<(), interpreter::Error> {
    stack_byte_limit.map_or(Ok(()), |limit| state.check_stack_bytes(limit))
}

/// An instruction [`eval`] can run: any opcode, or a PQ script's instruction.
pub trait Instruction: Into<opcode::PossiblyBad> + Clone {
    /// Runs this instruction on `state`, as [`opcode::Evaluable::eval`] does for an opcode.
    fn eval(
        &self,
        flags: interpreter::Flags,
        script: &script::Code,
        checker: &dyn interpreter::SignatureChecker,
        state: interpreter::State,
    ) -> Result<interpreter::State, interpreter::Error>;
}

impl<T: Into<opcode::PossiblyBad> + opcode::Evaluable + Clone> Instruction for T {
    fn eval(
        &self,
        flags: interpreter::Flags,
        script: &script::Code,
        checker: &dyn interpreter::SignatureChecker,
        state: interpreter::State,
    ) -> Result<interpreter::State, interpreter::Error> {
        opcode::Evaluable::eval(self, flags, script, checker, state)
    }
}

/// Executes parsed instructions with the caller's verifier.
///
/// With a `stack_byte_limit`, also fails as soon as the primary and alternate stacks together
/// hold more payload bytes than that, which bounds memory when a PQ script copies its large
/// arguments. The legacy evaluator passes `None`. Parsing limits and final spending conditions
/// remain with the caller.
pub fn eval<T: Instruction>(
    mut iter: impl Iterator<Item = Result<T, script::Error>>,
    flags: interpreter::Flags,
    script_code: &script::Code,
    stack: interpreter::Stack<Vec<u8>>,
    checker: &dyn interpreter::SignatureChecker,
    stack_byte_limit: Option<usize>,
) -> Result<interpreter::Stack<Vec<u8>>, script::Error> {
    let initial_state = interpreter::State::initial(stack);
    check_stack_bytes(&initial_state, stack_byte_limit)
        .map_err(|e| script::Error::Interpreter(None, e))?;
    iter.try_fold(initial_state, |state, elem| {
        elem.and_then(|op| {
            let state = op
                .eval(flags, script_code, checker, state)
                .map_err(|e| script::Error::Interpreter(Some(op.clone().into()), e))?;
            check_stack_bytes(&state, stack_byte_limit)
                .map_err(|e| script::Error::Interpreter(Some(op.into()), e))?;
            Ok(state)
        })
    })
    .and_then(|final_state| match final_state.vexec.len() {
        0 => Ok(final_state.stack),
        n => Err(script::Error::UnclosedConditional(n)),
    })
}

/// Pre-version-0.6, Bitcoin always counted CHECKMULTISIGs as 20 sigops. With pay-to-script-hash,
/// that changed: CHECKMULTISIGs serialized in script_sigs are counted more accurately, assuming
/// they are of the form ... OP_N CHECKMULTISIG ...
///
/// This mirrors zcashd's `CScript::GetSigOpCount`, which walks the script with `GetOp` and stops
/// only when `GetOp` fails (a push that runs past the end of the script). Bytes this crate
/// classifies as `Disabled` (OP_CAT, ..., and OP_CODESEPARATOR) and pushes over
/// `LargeValue::MAX_SIZE` (520) bytes whose payload bytes are all present are read by zcashd's
/// `GetOp` like any other non-signing opcode: they add 0 and counting continues. They are
/// rejected only when a script is *evaluated*, never while counting. Treating either as a hard
/// stop here would under-count sigops relative to zcashd, so we skip past it and clear
/// `last_opcode`.
pub fn sig_op_count<T: Into<opcode::PossiblyBad> + opcode::Evaluable>(
    iter: impl Iterator<Item = Result<T, opcode::Error>>,
    accurate: bool,
) -> u32 {
    let mut n: u32 = 0;
    let mut last_opcode: Option<opcode::PossiblyBad> = None;
    for item in iter {
        match item {
            Ok(op) => {
                n += op.sig_op_count(last_opcode.take());
                last_opcode = accurate.then(|| op.into());
            }
            // Disabled opcodes and complete oversized (> 520-byte) pushes are read normally by
            // zcashd's `GetOp`: 0 sigops, keep going, and reset `last_opcode` so a following
            // CHECKMULTISIG is charged the full 20 (`LargeValue::parse` already consumed the
            // oversized push's payload bytes).
            Err(opcode::Error::Disabled(_) | opcode::Error::PushSize(_)) => last_opcode = None,
            // `Read` is a truncated push (zcashd's `GetOp` returns false -> stop).
            Err(opcode::Error::Read { .. }) => break,
        }
    }
    n
}

#[cfg(test)]
mod sig_op_count_tests {
    use alloc::vec::Vec;

    use crate::script::Code;

    /// `sig_op_count` must match zcashd's `CScript::GetSigOpCount` even when the script contains
    /// opcodes this crate buckets under `Disabled` -- in particular OP_CODESEPARATOR (0xab), which
    /// is a normal, valid opcode in zcashd and must not stop the count.
    #[test]
    fn does_not_short_circuit_on_disabled_opcodes() {
        // OP_1 OP_CHECKMULTISIG: accurate counts the OP_N prefix (1); legacy counts 20.
        assert_eq!(Code(Vec::from([0x51u8, 0xae])).sig_op_count(true), 1);
        assert_eq!(Code(Vec::from([0x51u8, 0xae])).sig_op_count(false), 20);

        // OP_CODESEPARATOR (0xab) then OP_CHECKSIG: zcashd keeps counting -> 1.
        assert_eq!(Code(Vec::from([0xabu8, 0xac])).sig_op_count(true), 1);

        // OP_CAT (0x7e, truly disabled) then OP_CHECKSIG: zcashd still keeps counting -> 1.
        assert_eq!(Code(Vec::from([0x7eu8, 0xac])).sig_op_count(true), 1);

        // OP_CODESEPARATOR before 50 x OP_CHECKMULTISIG: each charged 20 (no OP_N prefix),
        // matching zcashd's GetSigOpCount(true) == 1000.
        let mut s = Vec::from([0xabu8]);
        s.extend([0xaeu8; 50]);
        assert_eq!(Code(s).sig_op_count(true), 1000);

        // A truncated push stops the count, like zcashd's GetOp returning false.
        assert_eq!(Code(Vec::from([0xacu8, 0x05, 0x01])).sig_op_count(true), 1);
    }

    /// `sig_op_count` must keep counting past complete pushes over 520 bytes, matching zcashd's
    /// `CScript::GetSigOpCount`, while still clearing `last_opcode` and stopping on truncated
    /// oversized pushes.
    #[test]
    fn does_not_short_circuit_on_oversized_pushes() {
        let pushdata2_521 = |payload_byte: u8| {
            let mut s = Vec::with_capacity(1 + 2 + 521);
            s.push(0x4du8); // OP_PUSHDATA2
            s.extend_from_slice(&521u16.to_le_bytes());
            s.resize(1 + 2 + 521, payload_byte);
            s
        };
        let pushdata4_521 = |payload_byte: u8| {
            let mut s = Vec::with_capacity(1 + 4 + 521);
            s.push(0x4eu8); // OP_PUSHDATA4
            s.extend_from_slice(&521u32.to_le_bytes());
            s.resize(1 + 4 + 521, payload_byte);
            s
        };

        // <521-byte OP_PUSHDATA2> OP_CHECKSIG counts 1 in both accurate and legacy modes.
        let mut s = pushdata2_521(0x00);
        s.push(0xacu8);
        assert_eq!(Code(s.clone()).sig_op_count(true), 1);
        assert_eq!(Code(s).sig_op_count(false), 1);

        // <521-byte OP_PUSHDATA4> OP_CHECKSIG counts 1 in both accurate and legacy modes.
        let mut s = pushdata4_521(0x00);
        s.push(0xacu8);
        assert_eq!(Code(s.clone()).sig_op_count(true), 1);
        assert_eq!(Code(s).sig_op_count(false), 1);

        // OP_1 <521-byte OP_PUSHDATA2> OP_CHECKMULTISIG: oversized push clears `last_opcode` -> 20.
        let mut s = Vec::from([0x51u8]);
        s.extend(pushdata2_521(0x00));
        s.push(0xaeu8);
        assert_eq!(Code(s).sig_op_count(true), 20);

        // <521-byte OP_PUSHDATA2> OP_1 OP_CHECKMULTISIG: accurate counts 1, legacy counts 20.
        let mut s = pushdata2_521(0x00);
        s.extend([0x51u8, 0xaeu8]);
        assert_eq!(Code(s.clone()).sig_op_count(true), 1);
        assert_eq!(Code(s).sig_op_count(false), 20);

        // Truncated 521-byte OP_PUSHDATA2 (only 10 bytes present, containing OP_CHECKSIG) stops.
        let mut truncated = Vec::from([0x4du8]);
        truncated.extend_from_slice(&521u16.to_le_bytes());
        truncated.extend([0xacu8; 10]);
        assert_eq!(Code(truncated).sig_op_count(true), 0);
    }
}
