//! Property tests of the PQ spending limits at their boundaries: for each limit, a spend
//! that meets it exactly runs, and one byte, operation or check past it is refused. Each
//! size is drawn near its limit.
//!
//! The limits and rules are those of ZIP 273: "Constants" (`MaxArgumentBytes`,
//! `MaxInputScriptBytes`, `MaxBodyBytes`, `MaxInputChecks`), "Input script" (the shortest
//! push encoding, and the size limits on the arguments, the body and the whole script),
//! "Evaluation" (the 201-operation limit, rule 4 on the body's pushes and rule 5 on the
//! argument of `IF` and `NOTIF`) and "Check budget".
//!
//! A spend runs here as the transparent crate runs it, without the commitment check: scan
//! the input script, give it the check budget of its length at Bonsai's signature size,
//! and evaluate the body on the arguments. A stand-in checker accepts every non-empty
//! signature, so that the check budget, not the signature size, limits the checks.

use alloc::{vec, vec::Vec};
use core::num::NonZeroUsize;

use proptest::prelude::*;

use super::{
    CheckBudget, Error, OP_CHECKPQSIG, OP_CHECKPQSIGVERIFY, SignatureChecker, SpendingInput,
    check_tests::push, eval_script,
};
use crate::{interpreter, script};

// ZIP 273's numeric boundaries, independent of the interpreter's constants.
const MAX_ARGUMENT_BYTES: usize = 7_812;
const MAX_BODY_BYTES: usize = 10_000;
const MAX_INPUT_SCRIPT_BYTES: usize = 174_080;
const MAX_INPUT_CHECKS: usize = 20;

/// The size of a Bonsai signature, which sets the check budget.
const SIGNATURE_BYTES: usize = 7_812;
/// The largest item a body may push, and the largest an operand may be.
const MAX_LITERAL_BYTES: usize = 520;
/// The operation limit of ZIP 273 "Evaluation".
const MAX_OPS: usize = 201;
/// The longest encoding of one argument: a `PUSHDATA2` of [`MAX_ARGUMENT_BYTES`].
const MAX_ARGUMENT_PUSH: usize = MAX_ARGUMENT_BYTES + 3;

const OP_0: u8 = 0x00;
const OP_1: u8 = 0x51;
const NOP: u8 = 0x61;
const IF: u8 = 0x63;
const NOTIF: u8 = 0x64;
const ELSE: u8 = 0x67;
const ENDIF: u8 = 0x68;
const DROP: u8 = 0x75;

/// Accepts every non-empty signature, and checks no lock time.
struct AcceptAll;

impl SignatureChecker for AcceptAll {
    fn check_signature(
        &self,
        signature: &[u8],
        _: &[u8],
        _: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        Ok(!signature.is_empty())
    }

    fn check_lock_time(&self, _: i64) -> bool {
        false
    }
}

/// Runs a spend with `input` as its whole input script.
fn spend(input: &[u8]) -> Result<bool, Error> {
    let scanned = SpendingInput::scan(input)?;
    let budget = CheckBudget::new(
        scanned.input_bytes(),
        NonZeroUsize::new(SIGNATURE_BYTES).unwrap(),
    );
    eval_script(
        scanned.arguments(),
        &script::Code(scanned.body().to_vec()),
        &AcceptAll,
        budget,
    )
}

/// The interpreter error a spend failed with, if it failed with one.
fn interpreter_error(result: &Result<bool, Error>) -> Option<&interpreter::Error> {
    match result {
        Err(Error::Script(script::Error::Interpreter(_, error))) => Some(error),
        _ => None,
    }
}

/// The shortest push whose whole encoding is `length` bytes, of a payload of `0xaa`
/// bytes, or `None` if no shortest push has that length: 77 and 258 bytes fall between
/// the push forms.
fn push_of_encoded_length(length: usize) -> Option<Vec<u8>> {
    let payload = match length {
        0 => return None,
        1 => 0,
        2..=76 => length - 1,
        78..=257 => length - 2,
        259..=65_538 => length - 3,
        _ => return None,
    };
    let pushed = push(&vec![0xaa; payload]);
    (pushed.len() == length).then_some(pushed)
}

/// Splits `total` bytes into `count` shortest pushes of at most `max` bytes each, or
/// returns `None` if it cannot.
fn pushes_totalling(total: usize, count: usize, max: usize) -> Option<Vec<Vec<u8>>> {
    if count == 0 {
        return (total == 0).then(Vec::new);
    }
    if total < count || total > count * max {
        return None;
    }
    let mut lengths: Vec<usize> = (0..count)
        .map(|i| total / count + usize::from(i < total % count))
        .collect();
    let fits = |length: usize| length <= max && push_of_encoded_length(length).is_some();
    // Move a few bytes between two pushes until no push falls between the push forms.
    for i in 0..count {
        if fits(lengths[i]) {
            continue;
        }
        let fixed = (0..count).filter(|&j| j != i).find_map(|j| {
            [1isize, 2, 3, -1, -2, -3].into_iter().find_map(|delta| {
                let a = lengths[i].checked_add_signed(delta)?;
                let b = lengths[j].checked_add_signed(-delta)?;
                (fits(a) && fits(b)).then_some((j, a, b))
            })
        });
        let (j, a, b) = fixed?;
        lengths[i] = a;
        lengths[j] = b;
    }
    lengths
        .into_iter()
        .map(|length| push_of_encoded_length(length).filter(|p| p.len() <= max))
        .collect()
}

/// An input script of exactly `total` bytes: padding arguments at the bottom of the stack,
/// then `arguments`, then the body `body(n)` for `n` padding arguments, pushed last. Each
/// padding argument is at most [`MAX_ARGUMENT_BYTES`].
fn input_of_length(
    total: usize,
    arguments: &[u8],
    body: impl Fn(usize) -> Vec<u8>,
) -> Option<Vec<u8>> {
    (0..=interpreter::MAX_STACK_DEPTH).find_map(|padding| {
        let body = push(&body(padding));
        let rest = total.checked_sub(arguments.len() + body.len())?;
        let pushes = pushes_totalling(rest, padding, MAX_ARGUMENT_PUSH)?;
        Some([pushes.concat(), arguments.to_vec(), body].concat())
    })
}

/// A body of exactly `length` bytes, at least 1, that leaves only true on the stack and
/// runs at most a few dozen operations: `1`, then pushed items that it drops.
fn body_of_length(length: usize) -> Vec<u8> {
    let mut body = vec![OP_1];
    let mut rest = length - 1;
    // A chunk is a push of at most MAX_LITERAL_BYTES and a DROP.
    let largest = push(&[0xaa; MAX_LITERAL_BYTES]).len() + 1;
    while rest > largest {
        body.extend(push(&[0xaa; MAX_LITERAL_BYTES]));
        body.push(DROP);
        rest -= largest;
    }
    if rest > 0 {
        let chunk = |rest: usize| {
            push_of_encoded_length(rest.checked_sub(1)?).map(|pushed| [pushed, vec![DROP]].concat())
        };
        match chunk(rest) {
            Some(chunk) => body.extend(chunk),
            // No push is that long, or the rest is a single byte: a NOP takes one byte.
            None => {
                body.push(NOP);
                if rest > 1 {
                    body.extend(chunk(rest - 1).expect("a push is one byte shorter"));
                }
            }
        }
    }
    assert_eq!(body.len(), length);
    body
}

/// Every encoding of a push of `payload`: the shortest one first, then each longer form.
fn push_encodings(payload: &[u8]) -> Vec<Vec<u8>> {
    let with = |prefix: &[u8]| [prefix, payload].concat();
    let length = payload.len();
    let shortest = push(payload);
    let mut longer = Vec::new();
    // A direct push, `OP_PUSHDATA1`, `OP_PUSHDATA2` and `OP_PUSHDATA4`, where the length
    // fits. A direct push cannot push nothing: its opcode 0x00 is `OP_0` itself.
    if (1..0x4c).contains(&length) {
        longer.push(with(&[length as u8]));
    }
    if length < 0x100 {
        longer.push(with(&[0x4c, length as u8]));
    }
    longer.push(with(
        &[[0x4d].as_slice(), &(length as u16).to_le_bytes()].concat(),
    ));
    longer.push(with(
        &[[0x4e].as_slice(), &(length as u32).to_le_bytes()].concat(),
    ));
    longer.retain(|encoding| *encoding != shortest);
    [vec![shortest], longer].concat()
}

/// A size near `limit`: often the limit itself or one past it, otherwise within `spread`
/// of it.
fn near(limit: usize, spread: usize) -> impl Strategy<Value = usize> {
    prop_oneof![
        Just(limit),
        Just(limit + 1),
        (limit - spread)..=(limit + spread),
    ]
}

/// A payload whose shortest push may be any of the push forms.
fn arb_payload() -> impl Strategy<Value = Vec<u8>> {
    prop_oneof![
        Just(vec![]),
        any::<u8>().prop_map(|b| vec![b]),
        (1u8..=16).prop_map(|b| vec![b]),
        Just(vec![0x81]),
        proptest::collection::vec(any::<u8>(), 2..=75),
        proptest::collection::vec(any::<u8>(), 76..=255),
        proptest::collection::vec(any::<u8>(), 256..=MAX_LITERAL_BYTES),
    ]
}

#[test]
fn body_accepts_ten_thousand_bytes_and_rejects_one_more() {
    assert_eq!(spend(&push(&body_of_length(10_000))), Ok(true));
    assert_eq!(
        spend(&push(&body_of_length(10_001))),
        Err(Error::Script(script::Error::ScriptSize(Some(10_001))))
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// ZIP 273 "Input script": each argument is at most `MaxArgumentBytes`.
    #[test]
    fn an_argument_may_be_max_argument_bytes(
        length in near(MAX_ARGUMENT_BYTES, 16),
    ) {
        let input = [push(&vec![0xaa; length]), push(&[DROP, OP_1])].concat();
        if length <= MAX_ARGUMENT_BYTES {
            prop_assert_eq!(spend(&input), Ok(true));
        } else {
            prop_assert_eq!(spend(&input), Err(Error::PushSize));
        }
    }

    /// ZIP 273 "Input script": the body is at most `MaxBodyBytes`.
    #[test]
    fn a_body_may_be_max_body_bytes(
        length in near(MAX_BODY_BYTES, 16),
    ) {
        let input = push(&body_of_length(length));
        if length <= MAX_BODY_BYTES {
            prop_assert_eq!(spend(&input), Ok(true));
        } else {
            prop_assert_eq!(
                spend(&input),
                Err(Error::Script(script::Error::ScriptSize(Some(length))))
            );
        }
    }

    /// ZIP 273 "Input script": the encoded input script is at most `MaxInputScriptBytes`.
    #[test]
    fn an_input_script_may_be_max_input_script_bytes(
        length in near(MAX_INPUT_SCRIPT_BYTES, 64),
    ) {
        // The body drops every padding argument and leaves true.
        let input = input_of_length(length, &[], |padding| {
            [vec![DROP; padding], vec![OP_1]].concat()
        })
        .expect("an input of this length can be built");
        prop_assert_eq!(input.len(), length);
        if length <= MAX_INPUT_SCRIPT_BYTES {
            prop_assert_eq!(spend(&input), Ok(true));
        } else {
            prop_assert_eq!(spend(&input), Err(Error::InputSize));
        }
    }

    /// ZIP 273 "Evaluation": at most 201 operations, where each PQ checking opcode counts
    /// whether or not it runs.
    #[test]
    fn a_body_may_run_201_operations(
        operations in near(MAX_OPS, 12),
        skipped_checks in 0usize..=12,
    ) {
        // `0 IF <checks> ENDIF` counts its IF, its ENDIF and each check it skips; NOPs make
        // up the rest.
        let skipped = if skipped_checks == 0 {
            vec![]
        } else {
            [vec![OP_0, IF], vec![OP_CHECKPQSIG; skipped_checks], vec![ENDIF]].concat()
        };
        let counted = if skipped_checks == 0 { 0 } else { skipped_checks + 2 };
        let body = [vec![OP_1], skipped, vec![NOP; operations - counted]].concat();
        let result = spend(&push(&body));
        if operations <= MAX_OPS {
            prop_assert_eq!(result, Ok(true));
        } else {
            prop_assert_eq!(interpreter_error(&result), Some(&interpreter::Error::OpCount));
        }
    }

    /// ZIP 273 "Check budget": an input of `L` bytes may run
    /// `min(floor(L / SignatureBytes), MaxInputChecks)` checks with a non-empty signature.
    #[test]
    fn a_spend_may_run_its_check_budget(
        signatures_worth in 0usize..=(MAX_INPUT_SCRIPT_BYTES / SIGNATURE_BYTES),
        offset in prop_oneof![Just(-1isize), Just(0), -40isize..=40],
        over_budget in prop_oneof![Just(0isize), Just(1), -2isize..=2],
    ) {
        // An input about `signatures_worth` signatures long, and a number of checks near
        // its budget. The shortest input below, with the most checks, is under 1,100 bytes.
        let length = (signatures_worth * SIGNATURE_BYTES)
            .saturating_add_signed(offset)
            .clamp(1_100, MAX_INPUT_SCRIPT_BYTES);
        let budget = (length / SIGNATURE_BYTES).min(MAX_INPUT_CHECKS);
        let checks = budget.saturating_add_signed(over_budget);

        // One-byte signatures, the first check's on top, then a body that checks each one
        // and drops the padding.
        let signatures: Vec<u8> = (0..checks).flat_map(|_| push(&[0xaa])).collect();
        let body = |padding: usize| {
            let mut body = Vec::new();
            for _ in 0..checks {
                body.extend(push(&[0x11; 40]));
                body.push(OP_CHECKPQSIGVERIFY);
            }
            body.extend(vec![DROP; padding]);
            body.push(OP_1);
            body
        };
        let input = input_of_length(length, &signatures, body)
            .expect("an input of this length can be built");
        prop_assert_eq!(input.len(), length);

        let result = spend(&input);
        if checks <= budget {
            prop_assert_eq!(result, Ok(true));
        } else {
            prop_assert_eq!(
                interpreter_error(&result),
                Some(&interpreter::Error::PqCheckBudget)
            );
        }
    }

    /// ZIP 273 "Input script" and rule 4 of "Evaluation": an argument, and an item the
    /// body pushes, must use the shortest push for its payload.
    #[test]
    fn only_the_shortest_push_is_accepted(payload in arb_payload()) {
        let encodings = push_encodings(&payload);
        for (index, encoding) in encodings.iter().enumerate() {
            let shortest = index == 0;

            let argument = [encoding.clone(), push(&[DROP, OP_1])].concat();
            let result = spend(&argument);
            if shortest {
                prop_assert_eq!(result, Ok(true), "argument {:02x?}", encoding);
            } else {
                prop_assert_eq!(result, Err(Error::PushEncoding), "argument {:02x?}", encoding);
            }

            let body = push(&[encoding.clone(), vec![DROP, OP_1]].concat());
            let result = spend(&body);
            if shortest {
                prop_assert_eq!(result, Ok(true), "body push {:02x?}", encoding);
            } else {
                prop_assert_eq!(
                    interpreter_error(&result),
                    Some(&interpreter::Error::MinimalData),
                    "body push {:02x?}", encoding
                );
            }
        }
    }

    /// Rule 5 of ZIP 273 "Evaluation": the item `IF` or `NOTIF` takes is empty or `0x01`.
    #[test]
    fn if_takes_only_an_empty_item_or_one(
        item in prop_oneof![
            Just(vec![]),
            Just(vec![1]),
            proptest::collection::vec(any::<u8>(), 1..=4),
        ],
        opcode in prop_oneof![Just(IF), Just(NOTIF)],
    ) {
        let input = [push(&item), push(&[opcode, OP_1, ELSE, OP_1, ENDIF])].concat();
        let result = spend(&input);
        if item.is_empty() || item == [1] {
            prop_assert_eq!(result, Ok(true));
        } else {
            prop_assert_eq!(interpreter_error(&result), Some(&interpreter::Error::PqMinimalIf));
        }
    }
}
