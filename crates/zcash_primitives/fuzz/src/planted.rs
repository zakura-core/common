//! Planted bugs: deliberate mistakes in the reference, switched on by `PQ_FUZZ_PLANT`, that
//! prove each target can fail. A run with one of these set must stop with a disagreement;
//! `pq_fuzz_tool controls` times how long each takes.
//!
//! Every one weakens or changes the reference, never the code under test.

use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    /// The PQ signature context leaves out the input's `nSequence`.
    DigestDropSequence,
    /// The transparent effects digest leaves out `lock_time`.
    DigestDropLockTime,
    /// The PQ signature context leaves out the input's index among the PQ inputs.
    DigestDropIndex,
    /// `pq_spent_outputs_digest` hashes no coins.
    DigestDropSpentCoins,
    /// Signatures are checked (and made) under an empty context instead of `ZcashT`.
    ContextEmpty,
    /// An argument may be one byte longer than `MaxArgumentBytes`.
    ArgumentLimitPlusOne,
    /// An input script may be one byte longer than `MaxInputScriptBytes`.
    InputLimitPlusOne,
    /// A body may run 202 operations.
    OperationLimitPlusOne,
    /// The check budget is one larger than `floor(L / SignatureBytes)`.
    BudgetPlusOne,
    /// `IF` takes any argument, not only an empty item or `0x01`.
    LaxMinimalIf,
    /// The lookup-string reference accepts nonzero Bech32m padding bits.
    AddressLaxPadding,
    /// The lookup-string reference ignores the network of the string.
    AddressAnyNetwork,
}

pub const ALL: &[(&str, Plant)] = &[
    ("digest_drop_sequence", Plant::DigestDropSequence),
    ("digest_drop_lock_time", Plant::DigestDropLockTime),
    ("digest_drop_index", Plant::DigestDropIndex),
    ("digest_drop_spent_coins", Plant::DigestDropSpentCoins),
    ("context_empty", Plant::ContextEmpty),
    ("argument_limit_plus_one", Plant::ArgumentLimitPlusOne),
    ("input_limit_plus_one", Plant::InputLimitPlusOne),
    ("operation_limit_plus_one", Plant::OperationLimitPlusOne),
    ("budget_plus_one", Plant::BudgetPlusOne),
    ("lax_minimal_if", Plant::LaxMinimalIf),
    ("address_lax_padding", Plant::AddressLaxPadding),
    ("address_any_network", Plant::AddressAnyNetwork),
];

/// The planted bug this process runs with, if any. An unknown name stops the process, so a
/// typo cannot turn a control run into a clean one.
pub fn active() -> Option<Plant> {
    static ACTIVE: OnceLock<Option<Plant>> = OnceLock::new();
    *ACTIVE.get_or_init(|| {
        let name = std::env::var("PQ_FUZZ_PLANT").ok()?;
        if name.is_empty() {
            return None;
        }
        match ALL.iter().find(|(n, _)| *n == name) {
            Some((_, plant)) => Some(*plant),
            None => panic!("unknown PQ_FUZZ_PLANT {name:?}"),
        }
    })
}

pub fn is(plant: Plant) -> bool {
    active() == Some(plant)
}

pub fn name() -> Option<&'static str> {
    let plant = active()?;
    ALL.iter().find(|(_, p)| *p == plant).map(|(n, _)| *n)
}
