//! Random JoinSplit shapes and individual edits for each property.
use alloc::vec::Vec;
use proptest::prelude::*;

use crate::hardware_wallet::{ONE_TIME_SUFFIX_BYTES, OneTimeKeyId};

/// The most zatoshis that can exist.
const MAX_MONEY: u64 = 21_000_000 * 100_000_000;

/// The values that a JoinSplit starts from. An input without a value is a dummy.
#[derive(Clone, Debug)]
pub(in super::super::super) struct Shape {
    pub(in super::super::super) seed: u64,
    pub(in super::super::super) inputs: Vec<u64>,
    pub(in super::super::super) outputs: Vec<u64>,
    /// The one-time key that has the notes of the internal scope, if one does.
    pub(in super::super::super) one_time: Option<OneTimeKeyId>,
}

fn arb_value() -> impl Strategy<Value = u64> {
    prop_oneof![
        4 => Just(0),
        1 => Just(1),
        1 => Just(MAX_MONEY),
        1 => Just(i64::MAX as u64),
        1 => Just(u64::MAX),
        3 => 2..=MAX_MONEY,
    ]
}

/// Any number of real inputs, and values at the edges of what the circuit takes.
pub(in super::super::super) fn arb_shape(
    inputs: usize,
    outputs: usize,
) -> impl Strategy<Value = Shape> {
    use proptest::collection::vec;
    (
        any::<u64>(),
        vec(arb_value(), inputs),
        vec(arb_value(), outputs),
        proptest::option::of(any::<[u8; ONE_TIME_SUFFIX_BYTES]>().prop_map(OneTimeKeyId)),
    )
        .prop_map(|(seed, inputs, outputs, one_time)| Shape {
            seed,
            inputs,
            outputs,
            one_time,
        })
}

/// One thing to change in an honest JoinSplit. Each index is taken modulo the number of
/// notes, and each byte or level modulo the number of those.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super::super) enum Edit {
    Nothing,
    /// The note of an input has one more or one less zatoshi than the one in the tree.
    InputValue(usize),
    /// The note of an input has another `rho`, and so another nullifier.
    InputRho(usize),
    /// The note of an input has another `rseed`.
    InputSeed(usize),
    /// The note of an input is at an address of another wallet, and is in the tree.
    InputOwner(usize),
    /// The input says that its address is under the other viewing key of the wallet.
    InputScope(usize),
    /// The circuit is told that the internal key stands where a one-time key does, or the
    /// other way around.
    SecondKey,
    /// The circuit is told another one-time key, by a byte of what names it.
    OneTimeKey(usize),
    /// The path of an input starts elsewhere. The circuit is told the root that it leads to.
    Position(usize, u32),
    /// One sibling on the path of an input differs, and the circuit receives the root.
    Sibling(usize, usize),
    /// The same two, where the circuit still receives the original anchor.
    ForgedPosition(usize, u32),
    ForgedSibling(usize, usize),
    /// The note of an output has another `rho` than the nullifier at its index.
    OutputRho(usize),
    /// Two inputs spend one note. The statement permits it, and the checks around it do not.
    SameNote,
    /// Part of the viewing key, `ak`, `nk` or `rivk_ext`, is another wallet's.
    Key(usize),
    /// A public input is one more than the witness exposes, by column and row.
    Public(usize, usize),
}

/// A strategy for each kind of edit.
pub(in super::super::super) fn arb_edits() -> Vec<BoxedStrategy<Edit>> {
    let index = || 0..10usize;
    let bit = || (index(), 0..u32::BITS);
    let level = || (index(), 0..32usize);
    vec![
        Just(Edit::Nothing).boxed(),
        index().prop_map(Edit::InputValue).boxed(),
        index().prop_map(Edit::InputRho).boxed(),
        index().prop_map(Edit::InputSeed).boxed(),
        index().prop_map(Edit::InputOwner).boxed(),
        index().prop_map(Edit::InputScope).boxed(),
        Just(Edit::SecondKey).boxed(),
        (0..ONE_TIME_SUFFIX_BYTES)
            .prop_map(Edit::OneTimeKey)
            .boxed(),
        bit().prop_map(|(i, bit)| Edit::Position(i, bit)).boxed(),
        level()
            .prop_map(|(i, level)| Edit::Sibling(i, level))
            .boxed(),
        bit()
            .prop_map(|(i, bit)| Edit::ForgedPosition(i, bit))
            .boxed(),
        level()
            .prop_map(|(i, level)| Edit::ForgedSibling(i, level))
            .boxed(),
        index().prop_map(Edit::OutputRho).boxed(),
        Just(Edit::SameNote).boxed(),
        (0..3usize).prop_map(Edit::Key).boxed(),
        (0..3usize, 0..16usize)
            .prop_map(|(column, row)| Edit::Public(column, row))
            .boxed(),
    ]
}
