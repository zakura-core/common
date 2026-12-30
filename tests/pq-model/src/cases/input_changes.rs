//! Changes that break one rule each, in most transactions.

use super::{field_order, settle};
use crate::{cases::TransactionCase, input::Input as Bytes, reference::*};

macro_rules! listed {
    ($(#[$doc:meta])* $name:ident { $($(#[$item:meta])* $variant:ident,)+ }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum $name {
            $($(#[$item])* $variant,)+
        }

        impl $name {
            pub const ALL: &[Self] = &[$(Self::$variant),+];
        }
    };
}

listed! {
    /// A change to the fields of a transaction or to its coins.
    InputChange {
        EarlierBranch,
        LateExpiry,
        GreatestExpiry,
        AddSapling,
        AddOrchard,
        AddCoins,
        DropTransparent,
        ExtraLegacyOutput,
        ExtraPqOutput,
        ExtraInput,
        NoJoinSplits,
        OtherJoinSplit,
        FewerInputs,
        NoOrchardSpends,
        RepeatInJoinSplit,
        RepeatAcrossJoinSplits,
        RepeatInOrchard,
        RepeatInSapling,
        NonCanonicalNullifier,
        NonCanonicalOrchardNullifier,
        NonCanonicalCommitment,
        GreatNullifier,
        OrchardTakesValue,
        OrchardAboveAllMoney,
        JoinSplitAboveAllMoney,
        OutputAboveAllMoney,
        NegativeOutput,
        PoolAboveAllMoney,
        FeeOffByOne,
        NegativeFee,
        DeltaOffByOne,
        ForeignDelta,
        DeltaOfOtherVariant,
        DropDelta,
        EmptyProof,
        EmptyOrchardProof,
        EmptyApproval,
        MissingProof,
        WithdrawalWithoutFee,
        WithdrawalPaysNothing,
        NullPrevout,
        RepeatPrevout,
        PrevoutOfOtherKind,
        OutputsAboveAllMoney,
        ImpossibleDelta,
        LongestScript,
        ScriptTooLong,
        ShareOne,
        ShareWithLegacy,
        ShareSequences,
        ShareEmptyScript,
        ShareLaterScript,
        MissingCoin,
        ExtraCoin,
        CoinOffByOne,
        CoinOfOtherLock,
    }
}

fn pick<'a, T>(list: &'a mut [T], bytes: &mut Bytes<'_>) -> Option<&'a mut T> {
    let index = bytes.below(list.len());
    list.get_mut(index)
}

fn input(byte: u8) -> Input {
    Input {
        prevout: [byte; 36],
        sequence: 0,
        script: vec![],
    }
}

fn coin(value: i64, byte: u8) -> PqCoin {
    PqCoin {
        value,
        commitment: [byte; 32],
    }
}

impl InputChange {
    /// Applies it. `None` if the transaction has no place for it.
    pub fn apply(self, case: &mut TransactionCase, bytes: &mut Bytes<'_>) -> Option<()> {
        let TransactionCase { tx, coins, .. } = case;
        let transparent = tx.delta(TRANSPARENT.0);
        let fee = tx.delta(FEE.0).saturating_neg();
        let byte = bytes.u8();
        match self {
            Self::EarlierBranch => tx.branch = NU8,
            Self::LateExpiry => tx.expiry = MAX_EXPIRY + 1,
            Self::GreatestExpiry => tx.expiry = u32::MAX,
            Self::AddSapling => {
                tx.sapling = Some(Sapling {
                    root: [byte; 32],
                    nullifiers: [[1; 32], [2; 32]],
                    proof: vec![1],
                });
            }
            Self::AddOrchard => {
                tx.orchard = Some(Orchard {
                    spends: vec![Spend {
                        nullifiers: std::array::from_fn(|i| [i as u8; 32]),
                        balance: i64::from(byte),
                    }],
                    anchor: [byte; 32],
                    proofs: vec![vec![1]],
                });
                settle(tx, transparent, fee);
            }
            Self::AddCoins => {
                let bundle = tx.transparent.get_or_insert_default();
                bundle.pq_inputs.push(input(byte));
                coins.pq.push(coin(i64::from(byte), byte));
                settle(tx, transparent.checked_add(byte.into())?, fee);
            }
            Self::DropTransparent => {
                tx.transparent.take()?;
                *coins = Coins::default();
                settle(tx, 0, fee);
            }
            Self::ExtraLegacyOutput => {
                let bundle = tx.transparent.get_or_insert_default();
                bundle.outputs.push(LegacyOutput {
                    value: 0,
                    script: vec![byte],
                });
            }
            Self::ExtraPqOutput => {
                let bundle = tx.transparent.get_or_insert_default();
                bundle.pq_outputs.push(coin(0, byte));
            }
            Self::ExtraInput => {
                let bundle = tx.transparent.get_or_insert_default();
                bundle.inputs.push(input(byte));
                coins.legacy.push(LegacyOutput {
                    value: 0,
                    script: vec![],
                });
            }
            Self::NoJoinSplits => {
                let bundle = tx.ironwood.as_mut()?;
                bundle.joinsplits.clear();
                bundle.proofs.clear();
                // What is left has to balance, or two rules would be broken.
                tx.deltas.clear();
                if transparent > 0 {
                    tx.deltas = vec![(TRANSPARENT, transparent), (FEE, -transparent)];
                }
            }
            Self::OtherJoinSplit => {
                let bundle = tx.ironwood.as_mut()?;
                let joinsplit = pick(&mut bundle.joinsplits, bytes)?;
                let shapes = [
                    (10, 2),
                    (2, 2),
                    (5, 5),
                    (2, 5),
                    (5, 2),
                    (1, 1),
                    (0, 0),
                    (10, 5),
                ];
                let (inputs, outputs) = shapes[bytes.below(shapes.len())];
                let output = joinsplit.outputs.first()?.clone();
                joinsplit.outputs.resize(outputs, output);
                let used = joinsplit.nullifiers.len();
                joinsplit.nullifiers.truncate(inputs);
                (joinsplit.nullifiers).extend((used..inputs).map(|i| [i as u8 + 1; 32]));
            }
            Self::FewerInputs => {
                let joinsplit = pick(&mut tx.ironwood.as_mut()?.joinsplits, bytes)?;
                joinsplit.nullifiers.pop()?;
            }
            Self::NoOrchardSpends => {
                tx.orchard = Some(Orchard {
                    spends: vec![],
                    anchor: [byte; 32],
                    proofs: vec![],
                });
                settle(tx, transparent, fee);
            }
            Self::RepeatInJoinSplit => {
                let joinsplit = pick(&mut tx.ironwood.as_mut()?.joinsplits, bytes)?;
                let last = joinsplit.nullifiers.len().checked_sub(1)?;
                joinsplit.nullifiers[last] = joinsplit.nullifiers[bytes.below(last)];
            }
            Self::RepeatAcrossJoinSplits => {
                let [first, .., last] = &mut tx.ironwood.as_mut()?.joinsplits[..] else {
                    return None;
                };
                let nullifier = *pick(&mut first.nullifiers, bytes)?;
                *pick(&mut last.nullifiers, bytes)? = nullifier;
            }
            Self::RepeatInOrchard => {
                let spends = &mut tx.orchard.as_mut()?.spends;
                let nullifier = spends.first()?.nullifiers[0];
                spends.last_mut()?.nullifiers[ORCHARD_INPUTS - 1] = nullifier;
            }
            Self::RepeatInSapling => {
                let nullifiers = &mut tx.sapling.as_mut()?.nullifiers;
                nullifiers[0] = nullifiers[1];
            }
            Self::NonCanonicalNullifier => {
                let joinsplit = pick(&mut tx.ironwood.as_mut()?.joinsplits, bytes)?;
                *pick(&mut joinsplit.nullifiers, bytes)? = field_order();
            }
            Self::NonCanonicalOrchardNullifier => {
                let spend = pick(&mut tx.orchard.as_mut()?.spends, bytes)?;
                *pick(&mut spend.nullifiers, bytes)? = field_order();
            }
            Self::NonCanonicalCommitment => {
                let joinsplit = pick(&mut tx.ironwood.as_mut()?.joinsplits, bytes)?;
                pick(&mut joinsplit.outputs, bytes)?.cmx = field_order();
            }
            Self::GreatNullifier => {
                let joinsplit = pick(&mut tx.ironwood.as_mut()?.joinsplits, bytes)?;
                *pick(&mut joinsplit.nullifiers, bytes)? = [0xff; 32];
            }
            Self::OrchardTakesValue => {
                pick(&mut tx.orchard.as_mut()?.spends, bytes)?.balance = -1;
                settle(tx, transparent, fee);
            }
            Self::OrchardAboveAllMoney => {
                let [first, second, ..] = &mut tx.orchard.as_mut()?.spends[..] else {
                    return None;
                };
                // Together they are worth all money, so only one amount is wrong.
                (first.balance, second.balance) = (MAX_MONEY + 1, -1);
                settle(tx, transparent, fee);
            }
            Self::JoinSplitAboveAllMoney => {
                let [first, .., last] = &mut tx.ironwood.as_mut()?.joinsplits[..] else {
                    return None;
                };
                first.balance = MAX_MONEY + 1;
                last.balance = 0;
                settle(tx, transparent, fee);
            }
            Self::OutputAboveAllMoney => {
                let bundle = tx.transparent.as_mut()?;
                pick(&mut bundle.pq_outputs, bytes)?.value = MAX_MONEY + 1;
            }
            Self::NegativeOutput => {
                let bundle = tx.transparent.as_mut()?;
                pick(&mut bundle.outputs, bytes)?.value = -1;
            }
            Self::PoolAboveAllMoney => {
                for joinsplit in &mut tx.ironwood.as_mut()?.joinsplits {
                    joinsplit.balance = MAX_MONEY;
                }
                let count = tx.ironwood.as_ref()?.joinsplits.len() as i64;
                tx.deltas = vec![(IRONWOOD, count * MAX_MONEY), (FEE, -count * MAX_MONEY)];
            }
            Self::FeeOffByOne => {
                tx.deltas.retain(|(id, _)| *id != FEE);
                tx.deltas.push((FEE, -fee - 1));
            }
            Self::NegativeFee => settle(tx, transparent, -1),
            Self::DeltaOffByOne => {
                let (_, value) = pick(&mut tx.deltas, bytes)?;
                *value = value.saturating_add(if *value == -1 { -1 } else { 1 });
            }
            Self::ForeignDelta => tx.deltas.push(((6, 0), -i64::from(byte) - 1)),
            Self::DeltaOfOtherVariant => {
                let (id, _) = pick(&mut tx.deltas, bytes)?;
                *id = (id.0, id.1 ^ 1);
            }
            Self::DropDelta => {
                let index = bytes.below(tx.deltas.len());
                (index < tx.deltas.len()).then(|| tx.deltas.remove(index))?;
            }
            Self::EmptyProof => match (&mut tx.sapling, &mut tx.ironwood) {
                (Some(bundle), _) => bundle.proof.clear(),
                (None, bundle) => pick(&mut bundle.as_mut()?.proofs, bytes)?.clear(),
            },
            Self::EmptyOrchardProof => pick(&mut tx.orchard.as_mut()?.proofs, bytes)?.clear(),
            Self::EmptyApproval => tx.ironwood.as_mut()?.approval.as_mut()?.clear(),
            Self::MissingProof => {
                tx.ironwood.as_mut()?.proofs.pop()?;
            }
            Self::WithdrawalWithoutFee => {
                tx.sapling.as_ref()?;
                let paid = tx.transparent.as_ref()?.pq_outputs.first()?.value;
                tx.deltas = vec![(TRANSPARENT, -paid), (SAPLING, paid)];
            }
            Self::WithdrawalPaysNothing => {
                tx.sapling.as_ref()?;
                tx.transparent.as_mut()?.pq_outputs.first_mut()?.value = 0;
                tx.deltas = vec![(SAPLING, fee), (FEE, -fee)];
            }
            Self::NullPrevout => {
                let mut null = [0; 36];
                null[32..].fill(0xff);
                let bundle = tx.transparent.as_mut()?;
                let inputs = match byte.is_multiple_of(2) && !bundle.inputs.is_empty() {
                    true => &mut bundle.inputs,
                    false => &mut bundle.pq_inputs,
                };
                pick(inputs, bytes)?.prevout = null;
            }
            Self::RepeatPrevout => {
                let bundle = tx.transparent.as_mut()?;
                let inputs = match bundle.inputs.len() > 1 {
                    true => &mut bundle.inputs,
                    false => &mut bundle.pq_inputs,
                };
                let [first, .., last] = &mut inputs[..] else {
                    return None;
                };
                last.prevout = first.prevout;
            }
            Self::PrevoutOfOtherKind => {
                let bundle = tx.transparent.as_mut()?;
                bundle.pq_inputs.last_mut()?.prevout = bundle.inputs.first()?.prevout;
            }
            Self::OutputsAboveAllMoney => {
                let bundle = tx.transparent.as_mut()?;
                bundle.pq_outputs = vec![coin(MAX_MONEY, 1), coin(1, 2)];
                bundle.has_inputs().then_some(())?;
                // All that the notes can pay, and more than any coins would add.
                settle(tx, 0, fee);
            }
            Self::ImpossibleDelta => {
                let least = -tx.transparent.as_ref()?.created() - 1;
                settle(tx, least.max((-MAX_MONEY).into()) as i64, fee);
            }
            Self::LongestScript | Self::ScriptTooLong => {
                let extra = usize::from(self == Self::ScriptTooLong);
                let bundle = tx.transparent.as_mut().filter(|bundle| !bundle.shared)?;
                bundle.pq_inputs.first_mut()?.script = vec![0x51; 170 * 1024 + extra];
            }
            Self::ShareOne => {
                let bundle = tx.transparent.as_mut()?;
                bundle.pq_inputs.truncate(1);
                bundle.pq_inputs.first_mut()?.script = vec![1, 0x51];
                coins.pq.truncate(1);
                bundle.inputs.clear();
                coins.legacy.clear();
                bundle.shared = true;
                let delta = coins.value() - bundle.created();
                settle(tx, delta as i64, fee);
            }
            Self::ShareWithLegacy => {
                let bundle = tx.transparent.as_mut()?;
                if bundle.inputs.is_empty() || bundle.pq_inputs.is_empty() {
                    return None;
                }
                bundle.shared = true;
            }
            Self::ShareSequences => {
                let bundle = tx.transparent.as_mut()?;
                (bundle.pq_inputs.last_mut().filter(|_| bundle.shared))?.sequence ^= 1;
            }
            Self::ShareEmptyScript => {
                let bundle = tx.transparent.as_mut()?;
                (bundle.pq_inputs.first_mut().filter(|_| bundle.shared))?
                    .script
                    .clear();
            }
            Self::ShareLaterScript => {
                let bundle = tx.transparent.as_mut()?;
                (bundle.pq_inputs.last_mut().filter(|_| bundle.shared))?.script = vec![1, 0x51];
            }
            Self::MissingCoin => {
                coins
                    .pq
                    .pop()
                    .map(|_| ())
                    .or(coins.legacy.pop().map(|_| ()))?;
            }
            Self::ExtraCoin => coins.pq.push(coin(0, byte)),
            Self::CoinOffByOne => match coins.pq.first_mut() {
                Some(coin) => coin.value ^= 1,
                None => coins.legacy.first_mut()?.value ^= 1,
            },
            Self::CoinOfOtherLock => coins.pq.last_mut()?.commitment[0] ^= 1,
        }
        Some(())
    }
}

listed! {
    /// A change to the encoding.
    EncodingChange {
        OtherVersion,
        OtherVersionGroup,
        NoBranch,
        CutLast,
        CutHalf,
        AddByte,
        LongSize,
        RepeatEffects,
        SwapMaps,
        DropAuthorization,
        DropEffects,
        OldVariant,
        OldOrchardVariant,
        OtherFirstBundle,
        MoveAuthorization,
        ZeroDelta,
        AddForeignBundle,
        OtherTag,
        SwitchTag,
        LegacySharedInfo,
        MixedSharedInfo,
        OtherPqScheme,
        EmptyTransparent,
        ShortEffect,
        TrailingEffect,
        TrailingAuthorization,
        FlipBit,
    }
}

impl EncodingChange {
    /// The encoding of `tx` with this change, or without it if there is no place for it.
    pub fn apply(self, tx: &Transaction) -> Vec<u8> {
        self.edited(tx).unwrap_or_else(|| tx.encode())
    }

    fn edited(self, tx: &Transaction) -> Option<Vec<u8>> {
        let mut bytes = tx.encode();
        let (mut effects, mut auth) = tx.entries();
        match self {
            Self::OtherVersion => bytes[0] ^= 1,
            Self::OtherVersionGroup => bytes[4] ^= 1,
            Self::NoBranch => bytes[8..12].fill(0),
            Self::CutLast => {
                bytes.pop();
            }
            Self::CutHalf => bytes.truncate(bytes.len() / 2),
            Self::AddByte => bytes.push(0),
            // The number of deltas, which is small.
            Self::LongSize => {
                let count = bytes[16];
                bytes.splice(16..17, [0xfd, count, 0]);
            }
            Self::FlipBit => {
                // A place that depends on the transaction, so that every field is reached.
                let place = tx.txid();
                let place = u32::from_le_bytes(place[..4].try_into().expect("it has 32"));
                let bit = place as usize % (8 * bytes.len());
                bytes[bit / 8] ^= 1 << (bit % 8);
            }
            // These change the bundle in every map, so that only the bundle is wrong.
            Self::OldVariant => bytes = old_variant(tx, effects.last()?.0)?,
            Self::OldOrchardVariant => bytes = old_variant(tx, ORCHARD)?,
            Self::ZeroDelta => {
                let mut tx = tx.clone();
                tx.deltas.first_mut()?.1 = 0;
                bytes = tx.encode();
            }
            _ => {
                self.edit_maps(tx, &mut effects, &mut auth)?;
                bytes = tx.encode_entries(&effects, &auth);
            }
        }
        Some(bytes)
    }

    fn edit_maps(
        self,
        tx: &Transaction,
        effects: &mut Vec<encode::Entry>,
        auth: &mut Vec<encode::Entry>,
    ) -> Option<()> {
        match self {
            Self::RepeatEffects => effects.push(effects.last()?.clone()),
            Self::SwapMaps => {
                (effects.len() > 1).then(|| effects.reverse())?;
            }
            Self::DropAuthorization => {
                auth.pop()?;
            }
            // The delta keeps its name, since a wrong delta is refused as well.
            Self::OtherFirstBundle => {
                tx.transparent.as_ref()?;
                for map in [effects, auth] {
                    for entry in map.iter_mut().filter(|entry| entry.0 == TRANSPARENT) {
                        entry.0 = (1, 0);
                    }
                }
            }
            Self::MoveAuthorization => auth.last_mut()?.0 = effects.first()?.0,
            Self::DropEffects => {
                effects.pop()?;
            }
            Self::AddForeignBundle => effects.push(((7, 0), vec![1])),
            Self::OtherTag | Self::SwitchTag => {
                let bundle = tx.ironwood.as_ref()?;
                let outputs: usize = bundle.joinsplits.iter().map(|js| js.outputs.len()).sum();
                let commitment = bundle.commitment.map_or(0, |bytes| bytes.len());
                let effects = &mut effects.last_mut()?.1;
                let tag = effects.len() - outputs * PAYLOAD - commitment - 1;
                effects[tag] = match self {
                    Self::OtherTag => 5,
                    _ => effects[tag] ^ 2,
                };
            }
            Self::LegacySharedInfo => {
                (!tx.transparent.as_ref()?.inputs.is_empty()).then_some(())?;
                auth.first_mut()?.1[1] = 1;
            }
            Self::MixedSharedInfo => {
                let bundle = tx.transparent.as_ref()?;
                (bundle.inputs.is_empty() && bundle.pq_inputs.len() > 1).then_some(())?;
                auth.first_mut()?.1[1] ^= 1;
            }
            Self::OtherPqScheme => {
                let bundle = tx.transparent.as_ref()?;
                bundle.pq_outputs.first()?;
                let lock_time = if bundle.has_inputs() { 4 } else { 0 };
                let effects = &mut effects.first_mut()?.1;
                let scheme = effects.len() - lock_time - 33;
                effects[scheme] = 2;
            }
            Self::EmptyTransparent => {
                (tx.transparent.is_none()).then(|| {
                    effects.insert(0, (TRANSPARENT, vec![0; 4]));
                })?;
            }
            Self::ShortEffect => {
                effects.last_mut()?.1.pop()?;
            }
            Self::TrailingEffect => effects.last_mut()?.1.push(0),
            Self::TrailingAuthorization => auth.last_mut()?.1.push(0),
            _ => return None,
        }
        Some(())
    }
}

/// The encoding of `tx` with one of its bundles named as an ordinary one.
fn old_variant(tx: &Transaction, bundle: Id) -> Option<Vec<u8>> {
    let mut tx = tx.clone();
    let (mut effects, mut auth) = tx.entries();
    effects.iter().find(|entry| entry.0 == bundle)?;
    let deltas = tx.deltas.iter_mut().map(|entry| &mut entry.0);
    let entries = effects
        .iter_mut()
        .chain(&mut auth)
        .map(|entry| &mut entry.0);
    for id in deltas.chain(entries).filter(|id| **id == bundle) {
        id.1 = 0;
    }
    Some(tx.encode_entries(&effects, &auth))
}
