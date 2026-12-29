//! Exercise the wallet directly so a reader failure cannot satisfy a wallet expectation.
use super::{Evaluation, RuleMutation};
use crate::{
    Check,
    cases::{BundleShapes, InputChange, TransactionCase},
    input::Input,
    production::compare_builder,
    random_bytes,
};

/// Select one input change that exposes the mistake, or use a valid transaction as is.
fn wallet_expectation(change: RuleMutation) -> Option<(Option<InputChange>, Check)> {
    use InputChange as Edit;
    use RuleMutation::*;
    Some(match change {
        // The wallet receives structured fields, returns no authorization digest and
        // exposes a signing digest only for withdrawals, which spend no transparent coins.
        AnyOddTag | AuthDropsAnchor | AuthDropsApproval | SighashDropsCoins => return None,
        IdDropsMemos | IdIgnoresPayloadOrder => (None, Check::BuiltTxId),
        SighashNamesOldBundle => (None, Check::WithdrawalDigest),
        SignatureOmitsPosition | SharedSignsAlone => (None, Check::InputDigests),
        FeeRoundsEachPool => (Some(Edit::AddCoins), Check::FeeQuote),
        LaterSharedScript => (Some(Edit::ShareLaterScript), Check::FeeQuote),
        OneNullifierSet => (Some(Edit::AddOrchard), Check::IllegalBuild),
        ExtraDelta => (Some(Edit::ForeignDelta), Check::BuiltEncoding),
        WithdrawalPaysLegacyToo => (Some(Edit::ExtraLegacyOutput), Check::BuiltEncoding),
        PaymentSpendsOrchard => (Some(Edit::AddOrchard), Check::WalletBuild),
        UnfundedDelta => (Some(Edit::ImpossibleDelta), Check::WalletBuild),
        EmptyProof => (Some(Edit::EmptyProof), Check::WalletBuild),
        NullifiersPerJoinSplit => (Some(Edit::RepeatAcrossJoinSplits), Check::WalletBuild),
        AnyNullifier => (Some(Edit::NonCanonicalNullifier), Check::WalletBuild),
        ExpiryPlusOne => (Some(Edit::LateExpiry), Check::WalletBuild),
        AnyBranch => (Some(Edit::EarlierBranch), Check::WalletBuild),
        SwitchTakesCoins => (Some(Edit::AddCoins), Check::WalletBuild),
        MixedShapes => (Some(Edit::OtherJoinSplit), Check::WalletBuild),
        WithdrawalWithoutFee => (Some(Edit::WithdrawalWithoutFee), Check::WalletBuild),
        NegativeOrchard => (Some(Edit::OrchardTakesValue), Check::WalletBuild),
    })
}

#[test]
fn wallet_detects_mutations_independently() {
    let shapes = BundleShapes::default();
    for &change in RuleMutation::ALL {
        let Some((edit, expected)) = wallet_expectation(change) else {
            continue;
        };
        let failure = shapes
            .legal
            .iter()
            .enumerate()
            .find_map(|(index, shape)| {
                let bytes = random_bytes(1, index as u64);
                let mut input = Input::new(&bytes);
                let mut case = TransactionCase::from_shape(shape, &mut input);
                if let Some(edit) = edit {
                    edit.apply(&mut case, &mut input)?;
                }
                let compare =
                    |mutation| compare_builder(Evaluation(mutation), &case.tx, &case.coins);
                compare(None).unwrap_or_else(|err| {
                    panic!("wallet baseline for {change:?} on {shape:?}: {err}")
                });
                compare(Some(change)).err()
            })
            .unwrap_or_else(|| panic!("wallet missed {change:?}"));
        assert_eq!(failure.check, expected, "{change:?}: {failure}");
    }
}
