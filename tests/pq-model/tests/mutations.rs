//! Each deliberately incorrect calculation must disagree for the intended reason.

#[cfg(feature = "histories")]
mod support;

use zakura_pq_model::{
    Check, CoverageReport, Failure,
    cases::BundleShapes,
    every_change, every_shape,
    mutations::RuleMutation,
    random_bytes,
    reference::{Transaction, decode::Malformed, rules::Rule},
};

fn first_disagreement(change: RuleMutation) -> Option<Failure> {
    let seed = 1;
    let mutation = Some(change);
    if let Err(failure) = every_shape(seed, mutation) {
        return Some(failure);
    }
    if let Err(failure) = every_change(seed, mutation) {
        return Some(failure);
    }
    let mut report = CoverageReport::new(mutation);
    let shapes = BundleShapes::default();
    (0..40_000).find_map(|index| {
        report
            .check_bytes(&random_bytes(seed, index), &shapes)
            .err()
    })
}

#[test]
fn every_mutation_changes_the_expected_result() {
    use RuleMutation::*;
    assert_eq!(RuleMutation::ALL.len(), 25);
    for &change in RuleMutation::ALL {
        let failure = first_disagreement(change).unwrap_or_else(|| panic!("missed {change:?}"));
        let case = &failure.case;
        let bytes = case.encode();
        CoverageReport::default()
            .check(case)
            .unwrap_or_else(|err| panic!("baseline for {change:?}: {err}"));
        let repeated = CoverageReport::new(Some(change)).check(case).unwrap_err();
        assert_eq!(bytes, case.encode());
        assert_eq!(failure.disagreement, repeated.disagreement);
        // A relaxed rule must be the only reason the unmodified reader rejects this case.
        let rejected_by = match change {
            PaymentSpendsOrchard | SwitchTakesCoins | WithdrawalPaysLegacyToo => {
                Some(Rule::Bundles)
            }
            EmptyProof => Some(Rule::Proofs),
            NullifiersPerJoinSplit => Some(Rule::DuplicateNullifier),
            AnyNullifier => Some(Rule::NonCanonical),
            ExpiryPlusOne => Some(Rule::Expiry),
            AnyBranch => Some(Rule::Branch),
            MixedShapes => Some(Rule::Shape),
            WithdrawalWithoutFee => Some(Rule::Withdrawal),
            NegativeOrchard => Some(Rule::Amount),
            ExtraDelta => Some(Rule::Balance),
            AnyOddTag => {
                assert_eq!(Transaction::decode(&bytes), Err(Malformed::Tag));
                None
            }
            _ => None,
        };
        if let Some(rule) = rejected_by {
            assert_eq!(
                Transaction::decode(&bytes).unwrap().broken_rules(),
                [rule].into(),
                "{change:?}"
            );
        }
        let expected = match change {
            IdDropsMemos | IdIgnoresPayloadOrder => Check::TxId,
            AuthDropsAnchor | AuthDropsApproval => Check::AuthDigest,
            SighashDropsCoins | SighashNamesOldBundle | UnfundedDelta => Check::PaymentDigest,
            SignatureOmitsPosition | SharedSignsAlone => Check::InputDigests,
            FeeRoundsEachPool => Check::MinimumFee,
            LaterSharedScript => Check::TransactionRules,
            OneNullifierSet => Check::UnexpectedAcceptance([Rule::DuplicateNullifier].into()),
            _ => Check::UnexpectedRefusal,
        };
        assert_eq!(
            failure.disagreement.check, expected,
            "{change:?}: {failure}"
        );
        println!("{}: {}", change.name(), failure.disagreement);
    }
    #[cfg(feature = "histories")]
    support::report(
        "transaction-mistakes.json",
        RuleMutation::ALL
            .iter()
            .map(|m| m.name())
            .collect::<Vec<_>>(),
    );
}
