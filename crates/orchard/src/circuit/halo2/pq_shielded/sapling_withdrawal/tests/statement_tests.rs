use super::*;
use crate::pq_shielded::testing::checked_verdict;

/// Whose keys a withdrawal is under.
#[derive(Clone, Copy, Debug)]
enum Holder {
    Child,
    SpendingKey,
    /// Only `ask` is known, so the limit applies.
    Exported,
}

/// The constraints take a withdrawal of any two notes exactly if its key is derived or it
/// stays under the limit, and refuse it if one of its public inputs is false.
#[test]
fn the_constraints_take_a_withdrawal_exactly_if_it_is_true() {
    use super::super::super::testing::{agree, arb_closed_value, on_random_claims};
    use proptest::{array::uniform2, prelude::*};

    let key = recovery_key();
    let holders = [Holder::Child, Holder::SpendingKey, Holder::Exported];
    // How much the limit is above the total, and a public input that is one too many.
    let limits = || prop_oneof![Just(0), Just(-1), -1000..1000i64];
    let row = || (prop::sample::select(vec![0, 2]), 0..16usize).prop_map(Some);
    let withdrawals = holders.into_iter().flat_map(|holder| {
        let values = || uniform2(arb_closed_value());
        [
            (values(), Just(holder), limits(), Just(None)).boxed(),
            (values(), Just(holder), Just(0), row()).boxed(),
        ]
    });
    on_random_claims(
        5,
        withdrawals.collect(),
        |(mut values, holder, above, edit)| {
            if edit.is_some() {
                // Without a value in the withdrawal, any anchor will do.
                values[0] = values[0].max(1);
            }
            let keys = match holder {
                Holder::Child => child_keys(),
                Holder::SpendingKey => spending_key_keys(),
                Holder::Exported => {
                    let mut keys = child_keys();
                    keys.authority = SpendAuthority::Underived(keys.authority.ask().1);
                    keys
                }
            };
            let (circuit, mut instance) = fixture_with(keys, values, |_| {}, |_| {});
            let total = values[0] + values[1];
            let limit = total.saturating_add_signed(above);
            instance.pre_quantum_spend_limit = limit;
            let mut columns = instance.to_halo2_instance();
            if let Some((column, row)) = edit {
                // The last public input of the first column is the limit.
                let rows = columns[column].len() - usize::from(column == 0);
                columns[column][row % rows] += Fp::ONE;
            }
            let holds = edit.is_none() && (!matches!(holder, Holder::Exported) || total <= limit);
            let bits = key.witness_bits(&circuit, limit).unwrap();
            let verdict = hinoki::testing::CircuitChecker::new(&key.key).check(
                &circuit,
                &instance_refs(&columns),
                &bits,
            );
            let claim = holds
                .then_some(())
                .ok_or_else(|| "a false withdrawal".into());
            agree(&checked_verdict(verdict), &claim)
        },
    );
}

/// Mutates assigned values. The hashes of the keys and of each leaf are in the
/// binary relation, so this checks both relations.
#[test]
fn rejects_every_sampled_assignment_mutation() {
    use super::super::super::testing::{Statement, coverage::Coverage};

    let (circuit, instance) = fixture(FIXTURE_INPUTS);
    let key = recovery_key();
    let statement = Statement {
        key: &key.key,
        row_log: row_log(NOTES, NOTES),
        circuit: &circuit,
        instance: instance.to_halo2_instance(),
        inputs: key
            .witness_bits(&circuit, instance.pre_quantum_spend_limit)
            .unwrap(),
        adapter: (),
    };
    let report = statement.check_mutations(16, |_, _, _| {});
    report.assert_coverage(Coverage {
        rejected_sites: &[
            "bound word",
            "complement limb",
            "computed root limb",
            "decomposition bit",
            "digit",
            "foreign carry",
            "foreign limb",
            "hold",
            "limb carry",
            "nullifier limb",
            "offset signed balance",
            "quotient limb",
            "remainder limb",
            "running sum",
            "selects this point",
        ],
        partially_rejected_sites: &[],
        accepted_sites: &[],
        untested_sites: &[],
    });
}
