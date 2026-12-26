//! A coordinator receives copies of the same proposal in arbitrary order.
use super::*;
use alloc::collections::BTreeSet;

#[derive(Clone, Copy, Debug)]
enum Step {
    Reply(usize),
    Refuse,
    Reparse,
    Finalize,
    Extract,
}

fn steps() -> impl Strategy<Value = Vec<Step>> {
    let step = prop_oneof![
        4 => (0usize..3).prop_map(Step::Reply),
        1 => Just(Step::Refuse),
        1 => Just(Step::Reparse),
        2 => Just(Step::Finalize),
        1 => Just(Step::Extract),
    ];
    proptest::collection::vec(step, 1..=12)
}

#[derive(Default)]
struct Model {
    signers: BTreeSet<Vec<u8>>,
    finalized: bool,
}

impl Model {
    fn check(&self, section: &Bundle, coins: &[PqTxOut]) {
        assert_eq!(
            section.check_shared_authorization(BranchId::Nu9, 0),
            Ok(PqSighashVariant::Shared)
        );
        let section_coins: Vec<PqTxOut> =
            section.coins().into_iter().map(|(_, coin)| coin).collect();
        assert_eq!(section_coins, coins);
        let inputs = section.inputs();
        let actual: BTreeSet<_> = inputs[0].partial_signatures().keys().cloned().collect();
        assert_eq!(actual, self.signers);
        for (index, input) in inputs.iter().enumerate() {
            if index > 0 {
                assert!(input.partial_signatures().is_empty());
            }
            assert_eq!(input.input_script().is_some(), self.finalized);
            if let Some(script) = input.input_script() {
                assert_eq!(script.0.0.is_empty(), index > 0);
            }
        }
    }
}

fn proposal(threshold: bool, count: usize) -> (PcztParts<LocalNetwork>, Vec<PqTxOut>) {
    if !threshold {
        return shared_pczt(count);
    }
    let policy = two_of_three();
    let coins = alloc::vec![threshold_coin(); count];
    let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
    for (index, coin) in coins.iter().enumerate() {
        builder
            .add_transparent_pq_threshold_input::<Infallible>(
                &policy,
                OutPoint::new([4; 32], index as u32),
                *coin,
            )
            .unwrap();
    }
    builder.share_pq_authorization().unwrap();
    pay_change(&mut builder, &coins);
    (pczt_of_builder(builder), coins)
}

fn exercise(threshold: bool, count: usize, steps: &[Step], case: &mut Case) {
    let (proposal, coins) = proposal(threshold, count);
    let keys: &[u8] = if threshold { &COSIGNERS } else { &[KEY] };
    let required = if threshold { 2 } else { 1 };
    let tx = effects(&proposal);
    let mut model = Model::default();
    let mut section = proposal.pq_transparent.clone().unwrap();
    let replies: Vec<_> = keys
        .iter()
        .map(|seed| {
            let mut signer = copy(&proposal);
            let requests = sign_with(&mut signer, &[*seed]);
            assert_eq!(requests.len(), 1);
            assert_eq!(requests[0].pq_input(), 0);
            signer.pq_transparent.unwrap()
        })
        .collect();

    if threshold {
        let mut duplicate = replies[0].clone().merge(replies[0].clone()).unwrap();
        case.expect(
            "duplicate",
            "Receiving the same reply twice cannot finalize a two-of-three payment.",
            &format!("{count} coins, one distinct signer. Finalization succeeded"),
            false,
            duplicate.finalize_spends(&tx).is_ok(),
        );
    }

    // Always finish even a short sequence. The extra reply after finalization
    // restores metadata, which the next finalization must clear again.
    let finish = [
        Step::Reply(0),
        Step::Reply(1),
        Step::Finalize,
        Step::Reply(0),
        Step::Reparse,
        Step::Finalize,
        Step::Extract,
    ];
    let start = [Step::Refuse, Step::Finalize, Step::Extract];
    let mut expected = Vec::new();
    let mut observed = Vec::new();
    for &step in start.iter().chain(steps).chain(&finish) {
        let before = section.clone();
        let installed = model.finalized.then(|| scripts(&before));
        match step {
            Step::Reply(which) => {
                let signer = which % keys.len();
                let reply = &replies[signer];
                section = before.clone().merge(reply.clone()).unwrap();
                assert_eq!(section, reply.clone().merge(before).unwrap());
                assert_eq!(section, section.clone().merge(reply.clone()).unwrap());
                model.signers.insert(pq_public(keys[signer]).0.to_vec());
            }
            Step::Refuse => {
                let result = section.sign(&tx, |_| Err(()));
                if model.finalized || model.signers.len() >= required {
                    result.unwrap();
                } else {
                    assert_matches!(result, Err(SignerError::Signer(())));
                }
                assert_eq!(section, before);
            }
            Step::Reparse => {
                section = reparse(&section);
                assert_eq!(section, before);
            }
            Step::Finalize => {
                let result = section.finalize_spends(&tx);
                if model.finalized || model.signers.len() >= required {
                    result.unwrap();
                    model.signers.clear();
                    model.finalized = true;
                    for input in section.inputs() {
                        assert!(input.body().is_none() && input.key_origins().is_empty());
                    }
                } else {
                    assert!(result.is_err());
                    assert_eq!(section, before);
                }
            }
            Step::Extract => {
                section
                    .check_shared_authorization(proposal.consensus_branch_id, 0)
                    .unwrap();
                if model.finalized {
                    let mut parts = copy(&proposal);
                    parts.pq_transparent = Some(section.clone());
                    let payment = round_trip(&extract(&parts));
                    payment.check_v7_transaction_rules().unwrap();
                    assert_verifies(&payment, &[], &coins);
                } else {
                    assert_matches!(
                        section.extract(),
                        Err(TxExtractorError::MissingInputScript(0))
                    );
                }
            }
        }
        model.check(&section, &coins);
        if let Some(installed) = installed {
            assert_eq!(scripts(&section), installed);
        }
        expected.push(model.signers.len());
        observed.push(section.inputs()[0].partial_signatures().len());
    }
    let (id, claim) = if threshold {
        (
            "threshold",
            "In two-of-three signing, the pending signature count matches the distinct signers at each step.",
        )
    } else {
        (
            "single",
            "In single-key signing, the pending signature count matches the distinct signers at each step.",
        )
    };
    case.expect(
        id,
        claim,
        &format!("{count} coins. Pending signatures after each step, cleared at finalization"),
        format!("{expected:?}"),
        format!("{observed:?}"),
    );
}

#[test]
fn signing_sequence() {
    check((2usize..=4, steps()), 1, |(count, steps), case| {
        exercise(false, count, &steps, case);
        exercise(true, count, &steps, case);
    });
}
