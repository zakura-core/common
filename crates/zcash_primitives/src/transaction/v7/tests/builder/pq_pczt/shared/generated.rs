//! The quick suite and longer runs use identical strategies and assertions.
mod evidence;
mod lifecycle;

use evidence::{Case, Run};

use super::*;
use proptest::{
    prelude::*,
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_protocol::encoding::CompactSize;

fn check<S: Strategy>(strategy: S, default_cases: u32, property: impl Fn(S::Value, &mut Case)) {
    let seed = std::env::var("PQ_TEST_SEED").map_or(0, |s| s.parse::<u64>().unwrap());
    let cases = std::env::var("PQ_TEST_CASES").map_or(default_cases, |s| s.parse().unwrap());
    assert!(cases > 0);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &seed.to_le_bytes().repeat(4));
    let thread = std::thread::current();
    let name = thread.name().unwrap_or("generated");
    let mut runner = TestRunner::new_with_rng(config, rng);
    let evidence = Run::default();
    if let Err(error) = runner.run(&strategy, |example| {
        evidence.record(|case| property(example, case));
        Ok(())
    }) {
        panic!(
            "{error}\nReplay: python3 scripts/pq_eval.py explore --seed {seed} --cases {cases} --property {name}"
        );
    }
    evidence.finish(name, Some(seed), cases);
    std::println!("{name}: {cases} cases passed with seed {seed}");
}

#[test]
fn eligibility() {
    check(
        (NU8..=NU9, proptest::collection::vec(any::<bool>(), 0..8)),
        32,
        |(height, choices), case| {
            let seeds: Vec<_> = choices
                .iter()
                .map(|&other| if other { OTHER_KEY } else { KEY })
                .collect();
            let mut builder = Builder::new(nu9_network(), height.into(), standard(None));
            add_inputs(&mut builder, &seeds, Keys::External);
            let same_key = seeds.windows(2).all(|w| w[0] == w[1]);
            let expected = height >= NU9 && seeds.len() >= 2 && same_key;
            let upgrade = if height == NU9 { "NU9" } else { "NU8" };
            let locks = match seeds.len() {
                0 => "no lock",
                _ if same_key => "one common lock",
                _ => "different locks",
            };
            case.expect(
                "eligibility",
                "For these single-key inputs, sharing requires NU9, at least two coins and one common lock.",
                &format!("{upgrade} with {} coins and {locks}. Sharing allowed", seeds.len()),
                expected,
                builder.share_pq_authorization().is_ok(),
            );
            assert_eq!(builder.shares_pq_authorization(), expected);
        },
    );
}

#[test]
fn payment() {
    let amounts = proptest::collection::vec(1_000_000u64..10_000_000, 2..=5);
    check((amounts, any::<u8>()), 2, |(amounts, first), case| {
        let mut builder = Builder::new(nu9_network(), NU9.into(), standard(None));
        let (key, commitment) = pq_public(KEY);
        let coins: Vec<_> = amounts
            .iter()
            .enumerate()
            .map(|(index, &amount)| {
                let coin = PqTxOut::new(
                    Zatoshis::from_u64(amount).unwrap(),
                    ParameterSet::Bonsai,
                    commitment,
                );
                builder
                    .add_transparent_pq_input_external::<Infallible>(
                        &key,
                        OutPoint::new([2; 32], index as u32),
                        coin,
                    )
                    .unwrap();
                coin
            })
            .collect();
        builder.share_pq_authorization().unwrap();
        pay_change(&mut builder, &coins);
        let mut shared = pczt_of_builder(builder);
        // Reuse the exact payment and fee so that only the signing mode changes.
        let mut individual = copy(&shared);
        individual.pq_transparent = Some(unmarked(shared.pq_transparent.as_ref().unwrap()));
        let requests = sign_with(&mut shared, &[KEY]);
        let example = format!("{} coins worth {amounts:?} zatoshis", coins.len());
        case.expect(
            "requests",
            "A shared single-key payment asks for one signature.",
            &example,
            1,
            requests.len(),
        );
        assert_eq!(requests[0].pq_input(), 0);
        let tx = effects(&shared);
        let hashes = V7SignatureHashes::new(&tx, &tx.paired_with_prevouts(&coins)).unwrap();
        let matching = (0..coins.len())
            .filter(|&index| {
                hashes.pq_signature_hash(index).unwrap().as_ref() == requests[0].digest()
            })
            .count();
        case.expect(
            "message",
            "Every shared input uses the message shown to the signer.",
            &format!("{example}. Matching messages"),
            coins.len(),
            matching,
        );
        // Swap unequal amounts while keeping the outpoints and total fixed.
        // Only the ordered list of spent coins can distinguish these messages.
        if coins[0].value() != coins[1].value() {
            let mut swapped = coins.clone();
            swapped.swap(0, 1);
            let other = V7SignatureHashes::new(&tx, &tx.paired_with_prevouts(&swapped)).unwrap();
            case.expect(
                "swap",
                "Swapping unequal coin values changes the signing message at a fixed total.",
                &format!(
                    "Swap {} and {} zatoshis. Message changed",
                    amounts[0], amounts[1]
                ),
                true,
                other.shared_pq_signature_hash().unwrap().as_ref() != requests[0].digest(),
            );
        } else {
            case.skip("swap", "The first two coins have equal values.");
        }
        assert_eq!(sign_with(&mut individual, &[KEY]).len(), coins.len());
        let finish = |mut parts: PcztParts<LocalNetwork>| {
            finalize_pq(&copy(&parts), parts.pq_transparent.as_mut().unwrap()).unwrap();
            parts
                .pq_transparent
                .as_ref()
                .unwrap()
                .check_shared_authorization(parts.consensus_branch_id, 0)
                .unwrap();
            let tx = extract(&parts);
            let parsed = round_trip(&tx);
            assert_eq!(bytes(&parsed), bytes(&tx));
            parsed.check_v7_transaction_rules().unwrap();
            let prepared = parsed
                .prepare_pq_inputs(&[], &parsed.paired_with_prevouts(&coins))
                .unwrap();
            let mut verified = 0;
            for i in 0..coins.len() {
                prepared
                    .verify((usize::from(first) + i) % coins.len())
                    .unwrap();
                verified += 1;
            }
            (parsed, verified)
        };
        let quoted = shared.fee;
        let (shared, shared_count) = finish(shared);
        let (individual, individual_count) = finish(individual);
        case.expect(
            "verify",
            "Both signing modes verify every input after encoding and decoding.",
            &format!(
                "{example}. Checks across both modes starting at input {}",
                1 + usize::from(first) % coins.len()
            ),
            2 * coins.len(),
            shared_count + individual_count,
        );
        case.expect(
            "txid",
            "Switching signing modes preserves the transaction ID for identical effects.",
            &format!("{example}. IDs match"),
            true,
            shared.txid() == individual.txid(),
        );
        case.expect(
            "authorization",
            "Switching signing modes changes the authorization commitment.",
            &format!("{example}. Commitments differ"),
            true,
            shared.auth_commitment() != individual.auth_commitment(),
        );
        check_sweep(&shared, coins.len(), quoted, case);
    });
}

// Measure the actual authorization payload. The effects use 36 bytes for the
// outpoint and four for the sequence. Each empty authorization occupies three.
fn check_sweep(tx: &Transaction, count: usize, quoted: Zatoshis, case: &mut Case) {
    use crate::transaction::v7::{BundleType, Envelope};
    assert_shared_layout(tx, count);
    let wire = bytes(tx);
    let envelope = Envelope::read(&wire[..]).unwrap();
    let auth = envelope
        .auth_bundle(BundleType::TRANSPARENT)
        .unwrap()
        .data
        .len();
    let actual = 40 * count + auth;
    case.expect(
        "size",
        "The predicted size of the shared inputs matches their serialized size.",
        &format!("{count} inputs, in bytes"),
        shared_pq_inputs_size(count, BONSAI_SCRIPT_SIG).unwrap(),
        actual,
    );
    let weight = actual + 4 * 43 * (count - 1);
    let actions = weight.div_ceil(zip317::PQ_INPUT_BYTES_PER_ACTION);
    case.expect(
        "fee",
        "The shared fee quote matches the fee calculated from the signed inputs.",
        &format!("{count} inputs, {actions} actions, in zatoshis"),
        (zip317::MARGINAL_FEE * actions as u64).unwrap().into_u64(),
        quoted.into_u64(),
    );
}

#[test]
fn input_count_width() {
    let evidence = Run::default();
    let counts = [252, 253];
    for count in counts {
        let (mut parts, coins) = shared_pczt(count);
        sign_with(&mut parts, &[KEY]);
        finalize_pq(&copy(&parts), parts.pq_transparent.as_mut().unwrap()).unwrap();
        let tx = round_trip(&extract(&parts));
        evidence.record(|case| check_sweep(&tx, count, parts.fee, case));
        assert_verifies(&tx, &[], &coins);
    }
    evidence.finish(
        std::thread::current().name().unwrap(),
        None,
        counts.len() as u32,
    );
}

#[test]
fn capacity() {
    let counts = prop_oneof![2usize..=7_250, 251usize..=254, 1_635usize..=1_640];
    check(
        (counts, 0usize..100, 0usize..300),
        128,
        |(count, outside_payloads, outputs), case| {
            let overhead = PqSweepOverhead {
                outside_payloads,
                effects: outputs,
                auth: 0,
            };
            let effects = outputs + CompactSize::serialized_size(count) + 40 * count;
            let auth = 2
                + CompactSize::serialized_size(BONSAI_SCRIPT_SIG)
                + BONSAI_SCRIPT_SIG
                + 3 * (count - 1);
            let size = outside_payloads
                + CompactSize::serialized_size(effects)
                + effects
                + CompactSize::serialized_size(auth)
                + auth;
            let capacity = |limit| max_shared_pq_inputs(BONSAI_SCRIPT_SIG, overhead, limit);
            case.expect(
                "fit",
                "An exact byte budget fits the predicted number of shared inputs.",
                &format!("{size} bytes, in inputs"),
                count,
                capacity(size),
            );
            case.expect(
                "under",
                "Removing one byte costs one input, or rules out sharing at the two-input minimum.",
                &format!("{} bytes, in inputs", size - 1),
                if count == 2 { 0 } else { count - 1 },
                capacity(size - 1),
            );
        },
    );
}
