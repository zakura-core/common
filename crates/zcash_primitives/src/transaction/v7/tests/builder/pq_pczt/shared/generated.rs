//! The quick suite and longer runs use identical strategies and assertions.
mod lifecycle;

use super::*;
use proptest::{
    prelude::*,
    test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
};
use zcash_protocol::encoding::CompactSize;

fn check<S: Strategy>(strategy: S, default_cases: u32, property: impl Fn(S::Value)) {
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
    if let Err(error) = runner.run(&strategy, |example| {
        property(example);
        Ok(())
    }) {
        panic!(
            "{error}\nReplay: python3 scripts/pq_eval.py explore --seed {seed} --cases {cases} --property {name}"
        );
    }
    std::println!("{name}: {cases} cases passed with seed {seed}");
}

#[test]
fn eligibility() {
    check(
        (NU8..=NU9, proptest::collection::vec(any::<bool>(), 0..8)),
        32,
        |(height, choices)| {
            let seeds: Vec<_> = choices
                .iter()
                .map(|&other| if other { OTHER_KEY } else { KEY })
                .collect();
            let mut builder = Builder::new(nu9_network(), height.into(), standard(None));
            add_inputs(&mut builder, &seeds, Keys::External);
            let expected =
                height >= NU9 && seeds.len() >= 2 && seeds.windows(2).all(|w| w[0] == w[1]);
            assert_eq!(builder.share_pq_authorization().is_ok(), expected);
            assert_eq!(builder.shares_pq_authorization(), expected);
        },
    );
}

#[test]
fn payment() {
    let amounts = proptest::collection::vec(1_000_000u64..10_000_000, 2..=5);
    check((amounts, any::<u8>()), 2, |(amounts, first)| {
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
        assert_eq!(requests.len(), 1);
        assert_eq!(requests[0].pq_input(), 0);
        let tx = effects(&shared);
        let hashes = V7SignatureHashes::new(&tx, &coins).unwrap();
        for index in 0..coins.len() {
            assert_eq!(
                hashes.pq_signature_hash(index).unwrap().as_ref(),
                requests[0].digest()
            );
        }
        // Swap unequal amounts while keeping the outpoints and total fixed.
        // Only the ordered list of spent coins can distinguish these messages.
        if coins[0].value() != coins[1].value() {
            let mut swapped = coins.clone();
            swapped.swap(0, 1);
            let other = V7SignatureHashes::new(&tx, &swapped).unwrap();
            assert_ne!(
                other.shared_pq_signature_hash().unwrap().as_ref(),
                requests[0].digest()
            );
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
            let prepared = parsed.prepare_pq_inputs(&[], &coins).unwrap();
            for i in 0..coins.len() {
                prepared
                    .verify((usize::from(first) + i) % coins.len())
                    .unwrap();
            }

            parsed
        };
        let quoted = shared.fee;
        let shared = finish(shared);
        let individual = finish(individual);
        assert_eq!(shared.txid(), individual.txid());
        assert_ne!(shared.auth_commitment(), individual.auth_commitment());
        check_sweep(&shared, coins.len(), quoted);
    });
}

// Measure the actual authorization payload. The effects use 36 bytes for the
// outpoint and four for the sequence. Each empty authorization occupies three.
fn check_sweep(tx: &Transaction, count: usize, quoted: Zatoshis) {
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
    assert_eq!(
        shared_pq_inputs_size(count, BONSAI_SCRIPT_SIG),
        Some(actual)
    );
    let weight = actual + 4 * 43 * (count - 1);
    let actions = weight.div_ceil(zip317::PQ_INPUT_BYTES_PER_ACTION);
    assert_eq!(quoted, (zip317::MARGINAL_FEE * actions as u64).unwrap());
}

#[test]
fn input_count_width() {
    for count in [252, 253] {
        let (mut parts, coins) = shared_pczt(count);
        sign_with(&mut parts, &[KEY]);
        finalize_pq(&copy(&parts), parts.pq_transparent.as_mut().unwrap()).unwrap();
        let tx = round_trip(&extract(&parts));
        check_sweep(&tx, count, parts.fee);
        assert_verifies(&tx, &[], &coins);
    }
}

#[test]
fn capacity() {
    let counts = prop_oneof![2usize..=7_250, 251usize..=254, 1_635usize..=1_640];
    check(
        (counts, 0usize..100, 0usize..300),
        128,
        |(count, outside_payloads, outputs)| {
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
            assert_eq!(capacity(size), count);
            assert_eq!(capacity(size - 1), if count == 2 { 0 } else { count - 1 });
        },
    );
}
