//! Common-only measurements. Construction and key setup have separate timers.
#[path = "../../tests/pq_support/mod.rs"]
mod support;
use criterion::{BatchSize, Criterion};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, fs::OpenOptions, hint::black_box, io::Write};
use support::{Case, Parts, effects, encode, extract, fee_actions, input_bytes};
use transparent::{
    builder::TransparentSigningSet,
    pq::{
        ParameterSet,
        bonsai::{self, KeyMode, SigningKey},
        output::commitment_to,
        single_key,
    },
};
use zcash_primitives::transaction::{
    Transaction, TxVersion,
    builder::{BuildResult, Builder, PqSigningRequestId, PqUnsignedTransaction},
    fees::zip317,
    sighash::V7SignatureHashes,
    txid::{TxIdDigester, to_txid},
    v7::PqTxOut,
};
use zcash_protocol::{consensus::BranchId, local_consensus::LocalNetwork};

pub type Heap = fn(&mut dyn FnMut()) -> (usize, usize, usize);

struct Suite {
    timer: Criterion,
    heap: Option<Heap>,
    component: String,
    smoke: bool,
    sink: std::fs::File,
    case: String,
    executed: usize,
}

impl Suite {
    fn record(&mut self, row: serde_json::Value) {
        writeln!(self.sink, "{}", row).unwrap();
    }
    fn measure<I, O>(
        &mut self,
        name: &str,
        mut setup: impl FnMut() -> I,
        mut call: impl FnMut(I) -> O,
    ) {
        let component = name.split_once('_').unwrap().0;
        if self.component != "all" && self.component != component {
            return;
        }
        let id = format!("{}-{}", self.case, name);
        let mut row = json!({"id":id,"case":self.case,"operation":name});
        if let Some(heap) = self.heap {
            let mut input = Some(setup());
            let mut output = None;
            let (count, bytes, peak) =
                heap(&mut || output = Some(black_box(call(input.take().unwrap()))));
            row["memory"] =
                json!({"allocations":count,"allocated_bytes":bytes,"peak_extra_bytes":peak});
        } else if self.smoke {
            black_box(call(setup()));
        } else {
            self.timer.bench_function(&id, |b| {
                b.iter_batched(&mut setup, &mut call, BatchSize::PerIteration)
            });
        }
        self.executed += 1;
        self.record(row);
    }
    fn simple<O>(&mut self, name: &str, mut call: impl FnMut() -> O) {
        self.measure(name, || (), |()| call())
    }
}

fn primitives(s: &mut Suite) {
    for (label, mode, seed) in [
        ("regular", KeyMode::Regular, 221),
        ("custody", KeyMode::Custody, 222),
    ] {
        s.case = label.to_owned();
        let derive = || SigningKey::from_seed(mode, black_box(&[seed; bonsai::SEED_BYTES]));
        let key = derive();
        let public = key.public_key();
        let digest = [17; 32];
        let sign = || key.sign(black_box(&digest), b"ZcashT").unwrap();
        let sig = sign();
        let verify = || bonsai::verify(&public, &digest, b"ZcashT", black_box(&sig)).unwrap();
        verify();
        s.simple("signing_setup", derive);
        s.simple("signing_public", || black_box(&key).public_key());
        s.simple("signing_sign", sign);
        s.simple("signing_verify", verify);
    }
}

type Prepared = (Builder<LocalNetwork, ()>, TransparentSigningSet);
type Batch = Vec<(PqSigningRequestId, Vec<u8>)>;

fn unsigned((builder, set): Prepared) -> PqUnsignedTransaction {
    builder
        .build_for_pq_signing(
            &set,
            &[],
            &[],
            StdRng::seed_from_u64(1),
            &sapling::prover::mock::MockSpendProver,
            &sapling::prover::mock::MockOutputProver,
            &zip317::FeeRule::standard(),
        )
        .unwrap()
}
fn sign(c: &Case, u: &PqUnsignedTransaction) -> Batch {
    u.pq_signing_requests()
        .iter()
        .map(|r| {
            (
                r.id(),
                c.keys[r.pq_input() % c.keys.len()]
                    .sign(r.digest(), r.signing_context())
                    .unwrap(),
            )
        })
        .collect()
}
fn encode_finished(payment: &BuildResult) -> Vec<u8> {
    encode(payment.transaction())
}

fn signed_bytes(c: &Case) -> Vec<u8> {
    if c.threshold.is_some() {
        let mut p = c.parts();
        p.pq_transparent = Some(c.combined(&p));
        c.finalize(&mut p);
        encode(&extract(&p))
    } else {
        let mut u = unsigned(c.build());
        let batch = sign(c, &u);
        u.apply_pq_signatures(batch).unwrap();
        encode_finished(&u.finish().unwrap())
    }
}
fn end_to_end(c: &Case, branch: BranchId) {
    let raw = signed_bytes(c);
    let parsed = Transaction::read(&raw[..], branch).unwrap();
    c.verify(&parsed);
    black_box(parsed);
}

fn external(s: &mut Suite, c: &Case) {
    let mut u = unsigned(c.build());
    let batch = sign(c, &u);
    s.measure("builder_unsigned", || c.build(), unsigned);
    s.simple("builder_requests", || u.encode_signing_requests());
    s.simple("signing_batch", || sign(c, &u));
    s.measure(
        "signing_apply",
        || (unsigned(c.build()), batch.clone()),
        |(mut u, sigs)| {
            u.apply_pq_signatures(sigs).unwrap();
            u
        },
    );
    s.measure(
        "signing_finish",
        || {
            let mut u = unsigned(c.build());
            u.apply_pq_signatures(batch.clone()).unwrap();
            u
        },
        |u| u.finish().unwrap(),
    );
    if let (true, Some(heap)) = (s.smoke, s.heap) {
        // Compare against direct serialization on this build, without a fixed byte budget.
        u.apply_pq_signatures(batch).unwrap();
        let payment = u.finish().unwrap();
        let direct = heap(&mut || drop(black_box(encode(payment.transaction()))));
        let measured = heap(&mut || drop(black_box(encode_finished(&payment))));
        assert_eq!(
            measured, direct,
            "payment encoding copied the signed transaction"
        );
    }
}
fn pczt(s: &mut Suite, c: &Case, parts: &Parts) {
    s.measure(
        "pczt_build",
        || c.build().0,
        |b| {
            b.build_for_pczt(StdRng::seed_from_u64(1), &zip317::FeeRule::standard())
                .unwrap()
        },
    );
    s.simple("pczt_signer", || c.partial(parts, 0));
    let combined = c.combined(parts);
    if c.required > 1 {
        let partials = (0..c.required)
            .map(|i| c.partial(parts, i))
            .collect::<Vec<_>>();
        s.measure(
            "pczt_combine",
            || partials.clone(),
            |v| v.into_iter().reduce(|a, b| a.merge(b).unwrap()).unwrap(),
        );
    }
    let ready = || {
        let mut p = c.parts();
        p.pq_transparent = Some(combined.clone());
        p
    };
    s.measure("pczt_finalize", ready, |mut p| {
        c.finalize(&mut p);
        p
    });
    let mut p = ready();
    c.finalize(&mut p);
    s.simple("pczt_extract", || extract(&p));
}
// Each synthetic script uses only empty placeholders and canonical
// PUSHDATA2 signatures before its body. Count what was actually serialized.
fn signature_count(script: &[u8]) -> usize {
    if script.is_empty() {
        return 0;
    }
    let scanned = zcash_script::pq::SpendingInput::scan(script).unwrap();
    let mut args = scanned.arguments();
    let mut count = 0;
    while let Some((&op, rest)) = args.split_first() {
        if op == 0 {
            args = rest;
        } else {
            assert_eq!(op, 0x4d);
            let size = usize::from(u16::from_le_bytes([rest[0], rest[1]]));
            assert_eq!(size, bonsai::SIGNATURE_BYTES);
            args = &rest[2 + size..];
            count += 1;
        }
    }
    count
}

fn scenario(s: &mut Suite, c: Case) {
    let p = c.parts();
    let raw = signed_bytes(&c);
    let tx = Transaction::read(&raw[..], p.consensus_branch_id).unwrap();
    assert_eq!(encode(&tx), raw);
    c.verify(&tx);
    let pq = tx.pq_parts().unwrap();
    let sizes = pq
        .inputs()
        .iter()
        .map(|i| input_bytes(i.script_sig()))
        .collect::<Vec<_>>();
    let fee = p.fee.into_u64();
    let signatures: usize = pq
        .inputs()
        .iter()
        .map(|i| signature_count(&i.script_sig().0.0))
        .sum();
    let weighted_pq_bytes = if c.shared {
        assert_eq!(signatures, c.required);
        assert!(sizes[1..].iter().all(|size| *size == 43));
        // Each subsequent empty input has the same weight as a legacy input.
        sizes[0] + 5 * sizes[1..].iter().sum::<usize>()
    } else {
        assert_eq!(signatures, c.count * c.required);
        sizes.iter().sum()
    };
    let legacy = tx.transparent_bundle();
    let legacy_scripts = legacy
        .into_iter()
        .flat_map(|b| &b.vin)
        .map(|i| i.script_sig());
    let legacy_outputs: usize = legacy
        .into_iter()
        .flat_map(|b| &b.vout)
        .map(|o| 8 + o.script_pubkey().serialized_size())
        .sum();
    let actions = fee_actions(
        legacy_scripts,
        weighted_pq_bytes,
        legacy_outputs + pq.outputs().len() * PqTxOut::SERIALIZED_SIZE,
    );
    assert_eq!(fee, actions as u64 * 5000);
    let output = pq.outputs()[0].value().into_u64();
    assert_eq!(
        output + fee,
        c.coins.iter().map(|o| o.value().into_u64()).sum::<u64>() + 50_000 * c.legacy.len() as u64
    );
    let too_large = raw.len() > 320_000;
    s.record(
        json!({"case":s.case,"inputs":c.count,"signatures":signatures,"fee":fee,
 "actions":actions,"bytes":raw.len(),"input_bytes":sizes,"output":output,"oversized":too_large}),
    );
    if too_large {
        return;
    }
    let body = || {
        c.threshold.as_ref().map_or_else(
            || single_key::body(ParameterSet::Bonsai, &c.keys[0].public_key()).unwrap(),
            |t| t.body(),
        )
    };
    s.simple("script_build", body);
    let locked =
        transparent::pq::output::PqOutput::new(ParameterSet::Bonsai, *c.coins[0].commitment());
    s.simple("script_authenticate", || {
        locked
            .authenticate_spend(&pq.inputs()[0].script_sig().0.0)
            .unwrap()
    });
    let program = body();
    s.simple("script_commitment", || commitment_to(black_box(&program.0)));
    s.simple("builder_inputs", || c.inputs());
    let (b, _) = c.inputs();
    #[allow(deprecated)]
    s.simple("builder_fee", || {
        b.get_fee(&zip317::FeeRule::standard()).unwrap()
    });
    let eff = effects(&p);
    let pq_coins = c.pq_coins();
    s.simple("digest_prepare", || {
        V7SignatureHashes::new(&eff, &pq_coins).unwrap()
    });
    let hashes = V7SignatureHashes::new(&eff, &pq_coins).unwrap();
    s.simple("digest_input", || hashes.pq_signature_hash(0).unwrap());
    if c.threshold.is_none() {
        external(s, &c)
    }
    pczt(s, &c, &p);
    s.simple("serialization_encode", || encode(&tx));
    s.simple("serialization_decode", || {
        Transaction::read(&raw[..], tx.consensus_branch_id()).unwrap()
    });
    s.simple("serialization_txid", || {
        to_txid(
            TxVersion::V7,
            tx.consensus_branch_id(),
            &tx.digest(TxIdDigester),
        )
    });
    s.simple("serialization_auth", || tx.auth_commitment());
    let prepare = || tx.prepare_pq_inputs(&c.legacy, &pq_coins).unwrap();
    s.simple("verification_prepare", prepare);
    s.measure("verification_input", prepare, |v| v.verify(0).unwrap());
    s.measure("verification_all", prepare, |v| v.verify_all().unwrap());
    s.simple("verification_total", || c.verify(&tx));
    s.simple("payment_complete", || end_to_end(&c, p.consensus_branch_id));
}

pub fn run(heap: Option<Heap>) {
    let smoke = env::var("PQ_PROFILE").as_deref() != Ok("full");
    let sink = OpenOptions::new()
        .append(true)
        .create(true)
        .open(env::var_os("PQ_ROWS").unwrap_or_else(|| {
            env::temp_dir()
                .join(format!("pq-smoke-{}.jsonl", std::process::id()))
                .into_os_string()
        }))
        .unwrap();
    let mut s = Suite {
        timer: Criterion::default()
            .without_plots()
            .sample_size(10)
            .nresamples(1000)
            .warm_up_time(std::time::Duration::from_millis(60))
            .measurement_time(std::time::Duration::from_millis(180)),
        heap,
        component: env::var("PQ_COMPONENT").unwrap_or_else(|_| "all".into()),
        smoke,
        sink,
        case: String::new(),
        executed: 0,
    };
    if matches!(s.component.as_str(), "all" | "signing") {
        primitives(&mut s)
    }
    let matrix: &[(&str, usize, usize, &[usize])] = &[
        ("payment", 1, 1, &[1]),
        ("same", 1, 1, &[2, 5, 10, 25, 40]),
        ("distinct", 1, 1, &[2, 5, 10, 25, 40]),
        ("two-of-three", 2, 3, &[1, 2, 5, 10]),
        ("three-of-five", 3, 5, &[1, 2, 5]),
        ("mixed", 1, 1, &[1, 2, 5]),
        ("sweep", 1, 1, &[50, 100, 500, 1000, 2500, 5000, 7250]),
    ];
    for &(label, k, n, counts) in matrix {
        for &count in counts {
            if smoke && count != counts[0] && !(k > 1 && count == 2) {
                continue;
            }
            if label != "sweep" {
                s.case = format!("{label}-{count}-individual");
                scenario(
                    &mut s,
                    Case::new(count, k, n, label == "distinct", label == "mixed").on_nu9(false),
                );
            }
            if count >= 2 && matches!(label, "same" | "two-of-three" | "three-of-five" | "sweep") {
                s.case = format!("{label}-{count}-shared");
                scenario(&mut s, Case::new(count, k, n, false, false).on_nu9(true));
            }
        }
    }
    assert!(s.executed > 0, "no matching PQ transparent benchmarks");
}
