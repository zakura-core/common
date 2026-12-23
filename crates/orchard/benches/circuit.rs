use criterion::{BenchmarkId, Criterion, criterion_group};

#[cfg(unix)]
use pprof::criterion::{Output, PProfProfiler};

use orchard::circuit::{OrchardCircuitVersion, ProvingKey, VerifyingKey};
use rand::rng;

mod support;

use support::payment_fixture;

fn criterion_benchmark(c: &mut Criterion) {
    let version = OrchardCircuitVersion::PostNu6_3;
    let vk = VerifyingKey::build(version);
    let pk = ProvingKey::build(version).expect("current circuit supports proving");
    let action_counts = 1..=4;

    {
        let mut group = c.benchmark_group("ironwood-payment-proving");
        group.sample_size(10);
        for action_count in action_counts.clone() {
            let fixture = payment_fixture(action_count);
            group.bench_function(BenchmarkId::from_parameter(action_count), |b| {
                b.iter(|| {
                    fixture
                        .bundle()
                        .authorization()
                        .create_proof(&pk, fixture.instances(), rng())
                        .unwrap()
                });
            });
        }
    }

    {
        let mut group = c.benchmark_group("ironwood-payment-verifying");
        for action_count in action_counts {
            let fixture = payment_fixture(action_count);
            let proof = fixture
                .bundle()
                .authorization()
                .create_proof(&pk, fixture.instances(), rng())
                .unwrap();
            assert!(proof.verify(&vk, fixture.instances()).is_ok());
            group.bench_function(BenchmarkId::from_parameter(action_count), |b| {
                b.iter(|| proof.verify(&vk, fixture.instances()));
            });
        }
    }
}

#[cfg(unix)]
criterion_group! {
    name = benches;
    config = Criterion::default().with_profiler(PProfProfiler::new(100, Output::Flamegraph(None)));
    targets = criterion_benchmark
}
#[cfg(windows)]
criterion_group! {
    name = benches;
    config = Criterion::default();
    targets = criterion_benchmark
}
fn main() {
    #[cfg(feature = "recovery-circuit")]
    if std::env::args_os().skip(1).any(|arg| arg == "--recovery") {
        recovery::run();
        return;
    }

    benches();
    Criterion::default().configure_from_args().final_summary();
}

#[cfg(feature = "recovery-circuit")]
mod recovery {
    use std::{
        env::{self, VarError},
        time::{Instant, SystemTime, UNIX_EPOCH},
    };

    use orchard::circuit::RecoveryBenchmarkFixture;

    /// Default to one Rayon worker, while allowing a caller to select more.
    const DEFAULT_RAYON_THREADS: &str = "1";
    /// Number of measured proofs after one warm-up.
    const BENCHMARK_SAMPLES: usize = 10;

    #[cfg(target_os = "linux")]
    /// Linux reports `ru_maxrss` in KiB; convert it to bytes.
    const KIBIBYTE_BYTES: u64 = 1024;

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    fn peak_rss_bytes() -> Option<u64> {
        let mut usage = std::mem::MaybeUninit::<libc::rusage>::uninit();
        // `getrusage` initializes `usage` on success, before it is read below.
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) } != 0 {
            return None;
        }
        let raw = u64::try_from(unsafe { usage.assume_init() }.ru_maxrss).ok()?;
        #[cfg(target_os = "macos")]
        {
            Some(raw)
        }
        #[cfg(target_os = "linux")]
        {
            raw.checked_mul(KIBIBYTE_BYTES)
        }
    }

    fn clock() -> u128 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    }

    fn benchmark_var(name: &str, legacy_name: &str) -> Result<String, VarError> {
        match env::var(name) {
            Err(VarError::NotPresent) => env::var(legacy_name),
            value => value,
        }
    }

    pub(super) fn run() {
        // Rayon reads this when its global pool is first built. Set it before the
        // fixture constructs or proves anything, and honor an explicit override.
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            // SAFETY: no other thread exists yet, so nothing reads the environment
            // while it changes.
            unsafe { std::env::set_var("RAYON_NUM_THREADS", DEFAULT_RAYON_THREADS) };
        }

        // Set HINOKI_SHARED_PARENTS=1 with temporary,0,378 to share parent rounds.
        // HINOKI_WORD_BUDGETS=temporary,0,378 or ordinary,3900,1400.
        let shared = match env::var("HINOKI_SHARED_PARENTS").as_deref() {
            Err(VarError::NotPresent) | Ok("0") => false,
            Ok("1") => true,
            _ => panic!("HINOKI_SHARED_PARENTS must be 0 or 1"),
        };
        let (layout, fixture) = match env::var("HINOKI_WORD_BUDGETS") {
            Err(VarError::NotPresent) if shared => (
                "shared-parents".to_owned(),
                RecoveryBenchmarkFixture::build_with_shared_parents(),
            ),
            Err(VarError::NotPresent) => ("pinned".to_owned(), RecoveryBenchmarkFixture::build()),
            Err(VarError::NotUnicode(_)) => panic!("invalid HINOKI_WORD_BUDGETS"),
            Ok(spec) => {
                let mut parts = spec.split(',');
                let temporary = match parts.next() {
                    Some("ordinary") => false,
                    Some("temporary") => true,
                    _ => panic!("expected ordinary or temporary carries"),
                };
                let budgets = ["membership", "PRF"].map(|name| {
                    parts
                        .next()
                        .and_then(|p| p.parse().ok())
                        .unwrap_or_else(|| panic!("expected {name} word budget"))
                });
                assert!(parts.next().is_none(), "expected exactly two word budgets");
                if shared {
                    assert!(
                        temporary && budgets[0] == 0,
                        "shared word budgets require temporary carries and zero membership budget"
                    );
                    (
                        format!("shared-{spec}"),
                        RecoveryBenchmarkFixture::build_with_shared_temporary_carries(budgets[1]),
                    )
                } else {
                    (
                        spec,
                        RecoveryBenchmarkFixture::build_with_word_budgets(budgets, temporary),
                    )
                }
            }
        };
        let (arithmetic, total) = fixture.opening_columns();
        println!(
            "fp64 Recovery layout packed_words={} arithmetic_columns={arithmetic}/{total} membership={layout} active_words={}",
            fixture.packed_words(),
            fixture.active_words()
        );
        let samples = benchmark_var("HINOKI_MASKED_FP64_SAMPLES", "HINOKI_MASKED_AKITA_SAMPLES")
            .map_or(BENCHMARK_SAMPLES, |count| {
                count.parse().expect("number of warm samples")
            });
        println!("rss-key-ready {}", clock());
        for run in 0..=samples {
            let begin = clock();
            let start = Instant::now();
            let proof = fixture
                .prove()
                .expect("synthesize and prove recovery")
                .to_bytes();
            let synthesis_prove_ms = start.elapsed().as_secs_f64() * 1_000.0;
            let end = clock();
            println!("rss-proof-window {begin} {end}");

            let start = Instant::now();
            assert!(
                fixture.decode_and_verify(&proof),
                "recovery proof must verify"
            );
            let decode_verify_ms = start.elapsed().as_secs_f64() * 1_000.0;

            println!(
                "recovery run={run} bytes={} synthesis_prove_ms={synthesis_prove_ms:.3} decode_verify_ms={decode_verify_ms:.3}",
                proof.len(),
            );
        }

        #[cfg(any(target_os = "macos", target_os = "linux"))]
        if let Some(peak) = peak_rss_bytes() {
            println!("recovery process peak RSS bytes={peak}");
        }
    }
}
