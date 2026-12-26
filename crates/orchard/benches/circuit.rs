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
    for (flag, run) in [
        ("--recovery", recovery::ironwood as fn()),
        ("--orchard-recovery", recovery::orchard),
        ("--sapling-recovery", recovery::sapling),
    ] {
        if std::env::args_os().skip(1).any(|arg| arg == flag) {
            return run();
        }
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

    use orchard::circuit::{
        OrchardRecoveryBenchmarkFixture, RecoveryBenchmarkFixture, SaplingRecoveryBenchmarkFixture,
    };
    use orchard::hardware_wallet::KEY_SWITCH_ORCHARD_INPUTS;

    /// Default to one Rayon worker, while allowing a caller to select more.
    const DEFAULT_RAYON_THREADS: &str = "1";
    /// Default to the two-note JoinSplit. `RECOVERY_NOTES=5` selects the five-note one.
    const DEFAULT_NOTES: &str = "2";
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

    /// Measure the IronwoodJoinSplit proof of the size in `RECOVERY_NOTES`.
    pub(super) fn ironwood() {
        set_default_threads();
        let notes = env::var("RECOVERY_NOTES").unwrap_or_else(|_| DEFAULT_NOTES.into());
        match notes.as_str() {
            "2" => join_split::<2>(),
            "5" => join_split::<5>(),
            _ => panic!("RECOVERY_NOTES is 2 or 5"),
        }
    }

    /// Measure the JoinSplit with `N` inputs and `N` outputs.
    fn join_split<const N: usize>() {
        let fixture = RecoveryBenchmarkFixture::<N>::build();
        measure(
            N,
            fixture.packed_words(),
            fixture.opening_columns(),
            || fixture.prove().map(|proof| proof.to_bytes()),
            |proof| fixture.decode_and_verify(proof),
        );
    }

    /// Measure the OrchardRecovery proof.
    pub(super) fn orchard() {
        set_default_threads();
        let fixture = OrchardRecoveryBenchmarkFixture::build();
        measure(
            KEY_SWITCH_ORCHARD_INPUTS,
            fixture.packed_words(),
            fixture.opening_columns(),
            || fixture.prove().map(|proof| proof.to_bytes()),
            |proof| fixture.decode_and_verify(proof),
        );
    }

    /// Measure the SaplingRecovery proof.
    pub(super) fn sapling() {
        set_default_threads();
        let fixture = SaplingRecoveryBenchmarkFixture::build();
        measure(
            2,
            fixture.packed_words(),
            fixture.opening_columns(),
            || fixture.prove().map(|proof| proof.to_bytes()),
            |proof| fixture.decode_and_verify(proof),
        );
    }

    fn set_default_threads() {
        // Rayon reads this when its global pool is first built. Set it before the
        // fixture constructs or proves anything, and honor an explicit override.
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            // SAFETY: no other thread exists yet, so nothing reads the environment
            // while it changes.
            unsafe { std::env::set_var("RAYON_NUM_THREADS", DEFAULT_RAYON_THREADS) };
        }
    }

    /// Prove and verify a fixture several times, and print the size and time of each run.
    fn measure(
        notes: usize,
        packed_words: usize,
        (arithmetic, total): (usize, usize),
        prove: impl Fn() -> Result<Vec<u8>, String>,
        decode_and_verify: impl Fn(&[u8]) -> bool,
    ) {
        println!(
            "fp64 Recovery layout notes={notes} packed_words={packed_words} arithmetic_columns={arithmetic}/{total}"
        );
        let samples = benchmark_var("HINOKI_MASKED_FP64_SAMPLES", "HINOKI_MASKED_AKITA_SAMPLES")
            .map_or(BENCHMARK_SAMPLES, |count| {
                count.parse().expect("number of warm samples")
            });
        println!("rss-key-ready {}", clock());
        for run in 0..=samples {
            let begin = clock();
            let start = Instant::now();
            let proof = prove().expect("synthesize and prove recovery");
            let synthesis_prove_ms = start.elapsed().as_secs_f64() * 1_000.0;
            let end = clock();
            println!("rss-proof-window {begin} {end}");

            let start = Instant::now();
            assert!(decode_and_verify(&proof), "recovery proof must verify");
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
