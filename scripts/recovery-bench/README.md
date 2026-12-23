# Ironwood Recovery across devices and revisions

Run from the Common checkout containing the driver you want to use. The runner
exports each requested commit into a separate temporary directory, builds its
locked Orchard library, and links the **same** [Rust driver](measure.rs) against
each build. Local changes to Orchard are excluded. Use trusted commits only,
since Cargo executes their build scripts.

## Compare two commits

Use Python 3.10+, rustup, Git and tar. The runner uses the active Rust toolchain
in this checkout for both revisions. Both must expose the same
`RecoveryBenchmarkFixture::build()` API. This measures the default 2×2 Recovery
fixture without a Bonsai signature.

```sh
git fetch origin main
python3 -B scripts/recovery-bench/run.py origin/main HEAD \
    --samples 10 --workers 1 --output ../recovery-comparison
```

Use a new output directory each time. For one revision, omit the second ref.
By default the host proves and verifies. To compare worker counts, run once
with `--workers 1` and once with `--workers 4`, using separate output directories.
One worker disables multicore. Larger counts enable Orchard's multicore feature
and the driver checks the Rayon pool size before measuring.

## Prove on an iPhone and verify on the Mac

Use an Apple silicon Mac with Xcode, an unlocked paired development phone and
the Rust iOS target. Select the device from `xcrun devicectl list devices`.
Set `DEVICE`, `PROFILE` and `IDENTITY` locally. The profile must be an Apple
development profile covering the device and `org.zakura.recoverybench.*`.
The identity must match a development certificate in that profile and be
available in Keychain. Keep profiles and signing settings outside the repository.

```sh
rustup target add aarch64-apple-ios
python3 -B scripts/recovery-bench/run.py origin/main HEAD \
    --device "$DEVICE" --profile "$PROFILE" --identity "$IDENTITY" \
    --output ../recovery-phone
```

The runner installs a temporary app, retrieves the synthetic proofs and
timings, then removes the app. Add `--sha3` only if the phone supports those
instructions. The flag applies to both iOS builds and leaves the Mac unchanged.

For a functional check with a booted simulator, use the following command.
Simulator timings cannot stand in for measurements on a phone.

```sh
rustup target add aarch64-apple-ios-sim
python3 -B scripts/recovery-bench/run.py HEAD --simulator booted \
    --samples 2 --output ../recovery-simulator
```

## Read the results

Two revisions run in A, B, B, A order. Each pass builds a fresh key outside
the timer and discards sample zero on both sides. A single revision runs once.
The prover timer covers synthesis and proving, excluding serialization. The
verifier timer covers decoding and verification with the matching revision.
File access, device transfer and app startup are outside both timers.

- `settings.json` records the resolved commits, compiler, driver fingerprint,
  proving platform, workers, sample count and iOS SHA3 setting.
- `timings.csv` contains one row per measured proof and is written only after
  every pass verifies. The console reports medians across passes.
- Each pass directory retains its proofs and raw timing files including warm-up.

For comparable results, record the driver checkout commit and device models
alongside the settings. Use the same hardware and avoid competing builds.
Check the individual passes for thermal drift before quoting a speedup.
