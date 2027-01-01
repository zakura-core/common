# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Added `Fp::from_upper_limbs`, `Fp::upper_limbs`, and `Fp::mul_upper_limbs`
  for constructing, inspecting, and multiplying by Pallas values with two
  zero low Montgomery limbs
  ([#1477](https://github.com/zakura-core/common/pull/1477)).

### Changed

- Reduce peak allocation when multiplying large batches of points by a shared
  scalar ([#1325](https://github.com/zakura-core/common/pull/1325)).

## [5.3.0] - 2026-11-06

### Changed

- On x86-64 builds with AVX2 (a target that enables it, or the `x86_64-asm`
  backend), prepared fixed-base sums, used for halo2 instance commitments,
  reduce their points with eight-way AVX2 affine additions over a table
  stored in AVX2 form ([#702](https://github.com/zakura-core/common/pull/702)).
- Large GLV multiscalar multiplications now decompose their scalars and
  prepare their bases on the Rayon pool when more than one worker is
  available, cutting about 3% from 64-bundle Orchard batch validation at
  7–8 workers ([#706](https://github.com/zakura-core/common/pull/706)).

### Fixed

- Fixed a slowdown of large multithreaded MSMs on CPUs with performance and
  efficiency cores, such as Apple M-series, introduced by the window buffer reuse
  ([#707](https://github.com/zakura-core/common/pull/707)).

## [5.2.0] - 2026-11-04

### Added

- Added `CurveExt::try_prepare_fixed_base_sum` and the `PreparedFixedBaseSum`
  trait, behind the `glv` feature: a doubling-free table for sums over a few
  fixed bases, with `sum_batch_vartime` to evaluate many sums together. The
  Pasta curves implement it with signed 7-bit windows over GLV half-scalars,
  about 76 KiB per base, and batch sums through shared affine reductions. It
  runs in variable time, so its scalars must be public
  ([#687](https://github.com/zakura-core/common/pull/687)).
- Added `arithmetic::best_multiexp_vartime` and
  `arithmetic::best_multiexp_vartime_with_parallelism`, a variable-time
  multiscalar multiplication that uses the GLV backends where they are
  selected and a Signed-Booth bucket method otherwise, and
  `CurveExt::try_multiexp_vartime_with_parallelism` to run the GLV backends
  on the calling thread
  ([#688](https://github.com/zakura-core/common/pull/688)).
- Added `pallas::Affine::batch_from_bytes` and `vesta::Affine::batch_from_bytes`,
  which decode many compressed points with the same per-point result as
  `from_bytes`. For batches of eight or more they take about half the time on
  x86-64 when the x86-64 field backend is selected or the target enables AVX2,
  and about two thirds on Apple silicon
  ([#690](https://github.com/zakura-core/common/pull/690)).
- Added `CurveAffine::batch_decode`, which decodes many encodings with the
  same per-encoding result as `from_bytes`; Pallas and Vesta decode them
  together through `batch_from_bytes`
  ([#693](https://github.com/zakura-core/common/pull/693)).
- Added `CurveAffine::from_xy_unchecked`, which builds a point from
  coordinates the caller knows are on the curve; Pallas and Vesta check only
  in debug builds ([#696](https://github.com/zakura-core/common/pull/696)).

### Changed

- Enabling the `x86_64-asm` feature now also requires AVX2, which it uses for
  batch decoding. Every Intel and AMD CPU with BMI2 and ADX, which the feature
  already required, implements AVX2. Automatic backend selection uses AVX2
  only when the target enables it
  ([#690](https://github.com/zakura-core/common/pull/690)).
- The large-MSM planner prices the GLV ladder's batched affine additions
  below the generic ladder's projective ones, so it picks GLV (and wider
  GLV windows) where that measures faster
  ([#697](https://github.com/zakura-core/common/pull/697)).
- Large GLV multiscalar multiplications reuse their window buffers, and with
  `multicore` keep them per thread (up to 8 MiB each) across calls, instead
  of reallocating them for every window; on Linux this avoids page faults
  that cost 25-30% of the MSM
  ([#703](https://github.com/zakura-core/common/pull/703)).

## [5.0.0] - 2026-11-02

### Added

- Added `CurveExt::try_multiexp_full_width_is_identity_vartime`, an optional
  exact variable-time identity test optimized for public full-width scalar
  multiscalar multiplications
  ([#292](https://github.com/zakura-core/common/pull/292)).

### Changed

- Improve prepared multi-scalar multiplication performance on Apple AArch64
  targets with the `aarch64-asm` feature enabled
  ([#547](https://github.com/zakura-core/common/pull/547)).
- Removed `bits` from the default features; enable it explicitly for the
  `PrimeFieldBits` implementations ([#626](https://github.com/zakura-core/common/pull/626)).
- Restore build-time x86-64 assembly selection. Baseline builds use portable
  Rust; assembly requires BMI2 and ADX compiler target features or the explicit
  assembly feature. The portable override retains precedence
  ([#661](https://github.com/zakura-core/common/pull/661)).
- Reduced the release build time of the `multicore` GLV code by compiling its
  Rayon pipelines once per result type instead of once per call site
  ([#653](https://github.com/zakura-core/common/pull/653)).
- Improved deferred inner-product performance on supported AArch64 targets
  with the `aarch64-asm` feature enabled
  ([#522](https://github.com/zakura-core/common/pull/522)).

### Fixed

- Select x86-64 assembly automatically on CPUs with BMI2 and ADX, retaining
  portable arithmetic on unsupported CPUs and the explicit portable override
  ([#657](https://github.com/zakura-core/common/pull/657)).

## [3.0.0] - 2026-10-13

### Changed

- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.2.0] - 2026-09-30

### Changed

- Improve deferred field reduction performance on AArch64 when the
  `aarch64-asm` feature is enabled
  ([#528](https://github.com/zakura-core/common/pull/528)).
- Reduce lookup-table memory usage and improve scalar recoding performance
  for alpha-5, alpha-6, and alpha-7 prepared zero checks
  ([#529](https://github.com/zakura-core/common/pull/529)).

## [2.1.0] - 2026-09-29

### Added

- Added the `portable` feature to disable automatic x86-64 assembly selection
  for binaries that may run on older CPUs
  ([#505](https://github.com/zakura-core/common/pull/505)).

### Changed

- x86-64 builds now select the BMI2+ADX Pasta field backend at build time
  when Rust's resolved target features include both extensions, for example
  with `-C target-cpu=native` on a supporting CPU or
  `-C target-feature=+adx,+bmi2`. Baseline and cross-compiled builds keep the
  portable backend, the existing `x86_64-asm` feature still forces the backend
  on, and there is no runtime dispatch
  ([#505](https://github.com/zakura-core/common/pull/505),
  [#526](https://github.com/zakura-core/common/pull/526)).
- Reduced the scratch memory used by batched affine additions in
  multi-scalar multiplications
  ([#518](https://github.com/zakura-core/common/pull/518)).
- Improved deferred field-product accumulation performance on supported
  AArch64 targets with the `aarch64-asm` feature enabled
  ([#519](https://github.com/zakura-core/common/pull/519)).

## [2.0.0] - 2026-09-23

### Added

- Added the opt-in `x86_64-asm` Pasta field multiplication and squaring
  backend for BMI2+ADX CPUs
  ([#222](https://github.com/zakura-core/common/pull/222)).
- Added `PreparedZeroCheck::multiexp_with_base_offset_vartime` for evaluating
  an explicit range of a prepared-base table, while preserving the existing
  full-width evaluator for dense MSMs
  ([#426](https://github.com/zakura-core/common/pull/426)).
- Added the defaulted
  `CurveExt::try_batch_multiexp_shared_scalars_vartime` backend hook for
  prepared fixed-base MSM lanes that share a public scalar vector. Existing
  curve implementations remain source-compatible and decline through the
  failure-atomic default
  ([#452](https://github.com/zakura-core/common/pull/452)).

### Changed

- Improved curve FFT performance with a one-inversion affine GLV ladder
  ([#164](https://github.com/zakura-core/common/pull/164)).
- Improved curve FFT performance with mixed-radix DFT8/DFT16
  decompositions ([#166](https://github.com/zakura-core/common/pull/166)).
- Reduced the first IPA round's two prepared MSMs to their nonzero 1,024-base
  halves. This removes 2,048 scalar visits, 77,824 code-matrix visits, and
  432 KiB of temporary allocation and initialization from each k = 11 proof.
  A same-binary six-worker Apple M4 benchmark saved 0.0147 ms in the affected
  MSM pair (95% CI [0.0061, 0.0231] ms), consistent with 0.0162 ms in a
  complete prepared IPA opening; the same Linux benchmark saved 0.0198 ms
  (95% CI [0.0006, 0.0391] ms). Prepared-key memory, proof bytes, and public
  APIs are unchanged
  ([#422](https://github.com/zakura-core/common/pull/422)).
- Extended the opt-in `x86_64-asm` backend to Pasta field addition,
  subtraction, and doubling. End-to-end Ironwood proving improved by 3–5% on
  the benchmarked Intel Ice Lake and AMD Zen 4 hosts
  ([#435](https://github.com/zakura-core/common/pull/435)).

## [1.2.0] - 2026-09-08

### Changed

- On Apple AArch64 with `aarch64-asm`, field addition operators now use an
  inline assembly carry chain and conditional reduction, speeding up Pallas
  and Vesta point arithmetic. The inherent `const` methods are unchanged
  ([#397](https://github.com/zakura-core/common/pull/397)).
- Extended the `aarch64-asm` field-arithmetic backend from Apple AArch64 to
  Unix AArch64 targets, with platform-specific Mach-O and ELF symbols
  ([#370](https://github.com/zakura-core/common/pull/370)).
- Added an internal prepared-MSM fast path that directly recodes the bounded
  prefix used by Halo2's 10-bit range-check table commitment, with exact
  fallback for other inputs
  ([#384](https://github.com/zakura-core/common/pull/384)).
- Prepared fixed-base MSMs now skip scalar canonicalization and GLV
  decomposition for exact-zero scalars. Orchard advice polynomials are about
  23% zero after blinding, so this removes about 4,640 decompositions across
  the ten advice commitments per Action. Same-binary 2,048-term measurements
  project about 0.03 ms of advice-commitment work per Action on a 10-worker
  Apple M4, and 0.04 ms on six-worker AMD Linux, with no resolved dense-scalar
  cost. First-proof instance/advice measurements were noise-limited at one
  Action; whole-proof latency was not separately resolved
  ([#393](https://github.com/zakura-core/common/pull/393)).
- On Apple AArch64 with `aarch64-asm`, field subtraction operators now use
  inline assembly for the borrow chain and conditional modulus addition.
  The inherent `const` methods are unchanged
  ([#398](https://github.com/zakura-core/common/pull/398)).
- The `aarch64-asm` inline-assembly field addition and subtraction operators
  are now enabled on all 64-bit little-endian Unix AArch64 targets instead of
  only Apple ones, matching the multiplication and squaring gates. Measured
  on Apple M4; other cores are expected but not verified to benefit
  ([#403](https://github.com/zakura-core/common/pull/403)).
- Improved runtime field-doubling performance on Apple AArch64 when the
  `aarch64-asm` feature is enabled, preserving const-compatible doubling
  ([#405](https://github.com/zakura-core/common/pull/405)).

### Fixed

- Restricted the AArch64 assembly field backend to 64-bit-pointer Unix
  targets so ILP32 configurations use the portable implementation
  ([#378](https://github.com/zakura-core/common/pull/378)).
- Restricted the AArch64 assembly field backend to little-endian targets so
  big-endian configurations use the portable implementation
  ([#383](https://github.com/zakura-core/common/pull/383)).
- Fixed `aarch64-unknown-none` builds with the `aarch64-asm` feature to use
  the assembly backend instead of panicking in the build script
  ([#406](https://github.com/zakura-core/common/pull/406)).

### Security

- Preserved BTI hardening metadata and declared a non-executable stack when
  the `aarch64-asm` backend is linked into ELF applications
  ([#406](https://github.com/zakura-core/common/pull/406)).

## [1.1.0] - 2026-09-04

### Added

- Added a serial deferred-field inner-product operation, with a private
  AArch64 block kernel for the Pasta fields
  ([#277](https://github.com/zakura-core/common/pull/277)).
- Added `PreparedZeroCheck::multiexp_with_prefix_and_suffix`, a variable-time
  multiscalar multiplication that accepts fixed-base scalars as two consecutive
  slices and provides a compatibility-preserving default implementation
  ([#281](https://github.com/zakura-core/common/pull/281)).
- Added doc-hidden arithmetic bridges for multiplying `Fp` and `Fq` by an
  inverse power of two without a full field multiplication
  ([#282](https://github.com/zakura-core/common/pull/282)).
- Added the doc-hidden `arithmetic::{square_fp_n, square_fq_n}` cross-crate
  bridges for invoking the dedicated repeated-squaring implementation
  ([#333](https://github.com/zakura-core/common/pull/333)).

### Changed

- The default prepared zero-check planner now caps the dominant retained
  per-table payload at 13 MiB. For an Orchard-sized SRS, alpha-seven accounts
  for about 12.4 MiB per table, or 24.8 MiB for halo2's coefficient and
  Lagrange pair, instead of the previous beta pair's 96.9 MiB. These figures
  exclude small metadata and allocator overhead; they are not total heap or
  RSS. The selected mode, `prepared_bytes` accounting, and decline threshold
  can therefore change
  ([#233](https://github.com/zakura-core/common/pull/233)).
- Improved multicore Signed-Booth MSM performance by evaluating each window
  independently and combining the ordered sums with one Horner fold
  ([#245](https://github.com/zakura-core/common/pull/245)).
- GLV MSMs now skip two exceptional-case coordinate comparisons per ordinary
  affine bucket pair and reuse reduction buffers, reducing common-path
  arithmetic and allocation work. Exceptional pairs retry the unchanged level
  with complete affine formulas
  ([#246](https://github.com/zakura-core/common/pull/246)).
- AArch64 Pasta field inversion now defers the three-multiply negative-eta
  divstep formula until its branch is taken, avoiding speculative work and
  reducing measured direct-inversion latency. The algorithm and outputs are
  unchanged, and non-AArch64 machine code is unaffected
  ([#268](https://github.com/zakura-core/common/pull/268)).
- `PreparedZeroCheck` and `CurveExt::try_prepare_zero_check` are now
  available when either `multicore` or `orbits` is enabled; their signatures
  are unchanged, and single-core `glv` builds remain unaffected
  ([#270](https://github.com/zakura-core/common/pull/270)).
- Prepared affine MSM bucket reductions now compact successful incomplete
  additions into their existing point buffer and reuse level storage, while
  exceptional pairs retain the complete affine fallback
  ([#272](https://github.com/zakura-core/common/pull/272)).
- Reduced measured Apple M4 latency for 2,048-term, four-output prepared
  fixed-base evaluations by about 0.14–0.21 ms and removed a 128 KiB transient
  allocation
  ([#274](https://github.com/zakura-core/common/pull/274)).
- Processes AArch64 deferred-field inner products in 32-product blocks with
  four interleaved accumulator lanes
  ([#280](https://github.com/zakura-core/common/pull/280)).
- Changed Pallas and Vesta addition, doubling, and batch normalization to use
  variable-time identity and exceptional-case handling. This also affects
  scalar multiplication built from these group operations; callers must not
  assume secret-independent timing
  ([#319](https://github.com/zakura-core/common/pull/319)).
- Reduced cold four-Action Orchard proof generation by 0.475 ms (0.34%) in a
  100-pair, 10-worker Apple M4 benchmark by combining the 19 independently
  evaluated windows of each prepared point-returning α7 MSM with one ordered
  Horner fold. This removes 567 redundant projective doublings per full-window
  evaluation. A one-Action benchmark showed no regression. On the same commit,
  a 400-pair, six-worker AMD Linux benchmark improved four-Action proofs by
  0.970 ms (0.285%). Verifier zero checks retain their paired-window schedule;
  proof bytes and public APIs are unchanged
  ([#320](https://github.com/zakura-core/common/pull/320)).
- Changed `Fp` and `Fq` `PartialEq` comparisons to variable-time operation,
  reducing isolated equality latency by approximately 36% on Apple M4 while
  retaining `ConstantTimeEq` for callers that explicitly require
  constant-time equality
  ([#330](https://github.com/zakura-core/common/pull/330)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Added

- Added `CurveExt::try_multiexp_vartime`, an optional variable-time multiscalar
  multiplication whose default implementation returns `None`; with the `glv`
  feature, Pallas and Vesta provide an optimized implementation that declines
  (returning `None`) input sizes it does not expect to speed up, and every
  scalar must be public.
- Added `CurveExt::batch_mul_same_scalar_vartime`, which multiplies every point
  in a slice by one shared scalar; the scalar must be public, and with the `glv`
  feature the Pallas and Vesta implementations batch the work shared across the
  points.
- Added `CurveExt::fft_vartime`, an unnormalized variable-time FFT over curve
  points that writes affine outputs and reports whether a specialized
  implementation ran; the default returns `false`, and Pallas and Vesta provide
  an implementation under the `glv` feature.
- Added `glv::Table::mul_decomposed_batch`, which multiplies several precomputed
  tables by one decomposed scalar while sharing the scalar's digit schedule
  across the whole batch.
- Added a `raw_coordinates` method to the Pallas and Vesta affine point types
  (available with the `alloc` feature), returning the stored coordinate pair
  directly, with the identity encoded as `(0, 0)`.
- Added the `deferred` cargo feature, which exposes the `deferred` module: the
  `DeferredField` trait and wide `Product` accumulator let callers accumulate
  multiple unreduced Montgomery products and perform a single reduction, for
  sums of products such as inner products.
- Added the `orbits` cargo feature, which enables reusable prepared fixed-base
  multiscalar zero-checks — `CurveExt::try_prepare_zero_check`, the object-safe
  `arithmetic::PreparedZeroCheck` trait, and the `glv::zero` module with
  `PreparedZeroMsm`, `CodebookMode`, and `combine_equations` — plus an
  additional multiscalar-multiplication backend that `try_multiexp_vartime`
  selects per input; everything gated by this feature runs in variable time and
  requires public inputs.
- Added the `multicore` cargo feature (which implies `glv`), running the
  variable-time multiscalar multiplications, curve FFTs, and batched curve
  operations in parallel on a Rayon thread pool.
- Added the opt-in `aarch64-asm` cargo feature, which compiles an assembly
  field-arithmetic backend on Apple AArch64 targets for faster field and curve
  operations; it has no effect on other targets.

### Changed

- Renamed the package from `pasta_curves` to `zakura-pasta-curves`; the library
  target keeps its original name, so existing `use` paths compile unchanged.
- Updated `ff` and `group` from 0.13 to 0.14, with random sampling moving from
  `rand_core` 0.6 to `rand`/`rand_core` 0.10; consumers see the reorganized
  trait surfaces — affine-point methods now come from the new
  `group::CurveAffine` trait, `group::Curve::AffineRepr` is renamed to `Affine`,
  and `Group::random`/`Field::random` gain fallible `try_random` counterparts.
- Sped up field and curve arithmetic across all targets; scalar multiplication,
  batch normalization to affine, square roots, and hashing to the curve are
  faster with no changes to the API.
- Raised the minimum supported Rust version to 1.91 and migrated the crate to
  the 2024 edition.

## Record of Fork

`zakura-pasta-curves` began as a fork of the `pasta_curves` crate and has been
developed independently in this repository since. This changelog starts at the
fork point: history up to that point is documented in the repository the code
was forked from, and this crate's version lineage restarted at `1.0.0` rather
than continuing the original `0.5.2` numbering.

- Forked from: `pasta_curves 0.5.2`, published from
  [zcash/pasta_curves](https://github.com/zcash/pasta_curves) at commit
  [`c41c5149`](https://github.com/zcash/pasta_curves/commit/c41c5149d8e6deebada48afa5ed8fadce3ff875c).
- Imported into this repository in commit `16d18d2a43d0aecdfcf9e9d02469c16ebf20e50b`.
