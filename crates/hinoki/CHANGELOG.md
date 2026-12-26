# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

### Changed

- Reduced peak proving heap for circuits with a prepared binary projection
  by folding the first three ring-switch rounds before allocating the
  binary weight columns. In the 5×5 Ironwood payment benchmark, peak heap
  fell by 53 MiB on both hosts and proving time fell by 18% on Linux and
  5% on macOS ([#1084](https://github.com/zakura-core/common/pull/1084)).

## [0.2.1] - 2026-12-25

### Changed

- Sped up witness generation for circuits with a binary witness. The binary
  gates of a carry chain are now evaluated a word at a time, which makes that
  stage of proving about three times faster
  ([#1051](https://github.com/zakura-core/common/pull/1051)).
- Keys hold one copy of the blocks that repeat between
  `BinaryCircuitBuilder::projection_boundary` calls. Building a key and
  proving use less memory, and proofs are faster. Key digests and proofs are
  unchanged ([#1064](https://github.com/zakura-core/common/pull/1064)).
- Circuits that use `BinaryCircuitBuilder::projection_boundary` now evaluate
  blocks a word at a time, speeding up witness generation without changing
  key digests or proofs
  ([#1071](https://github.com/zakura-core/common/pull/1071)).

### Fixed

- Proving keys of circuits with temporary products no longer keep an
  evaluation schedule, which took gigabytes for a large circuit and sped
  nothing up ([#1058](https://github.com/zakura-core/common/pull/1058)).

## [0.2.0] - 2026-12-25

### Added

- Added the `device-key` feature for preparing serialized proving keys and
  `device-prover` for using them on devices without `std` ([#956](https://github.com/zakura-core/common/pull/956),
  [#960](https://github.com/zakura-core/common/pull/960)).
- Hinoki enforces the widths that a circuit requires with
  `ConstraintSystem::require_advice_width`, at no cost beyond the bits of each
  cell ([#1010](https://github.com/zakura-core/common/pull/1010)).
- Added an experimental masked layer for temporary binary products, behind
  the `unstable-temporary-products` feature
  ([#988](https://github.com/zakura-core/common/pull/988)).
- Hinoki callers can opt into eliminating private arithmetic cells when
  the rewritten gates fit within degree six ([#998](https://github.com/zakura-core/common/pull/998)).

### Changed

- Switched codeword commitments to personalized BLAKE2s-256, transcripts,
  key digests and proof of work to BLAKE2s, and byte streams to BLAKE2Xs.
  Regenerate proofs, key digests and serialized device keys
  ([#981](https://github.com/zakura-core/common/pull/981),
  [#982](https://github.com/zakura-core/common/pull/982),
  [#1022](https://github.com/zakura-core/common/pull/1022)).
- Sped up proof-of-work searches on x86-64 with AVX2 and on AArch64.
  With `multicore`, workers share larger searches ([#1046](https://github.com/zakura-core/common/pull/1046),
  [#1052](https://github.com/zakura-core/common/pull/1052)).
- `BinaryCircuitBuilder::build` now returns a `Result` so that a temporary
  product without a following gate reports a construction error
  ([#988](https://github.com/zakura-core/common/pull/988)).

## [0.1.0] - 2026-12-23

### Added

- Added an experimental prover and verifier for Halo 2 circuits over Pallas.
  `HinokiKey` and `HinokiProof` support proofs with a packed binary witness
  ([#950](https://github.com/zakura-core/common/pull/950)).
  The soundness and zero-knowledge analysis is incomplete.
- Added `BinaryCircuitBuilder` support for binding binary circuits to cells
  with a shared context ([#951](https://github.com/zakura-core/common/pull/951)).

## Record of Fork

The Hinoki backend moved from `zakura-halo2-proofs` into its own crate in
[commit 3065edc1](https://github.com/zakura-core/common/commit/3065edc1).
It retains an independent package version, initially `0.1.0`.
