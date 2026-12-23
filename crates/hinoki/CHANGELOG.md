# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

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
