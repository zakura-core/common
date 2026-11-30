# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [0.1.2-rc.1] - 2026-11-29

### Changed

- Build the procedural macros against Sensei Shared 0.3.

## [0.1.1] - 2026-11-10

### Changed

- Generate prover code against Sensei Shared 0.2.0 and its Udon 0.3.0 types.

## [0.1.0] - 2026-10-31

### Added

- Enabled crates.io publication of Sensei's prover code generation macros
  ([#624](https://github.com/zakura-core/common/pull/624)).

## Record of Fork

`zakura-sensei-macros` is an original implementation imported into the Zakura
Common workspace in commit
[`5d4d6b82`](https://github.com/zakura-core/common/commit/5d4d6b82).
It retains an independent package version, initially `0.1.0`.
