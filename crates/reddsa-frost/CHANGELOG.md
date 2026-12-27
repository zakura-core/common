# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.9] - 2026-12-27

### Removed

- Removed the experimental `pallas-sensei` feature, which built the RedPallas
  ciphersuite on the Sensei Pallas arithmetic. The backend was experimental
  and unsupported, so removing it is not treated as a breaking change. Builds
  that use the default features or select `pallas-pasta` explicitly are
  unaffected ([#1180](https://github.com/zakura-core/common/pull/1180)).

## [5.0.0] - 2026-11-02

### Added

- Added the `pallas-sensei` feature gating the RedPallas ciphersuite through
  the native Pallas implementation; select at most one of `pallas-pasta` (the
  default) and `pallas-sensei`
  ([#624](https://github.com/zakura-core/common/pull/624)).

## [4.0.0] - 2026-10-20

### Added

- Added the default-enabled `pallas-pasta` feature gating the RedPallas
  ciphersuite; builds with `--no-default-features` must enable it to use
  RedPallas FROST
  ([#591](https://github.com/zakura-core/common/pull/591)).

## [3.0.0] - 2026-10-13

### Added

- Added a separate crate for RedJubjub and RedPallas FROST threshold signatures,
  including key generation, signing, and rerandomization APIs moved from
  `reddsa::frost` ([#544](https://github.com/zakura-core/common/pull/544)).

### Changed

- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## Record of Fork

`zakura-reddsa-frost` contains the FROST implementations extracted from
`zakura-reddsa`, retaining the source's licensing and provenance. It shares the
workspace version with the other published crates.

- Original source: `reddsa 0.5.2`, published from
  [ZcashFoundation/reddsa](https://github.com/ZcashFoundation/reddsa) at commit
  [`3792daa9`](https://github.com/ZcashFoundation/reddsa/commit/3792daa95e588c1af6bd4805105bfb6ea7e9ad49).
- Imported into this repository in commit
  `a57d014096a67071a2c6522a160c7e0dfbeff0f4`.
- Extracted from `crates/reddsa` after Common commit
  `64e30c21c1ba5aa0742c9a48f31d80e0dcdaa41f`.
