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

- `Vector::read_bytes_from_slice` checks that a length-prefixed byte vector
  fits in the input before allocating it
  ([#1344](https://github.com/zakura-core/common/pull/1344)).

### Fixed

- A truncated length-prefixed byte vector now produces the same end-of-input
  error message in the slice and stream readers
  ([#1345](https://github.com/zakura-core/common/pull/1345)).

## [8.0.0-alpha.2] - 2026-12-19

### Added

- Added `NetworkUpgrade::Nu9` and `BranchId::Nu9`. This breaks exhaustive
  matches that omit NU9. The prototype uses the provisional
  branch ID `0x3d9f_4c21` and has no Mainnet or Testnet activation height
  ([#925](https://github.com/zakura-core/common/pull/925)).
- Added `LocalNetwork::nu9`. Existing struct literals must specify the new
  field. Set `nu9: None` to keep the current schedule or use `Some(height)` to
  activate NU9 locally ([#925](https://github.com/zakura-core/common/pull/925)).
- Added `consensus::nu8_activation_height` to find the first height governed by
  NU8 or a later upgrade, even when the local schedule skips NU8
  ([#925](https://github.com/zakura-core/common/pull/925)).

## [7.0.0] - 2026-12-14

### Changed

- Renamed the NU7.1 upgrade to NU8: `NetworkUpgrade::Nu7_1` and
  `BranchId::Nu7_1` are now `Nu8`, `LocalNetwork::nu7_1` is now `nu8`, and
  `consensus::NU7_1_TARGET_SPACING`, `NU7_1_SAPLING_BLOCK_IO_LIMIT`,
  `NU7_1_ORCHARD_PROTOCOL_BLOCK_ACTION_LIMIT` and `NU7_1_GLOBAL_SHIELDED_BUDGET`
  now start with `NU8_`. `NetworkUpgrade::Nu8` displays as `Nu8`
  ([#787](https://github.com/zakura-core/common/pull/787)).
- Changed the consensus branch ID of `BranchId::Nu8` from the placeholder
  `0xfffffffe` to `0x42e13092`. `BranchId::try_from(0xfffffffe)` now fails
  ([#787](https://github.com/zakura-core/common/pull/787)).
- `constants::V7_VERSION_GROUP_ID` is now `0x8787A320`, the value ZIP 248
  assigns, in place of the placeholder `0xFFFFFFF7`. A v7 transaction encoded
  or signed with the placeholder does not parse or verify under the new value
  ([#823](https://github.com/zakura-core/common/pull/823)).
- Set the NU8 activation height for Testnet to 4726000: `TEST_NETWORK` now
  returns `Some(4726000)` from `activation_height(NetworkUpgrade::Nu8)` and
  selects `BranchId::Nu8` from that height onward. Mainnet has no NU8
  activation height
  ([#853](https://github.com/zakura-core/common/pull/853)).
- NU8 keeps NU7's 25-second spacing in ZIP 318 scheduling, anchor boundaries
  and rolling expiry, because Zakura backed out ZIP 223's 20-second blocks
  ([zakura#2874](https://github.com/zakura-core/zakura/pull/2874)).
  `NU8_TARGET_SPACING` is now 25, and `NU8_SAPLING_BLOCK_IO_LIMIT`,
  `NU8_ORCHARD_PROTOCOL_BLOCK_ACTION_LIMIT` and `NU8_GLOBAL_SHIELDED_BUDGET`
  equal the NU7 limits
  ([#853](https://github.com/zakura-core/common/pull/853)).
- Set the NU8 activation height for Mainnet to 3685000: `MAIN_NETWORK` now
  returns `Some(3685000)` from `activation_height(NetworkUpgrade::Nu8)` and
  selects `BranchId::Nu8` from that height onward
  ([#911](https://github.com/zakura-core/common/pull/911)).

## [6.0.0-rc.1] - 2026-11-29

### Added

- Added `NetworkUpgrade::Nu7_1` and `BranchId::Nu7_1`, the upgrade that is
  expected to deploy the ZIP 248 v7 transaction format. It has no Mainnet or
  Testnet activation height, and its branch ID `0xfffffffe` is a placeholder
  until a deployment ZIP assigns one. Both enums are exhaustive, so the new
  variants break downstream exhaustive matches
  ([#751](https://github.com/zakura-core/common/pull/751)).
- Added `LocalNetwork::nu7_1`, which is a breaking change for code that builds
  `LocalNetwork` with a struct literal
  ([#751](https://github.com/zakura-core/common/pull/751)).
- Added `constants::V7_TX_VERSION` and `constants::V7_VERSION_GROUP_ID`. ZIP 248
  has not assigned the version group ID, so `0xFFFFFFF7` is a placeholder
  ([#751](https://github.com/zakura-core/common/pull/751)).

### Changed

- ZIP 318 scheduling, anchor boundaries and rolling expiry support 20-second
  blocks. Use `BlockSpacing::target_spacing_seconds` or the duration methods in
  place of `blocks_per_reference_block`, whose integer result cannot represent
  the new spacing ratio ([#755](https://github.com/zakura-core/common/pull/755)).

## [5.0.0] - 2026-11-02

### Added

- Added `encoding::Vector::read_bytes` and `encoding::Array::read_bytes`,
  which decode byte vectors in bulk with the same results and errors as
  per-byte `Vector::read` and `Array::read`
  ([#631](https://github.com/zakura-core/common/pull/631)).

## [4.0.0] - 2026-10-20

### Added

- Added network-aware block spacing and anchor grids for ZIP 318, preserving reference durations across NU7 activation ([#593](https://github.com/zakura-core/common/pull/593)).
- Added named NU7 block limits for Sapling spends and outputs, Orchard-family actions, and the combined shielded budget ([#598](https://github.com/zakura-core/common/pull/598)).

### Changed

- Scaled ZIP 318 anchor boundaries and rolling expiry by the NU7 spacing ratio. Pool-migration constants and the expiry function now require block spacing, and boundary methods belong to the anchor grid ([#593](https://github.com/zakura-core/common/pull/593)).
- Set the NU7 activation height for Mainnet to 3543405: `MAIN_NETWORK` now
  returns `Some(3543405)` from `activation_height(NetworkUpgrade::Nu7)` and
  selects `BranchId::Nu7` from that height onward
  ([#616](https://github.com/zakura-core/common/pull/616)).

### Removed

- Removed `memuse::DynamicUsage` implementations for `TxId`, `BlockHeight`, `TxIndex`, `ZatBalance` and the network and upgrade types, together with the `memuse` dependency. Code that measured these types with `dynamic_usage()` no longer compiles
  ([#589](https://github.com/zakura-core/common/pull/589)).

## [3.0.0] - 2026-10-13

### Added

- Added `zcash_protocol::encoding` with `MAX_COMPACT_SIZE`, `CompactSize`,
  `Vector`, `Array`, `Optional`, and `ReverseHex`, preserving the
  `zcash_encoding 0.4.0` API and serialization behavior, including writing
  values above the reader's maximum
  ([#540](https://github.com/zakura-core/common/pull/540)).

### Changed

- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.2.0] - 2026-09-30

### Changed

- Set the NU7 activation height for Testnet to 4465026: `TEST_NETWORK` now
  returns `Some(4465026)` from `activation_height(NetworkUpgrade::Nu7)` and
  selects `BranchId::Nu7` from that height onward. The Mainnet activation
  height remains unscheduled
  ([#534](https://github.com/zakura-core/common/pull/534)).

## [2.0.0] - 2026-09-23

### Added

- Added the `zakura-protocol` package as a source-compatible fork of
  `zcash_protocol 0.10.5`, preserving the `zcash_protocol` library target and
  public API ([#471](https://github.com/zakura-core/common/pull/471)).
- Exposed NU7 and consensus branch ID `0x77190AD9` without requiring the
  `zcash_unstable="nu7"` configuration flag; predefined Mainnet and Testnet
  parameters remain unscheduled
  ([#474](https://github.com/zakura-core/common/pull/474),
  [#492](https://github.com/zakura-core/common/pull/492)).

### Changed

- Renamed the package from `zcash_protocol` to `zakura-protocol`; the library
  target keeps its original name, so existing `use` paths compile unchanged.
- Raised the minimum supported Rust version from 1.88 to 1.91.

### Fixed

- Made local consensus epoch bounds follow the next configured activation,
  including partial upgrade schedules
  ([#474](https://github.com/zakura-core/common/pull/474)).

## Record of Fork

`zakura-protocol` began as a fork of the `zcash_protocol` crate and has been
developed independently in this repository since. This changelog starts at the
fork point: history up to that point is documented in the repository the code
was forked from, and this crate's version lineage follows the Zakura Common
workspace rather than continuing the original `0.10.5` numbering.

- Forked from: `zcash_protocol 0.10.5`, published from
  [zcash/librustzcash](https://github.com/zcash/librustzcash) at commit
  [`97aefdc3`](https://github.com/zcash/librustzcash/commit/97aefdc39a037da9c4f19a0e8a450d2c7932f53e).
- Imported into this repository in commit `80583d0e88b8550b621c59fd1c2db8bf8c1d7e79`.
