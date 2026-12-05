# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [7.0.0-alpha.1] - 2026-12-05

### Added

- Added [ZIP 316] Revision 2 support, ported from upstream `zcash_address`
  0.14.0: the `zu` and `tu` Unified Address prefixes and their Testnet and
  Regtest forms, the Revision 2 viewing key prefixes, metadata items
  (`unified::Uitem`, `unified::MetadataItem`, `unified::MetadataTypecode`)
  with the MUST-understand rule, Address Expiry Height and Address Expiry
  Time, transparent-only Unified Addresses, P2SH viewing key items, the
  `unified::Revision` type, and the `constants` module of address and
  container encoding prefixes
  ([#782](https://github.com/zakura-core/common/pull/782)).

### Changed

- **Breaking:** `unified::Typecode` is now `Typecode::Data(DataTypecode)` or
  `Typecode::Metadata(MetadataTypecode)`, and containers hold
  `Uitem<Self::Item>` values, as in upstream `zcash_address` 0.14.0
  ([#782](https://github.com/zakura-core/common/pull/782)).
- **Breaking:** container items parse with `SealedItem::parse` in place of
  `TryFrom<(u32, &[u8])>`
  ([#782](https://github.com/zakura-core/common/pull/782)).
- Decoding rejects a typecode above the CompactSize bound and a container that
  can't be decoded ([#782](https://github.com/zakura-core/common/pull/782)).
- F4Jumble accepts inputs of 38 bytes or more, down from 48, so a
  transparent-only Revision 2 address with one P2PKH receiver encodes
  ([#782](https://github.com/zakura-core/common/pull/782)).

## [3.0.0] - 2026-10-13

### Changed

- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.0.0] - 2026-09-23

### Added

- Added the `zakura-address` package as a source-compatible fork of
  `zcash_address 0.13.0`, preserving the `zcash_address` library target and
  public API ([#471](https://github.com/zakura-core/common/pull/471)).

### Changed

- Renamed the package from `zcash_address` to `zakura-address`; the library
  target keeps its original name, so existing `use` paths compile unchanged.
- Replaced `zcash_protocol` with the `zakura-protocol` package while preserving
  the `zcash_protocol` dependency key and public type paths.
- Raised the minimum supported Rust version from 1.88 to 1.91.

## Record of Fork

`zakura-address` began as a fork of the `zcash_address` crate and has been
developed independently in this repository since. This changelog starts at the
fork point: history up to that point is documented in the repository the code
was forked from, and this crate's version lineage follows the Zakura Common
workspace rather than continuing the original `0.13.0` numbering.

- Forked from: `zcash_address 0.13.0`, published from
  [zcash/librustzcash](https://github.com/zcash/librustzcash) at commit
  [`97aefdc3`](https://github.com/zcash/librustzcash/commit/97aefdc39a037da9c4f19a0e8a450d2c7932f53e).
