# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [7.0.0-alpha.3] - 2026-12-06

### Added

- Added `unified::PqReceiver`, a post-quantum receiver as the draft
  post-quantum transparent ZIP defines it: a scheme byte followed by the
  32-byte commitment an output carries, and the constants
  `unified::PQ_FORMAT_0`, `unified::PQ_COMMITMENT_BYTES` and
  `unified::PQ_RECEIVER_BYTES`
  ([#812](https://github.com/zakura-core/common/pull/812)).

### Changed

- A post-quantum receiver's data is now 33 bytes, the scheme byte then the
  commitment, under typecode `0x04` for output format 0. Addresses and lookup
  strings written with the previous 32-byte form no longer decode
  ([#812](https://github.com/zakura-core/common/pull/812)).
- Renamed `unified::PQ_BONSAI_TYPECODE` to `unified::PQ_FORMAT_0_TYPECODE`,
  and `unified::ParseError::InvalidBonsaiCompanion` to
  `unified::ParseError::InvalidPqCompanion`
  ([#812](https://github.com/zakura-core/common/pull/812)).
- `unified::PqScheme` gains `Unknown(u8)`, so a receiver whose scheme this
  crate does not know still decodes, with `from_byte` and `byte` in place of
  its typecode, format, scheme and length methods
  ([#812](https://github.com/zakura-core/common/pull/812)).
- `unified::Receiver::PqTransparent` now holds a `unified::PqReceiver`,
  `unified::DataTypecode::PqTransparent` carries no scheme, and
  `unified::pq_lookup::encode` takes a `unified::PqReceiver`
  ([#812](https://github.com/zakura-core/common/pull/812)).

## [7.0.0-alpha.2] - 2026-12-05

### Added

- Added a post-quantum transparent receiver to Unified Addresses:
  `unified::PqScheme` (`Bonsai`), `unified::DataTypecode::PqTransparent`,
  `unified::Receiver::PqTransparent`, and the provisional typecode
  `unified::PQ_BONSAI_TYPECODE` (`0x04`). A receiver carries the bare 32-byte
  commitment its output holds. It counts as a transparent receiver, so it may
  not be the only receiver of a Revision 0 address, it may be the only receiver
  of a Revision 2 `tu` address, and a `zu` address may not hold it. A
  Bonsai-bearing address may hold only Bonsai and optionally one Orchard
  receiver, and `unified::ParseError::InvalidBonsaiCompanion` rejects any other
  data item. No viewing key item is defined for `0x04` yet, so a viewing key
  keeps one as an unknown item. The typecode is provisional until the ZIP
  process assigns one
  ([#792](https://github.com/zakura-core/common/pull/792)).
- Added `unified::PqScheme::format` and `scheme`, the format (`0x00`) and
  scheme (`0x01`) bytes of the output that pays a scheme
  ([#792](https://github.com/zakura-core/common/pull/792)).
- Added `unified::pq_lookup`, which parses a lookup string: a ZIP 316 Revision 2
  `tu` address whose only data item is one post-quantum receiver, the form that
  names a post-quantum key to an indexer. `pq_lookup::parse` returns a
  `PqLookup` with the scheme, the commitment and the canonical string
  (lowercase, without metadata items), or a `PqLookupError`. It refuses strings
  longer than `pq_lookup::MAX_LENGTH` (256) before decoding, ignores Address
  Expiry items, and follows BIP 350 where the general decoder does not: it
  accepts an all-uppercase string and rejects non-zero padding bits.
  `pq_lookup::encode` writes the canonical string. With `test-dependencies`,
  `pq_lookup::TEST_VECTORS_JSON` holds the shared lookup vectors
  ([#793](https://github.com/zakura-core/common/pull/793)).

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
