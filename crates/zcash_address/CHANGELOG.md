# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.14] - 2027-01-01

### Changed

- The provisional prefix of a PIR discovery address is `zd` (`zdtest`, `zdregtest`) and no longer
  `zpir` (`zpirtest`, `zpirregtest`). Issue experimental `zpir` addresses again. `zu` addresses are
  unchanged ([#1519](https://github.com/zakura-core/common/pull/1519)).
- The encoding of a PIR discovery address has a byte of flags after the scheme, for later changes to
  how the sender makes the discovery tag. No flag is defined, and an address with one is rejected.
  The bytes of a receiver are unchanged
  ([#1519](https://github.com/zakura-core/common/pull/1519)).

## [8.0.0-alpha.13] - 2027-01-01

### Added

- With `hybrid-kem`, Unified Addresses can have the provisional prefix `zpir` (`zpirtest`,
  `zpirregtest`), which asks senders for PIR discovery tags. Such an address holds one hybrid
  Ironwood receiver and nothing else. Builds without `hybrid-kem` reject it
  ([#1514](https://github.com/zakura-core/common/pull/1514)).
- `unified::R2AddressPrefix::PirDiscovery`, and the prefixes as `HRP_UNIFIED_ADDRESS_R2_PIR` in
  `constants::{mainnet, testnet, regtest}`
  ([#1514](https://github.com/zakura-core/common/pull/1514)).

### Changed

- Hybrid Ironwood receivers no longer have a flags byte, so they are 1,612 bytes long. Issue all
  experimental hybrid addresses again, including those that did not ask for discovery tags
  ([#1514](https://github.com/zakura-core/common/pull/1514)).

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Added the `hybrid-kem` feature and a Unified Address codec for experimental `PQHybridIronwood`
  receivers (provisional typecode `0x05`, inline scheme `0x00`) on Mainnet, Testnet and Regtest.
  Unknown delivery schemes round-trip without enabling payments. A `0x05` item is read as a
  hybrid receiver or incoming key only when it is the sole item. Beside other items it stays
  opaque, so a build with the feature and one without accept the same addresses and keys
  ([#1450](https://github.com/zakura-core/common/pull/1450)).

### Changed

- Added a discovery flags byte after the scheme in experimental typecode 5 receivers.
  Reissue existing inline addresses ([#1479](https://github.com/zakura-core/common/pull/1479)).

## [7.0.0] - 2026-12-14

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
- Added `unified::PqReceiver`, a post-quantum receiver as the draft
  post-quantum transparent ZIP defines it: a scheme byte followed by the
  32-byte commitment an output carries, and the constants
  `unified::PQ_FORMAT_0`, `unified::PQ_COMMITMENT_BYTES` and
  `unified::PQ_RECEIVER_BYTES`
  ([#812](https://github.com/zakura-core/common/pull/812)).
- Added `unified::ParseError::PqItemInFullViewingKey`, returned for a Unified
  Full Viewing Key that holds a post-quantum item (typecode `0x04`)
  ([#833](https://github.com/zakura-core/common/pull/833)).
- Added `unified::testing::arb_r2_pq_address`, which generates
  Revision 2 `tu` addresses with a post-quantum receiver
  ([#833](https://github.com/zakura-core/common/pull/833)).
- Added `unified::Encoding::try_from_decoded_items`, which builds a unified
  container under the rules that `unified::Encoding::decode` applies. Use it to
  rebuild a decoded container from its items
  ([#833](https://github.com/zakura-core/common/pull/833)).
- Added integrator cases to `unified::pq_lookup::TEST_VECTORS_JSON`
  (`test-dependencies`): the lookup string of the published Bonsai
  known-answer public key on each network, the same key beside an Orchard
  receiver, and receivers with undefined scheme bytes. The public-key cases
  carry `public_key_hex`
  ([#885](https://github.com/zakura-core/common/pull/885)).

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
- A Revision 0 unified container with a post-quantum item (typecode `0x04`)
  is now rejected with `ParseError::NotDefinedInRevision`, on construction and
  on decoding. A post-quantum-only Revision 0 address fails with that error
  instead of `ParseError::OnlyTransparent`
  ([#833](https://github.com/zakura-core/common/pull/833)).
- `unified::Encoding::decode` now accepts a Unified Address that pairs a
  post-quantum receiver with receivers whose typecodes this crate does not
  recognise, as ZIP 316 requires of a Consumer. It still rejects P2PKH, P2SH
  and Sapling receivers with `ParseError::InvalidPqCompanion`.
  `unified::Encoding::try_from_items` still rejects every data item beside a
  post-quantum receiver except one Orchard receiver, because the post-quantum
  transparent ZIP forbids a Producer to write any other combination
  ([#833](https://github.com/zakura-core/common/pull/833)).
- `unified::testing::arb_typecodes` and `arb_unified_address` no
  longer generate a post-quantum receiver, because they generate Revision 0
  addresses ([#833](https://github.com/zakura-core/common/pull/833)).
- `unified::Encoding::decode` now accepts a unified string longer than
  4,194,368 characters, up to ZIP 316's limit of 4,194,368 bytes for the
  padded raw encoding. Decoders that use the earlier `CODE_LENGTH`, such as
  upstream `zcash_address`, reject these strings
  ([#835](https://github.com/zakura-core/common/pull/835)).
- **Breaking:** decoding a Revision 2 `tu` Unified Address containing only known
  shielded receivers returns `unified::ParseError::NoTransparentReceiverInR2TuAddress`.
  Exhaustive matches on the public error enum must handle this case
  ([#876](https://github.com/zakura-core/common/pull/876)).
- A newly constructed Revision 2 address with an unfamiliar receiver uses `tu`.
  If the other receivers leave the prefix ambiguous, decoding and re-encoding
  preserves either incoming prefix. Addresses with identical items and different
  prefixes compare unequal. Revision 2 still accepts uppercase and lowercase input
  ([#876](https://github.com/zakura-core/common/pull/876)).
- **Breaking:** `unified::ParseError` gains `InvalidPqItemLength`, which
  decoding and constructing a Revision 2 Unified Incoming Viewing Key return
  when its post-quantum item (typecode `0x04`) holds data that is empty or not
  a multiple of 33 bytes, as ZIP 273 requires
  ([#878](https://github.com/zakura-core/common/pull/878)).

### Fixed

- A Unified Full Viewing Key with a post-quantum item is now rejected on
  construction and on decoding, at every revision
  ([#833](https://github.com/zakura-core/common/pull/833)).
- `unified::Encoding::decode` now follows BIP 350 for Revision 2 strings: it
  accepts an all-uppercase string and rejects non-zero or excess padding bits,
  as `unified::pq_lookup::parse` does. Revision 0 strings decode as before
  ([#833](https://github.com/zakura-core/common/pull/833)).
- `unified::Encoding::encode` no longer panics on a container whose padded raw
  encoding is between about 2.62 MB and 4.19 MB.
  `unified::Bech32mZip316::CODE_LENGTH` counts characters, and it is now
  6,711,012: enough for ZIP 316's limit of 4,194,368 bytes behind any
  Human-Readable Part of up to 16 characters. `encode` can therefore write
  every container that `unified::Encoding::try_from_items` accepts
  ([#835](https://github.com/zakura-core/common/pull/835)).
- Validate opaque receivers with recognized typecodes when constructing Unified Addresses
  ([#848](https://github.com/zakura-core/common/pull/848)).
- Decoding and constructing a Unified Incoming Viewing Key now return
  `ParseError::InvalidPqCompanion` when it pairs a post-quantum item with a
  P2PKH, P2SH or Sapling item, as ZIP 273 requires. Such keys decoded before
  ([#878](https://github.com/zakura-core/common/pull/878)).
- Creating a new incoming viewing key with a post-quantum item now rejects
  any additional data item except Orchard. Importing and re-encoding a key
  preserves companions with unrecognised typecodes
  ([#878](https://github.com/zakura-core/common/pull/878)).
- `unified::Encoding::try_from_items` parses an opaque item with a recognized
  typecode in a Unified Full or Incoming Viewing Key, as it already did in a
  Unified Address, and refuses one with a metadata typecode. It accepted a
  malformed opaque item of a known typecode, so it built a viewing key whose
  encoding does not decode, and it kept a well-formed one opaque, so the
  encoding decoded to another value. A Revision 0 viewing key still keeps an
  opaque item with typecode 0x01, which has no meaning there
  ([#891](https://github.com/zakura-core/common/pull/891)).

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
