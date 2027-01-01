# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.13] - 2027-01-01

### Changed

- A hybrid receiver that asks for PIR discovery encodes as a `zpir` address and no longer as a `zu`
  address with a flag. Its raw bytes do not carry the request
  ([#1514](https://github.com/zakura-core/common/pull/1514)).
- `address::Receiver::corresponds` matches the `zu` and `zpir` addresses of one hybrid receiver,
  because they hold the same keys ([#1514](https://github.com/zakura-core/common/pull/1514)).

## [8.0.0-alpha.12] - 2027-01-01

### Added

- Added the `hybrid-tags` feature exposing `hybrid::delivery::tags` (including
  `first_tag_from_raw`) without enabling `hybrid-kem`, `zcash_address/hybrid-kem`,
  `orchard`, `halo2`, or `libcrux-ml-kem`
  ([#1493](https://github.com/zakura-core/common/pull/1493)).

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Added experimental hybrid note delivery, recovery and discovery tags behind the optional
  `hybrid-delivery` feature. It enables `hybrid-kem` and uses the receivers and viewing keys
  from [#1451](https://github.com/zakura-core/common/pull/1451).
  Discovery uses BLAKE2b-256 for the key digest and tags.
  Encryption rejects non-V3 notes and mismatched recipients with distinct errors. Kemeleon
  encoding remains variable-time and for testing only
  ([#1432](https://github.com/zakura-core/common/pull/1432)).
- Added `PQHybridIronwood` receiver validation, Unified Address support and account key
  derivation behind the `hybrid-kem` feature ([#1451](https://github.com/zakura-core/common/pull/1451)).

- Added standalone Revision 2 PQHybridIronwood incoming viewing keys. External addresses now
  use a separate derivation root and must be reissued. Both scopes now use and recover all
  88 bits of the ZIP 32 index. This changes the ML-KEM key of change addresses too.
  Generic address requests now recognize standalone hybrid incoming keys. The change tag key
  and UFVK encoding are unchanged
  ([#1451](https://github.com/zakura-core/common/pull/1451)).
- Hybrid wallets can try a compact Ironwood note prefix with the full opaque
  payload before downloading the transaction for authentication
  ([#1457](https://github.com/zakura-core/common/pull/1457)).
- `hybrid::delivery::CompactCandidate::trial_decrypt_with_key` returns the key
  of a compact hybrid note along with the note
  ([#1478](https://github.com/zakura-core/common/pull/1478)).

### Changed

- Sped up standard Kemeleon encoding and decoding for experimental hybrid
  note delivery without changing its wire format. The `hybrid-delivery`
  feature also exposes compact encoding and decoding for experiments
  ([#1452](https://github.com/zakura-core/common/pull/1452)).
- Experimental hybrid delivery uses compact Kemeleon and retains the 32-byte
  discovery tag. Senders can now receive an encoding error after repeated
  rejection ([#1456](https://github.com/zakura-core/common/pull/1456)).
- Sped up compact Kemeleon encoding for experimental hybrid note delivery
  without changing the wire format or when senders retry
  ([#1458](https://github.com/zakura-core/common/pull/1458)).
- Hybrid compact trials now return the reconstructed Ironwood note. Memo
  authentication still requires the full ciphertext
  ([#1462](https://github.com/zakura-core/common/pull/1462)).
- Sped up compact Kemeleon decoding for experimental hybrid note delivery
  without changing the wire format or decoded ciphertexts
  ([#1464](https://github.com/zakura-core/common/pull/1464)).
- Hybrid delivery now uses random padding unless the recipient opts into PIR discovery
  with `with_pir_discovery(true)` ([#1479](https://github.com/zakura-core/common/pull/1479)).

## [8.0.0-alpha.9] - 2026-12-27

### Removed

- Removed the experimental `backend-sensei` feature, which forwarded the
  Sensei backend selection to `zakura-orchard`. The backend was experimental
  and unsupported, so removing it is not treated as a breaking change. Builds
  that use the default features or select `backend-halo2` explicitly are
  unaffected ([#1180](https://github.com/zakura-core/common/pull/1180)).

## [7.0.0] - 2026-12-14

### Added

- Added `UnifiedAddress::prune_retaining`, transparent-only Unified Addresses
  for keys without shielded items, P2SH receivers derived from P2SH viewing
  key items, and the `constants` module of key encoding prefixes, ported from
  upstream `zcash_keys` 0.17.0
  ([#782](https://github.com/zakura-core/common/pull/782)).
- Added `UnifiedAddress::with_pq_transparent_receiver`, which checks the Bonsai
  companion rule, and `has_pq_transparent` and `pq_transparent`.
  `prune_retaining` keeps the receiver when the requested typecodes include it.
  `Address::can_receive_as` doesn't count it as a transparent receiver until an
  output paying it can be built ([#792](https://github.com/zakura-core/common/pull/792)).
- Added `UnifiedAddress::from_pq_transparent_receiver`, which builds an address
  whose only receiver is a post-quantum one, with optional Address Expiry. It
  encodes only at ZIP 316 Revision 2, as a `tu` address
  ([#793](https://github.com/zakura-core/common/pull/793)).

### Changed

- **Breaking:** Unified Addresses and viewing keys carry ZIP 316 metadata
  items, encode at the most compatible ZIP 316 revision, and encode every
  receiver they hold ([#782](https://github.com/zakura-core/common/pull/782)).
- **Breaking:** the transparent component of `UnifiedFullViewingKey` and
  `UnifiedIncomingViewingKey` is one optional sum over a P2PKH key and a P2SH
  wallet policy ([#782](https://github.com/zakura-core/common/pull/782)).
- **Breaking:** `address::Address` boxes its large variants
  ([#782](https://github.com/zakura-core/common/pull/782)).
- **Breaking:** `AddressGenerationError::ShieldedReceiverRequired` is renamed
  `NoSatisfiableReceiver`
  ([#782](https://github.com/zakura-core/common/pull/782)).
- `UnifiedAddress::encode`, `UnifiedAddress::to_zcash_address`,
  `Address::encode` and `Address::to_zcash_address` encode an address with a
  post-quantum receiver at ZIP 316 Revision 2, as a `tu` address, and keep
  preferring Revision 0 for every other address
  ([#792](https://github.com/zakura-core/common/pull/792)).
- Unified Addresses with a post-quantum receiver encode it in the 33-byte
  form, and decode receivers of schemes this crate does not know
  ([#812](https://github.com/zakura-core/common/pull/812)).
- `UnifiedAddress::encode_revision` and `to_zcash_address_revision` return
  `UnifiedEncodingError::NotRepresentable` for an address with a post-quantum
  receiver at Revision 0
  ([#833](https://github.com/zakura-core/common/pull/833)).
- A Unified Address with a post-quantum receiver and an unknown receiver now
  decodes, keeps the unknown receiver and re-encodes to the same string.
  `UnifiedAddress::with_pq_transparent_receiver` still rejects an address that
  holds an unknown receiver
  ([#833](https://github.com/zakura-core/common/pull/833)).
- A wallet that decodes a Revision 2 address whose unfamiliar receivers leave
  its prefix ambiguous retains the original prefix when encoding it again,
  even when Revision 0 could represent its items. A pruned address with an
  unfamiliar receiver and an expiry compares equal after encoding and decoding
  ([#876](https://github.com/zakura-core/common/pull/876)).

### Deprecated

- `UnifiedFullViewingKey::transparent` and
  `UnifiedIncomingViewingKey::transparent` are deprecated in favor of `p2pkh`
  ([#782](https://github.com/zakura-core/common/pull/782)).

## [5.0.0] - 2026-11-02

### Added

- Added the `backend-sensei` feature forwarding the Orchard backend selection
  ([#624](https://github.com/zakura-core/common/pull/624)).
- Added `AddressStore::address_range_present`, a defaulted method a store
  can implement to report that every index in a range already has an
  address row; `generate_gap_addresses` then skips deriving that gap's
  addresses ([#636](https://github.com/zakura-core/common/pull/636)).

## [4.0.0] - 2026-10-20

### Added

- Added the default-enabled `backend-halo2` feature forwarding the Orchard
  backend selection; builds with `--no-default-features` and `orchard` must
  enable it ([#591](https://github.com/zakura-core/common/pull/591)).
- Added the default-enabled `wallet` feature gating the ZIP 32 wallet
  derivation APIs and forwarding `wallet` to the Orchard, Sapling, and
  transparent crates; builds with `--no-default-features` keep the
  verification and direct-address APIs
  ([#587](https://github.com/zakura-core/common/pull/587)).

### Changed

- Reduced the dependencies enabled by `zcashd-compat` for legacy wallet recovery.
  Legacy seeds produce the same recovery phrases and derived seeds as before
  ([#579](https://github.com/zakura-core/common/pull/579)).

## [3.0.0] - 2026-10-13

### Changed

- Updated transparent key dependency types to stable `bip32` 0.6 and
  `secp256k1` 0.33. Removed `Key::pubkey_with_context` and
  `Key::der_encode_with_context`; use `Key::pubkey` and `Key::der_encode`
  ([#545](https://github.com/zakura-core/common/pull/545)).
- Add the default-enabled `zip32-addresses` feature for Unified Address
  generation, diversifier-index recovery, gap-address generation, and address
  test generators. Consumers disabling default features must opt in to retain
  these APIs
  ([#552](https://github.com/zakura-core/common/pull/552)).
- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.0.0] - 2026-09-23

### Changed

- Replaced the `zcash_address 0.13`, `zcash_protocol 0.10`, and
  `zcash_transparent 0.10` dependencies with `zakura-address`,
  `zakura-protocol`, and `zakura-transparent` 2.0.0, whose types appear in
  this crate's API ([#471](https://github.com/zakura-core/common/pull/471)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Changed

- Renamed the package from `zcash_keys` to `zakura-keys`; the library target
  keeps its original name, so existing `use` paths compile unchanged.
- Replaced the `orchard` dependency with `zakura-orchard` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `sapling-crypto` dependency with `zakura-sapling-crypto` 1.0.0,
  whose types appear in this crate's API.
- Raised the minimum supported Rust version from 1.88 to 1.91.

## Record of Fork

`zakura-keys` began as a fork of the `zcash_keys` crate and has been developed
independently in this repository since. This changelog starts at the fork
point: history up to that point is documented in the repository the code was
forked from, and this crate's version lineage restarted at `1.0.0` rather than
continuing the original `0.16.1` numbering.

- Forked from: `zcash_keys 0.16.1`, published from
  [zcash/librustzcash](https://github.com/zcash/librustzcash) at commit
  [`cb356a7d`](https://github.com/zcash/librustzcash/commit/cb356a7def26d0bd8e1f21709951aeea137f58fa).
- Imported into this repository in commit `16d18d2a43d0aecdfcf9e9d02469c16ebf20e50b`.
