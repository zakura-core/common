# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [7.0.0-alpha.3] - 2026-12-06

### Changed

- Pass a `bundle::SignatureDigests` to `pczt::Bundle::finalize_io` and
  `Bundle<pczt::Unbound, V>::apply_binding_signature`. For v7, supply one digest
  per spend and a separate binding digest. For earlier transactions, wrap the
  shared digest with `SignatureDigests::shared`. Both roles report a spend-count
  mismatch. The binding step now returns `Result<_, pczt::BindingError>` and
  identifies the spend if its signature fails to verify
  ([#817](https://github.com/zakura-core/common/pull/817)).

## [6.0.0-rc.1] - 2026-11-29

### Added

- Added `bundle::SignatureDigests`, the digests that the signatures of a bundle
  sign. A `[u8; 32]` converts into it for bundles whose signatures share one
  digest. `SignatureDigests::per_signature` holds one digest per spend and one
  for the binding signature, as a ZIP 248 v7 transaction needs
  ([#753](https://github.com/zakura-core/common/pull/753)).
- `Builder::try_value_balance` returns an error when the requested amount type
  cannot represent the net balance ([#754](https://github.com/zakura-core/common/pull/754)).

### Changed

- Changed `Bundle::prepare`, `Bundle::apply_signatures`, and
  `BatchValidator::check_bundle` to take anything that converts into
  `bundle::SignatureDigests` instead of a `[u8; 32]` sighash, and `Bundle::sign`
  and `Bundle::append_signatures` to use each spend's own digest. Callers that
  pass a `[u8; 32]` keep their behaviour; a sighash produced with `.into()` now
  needs its type stated. `Bundle::prepare` now returns a `Result`.
  Per-signature digests must describe exactly as many spends as the bundle has:
  otherwise both signing entry points return the new
  `Error::SignatureDigestCount { expected, actual }`, and
  `BatchValidator::check_bundle` returns `false`. The PCZT roles still sign one
  shared digest, so they do not support v7 transactions yet
  ([#753](https://github.com/zakura-core/common/pull/753)).

## [5.1.0] - 2026-11-03

### Changed

- `CommitmentSum::into_bvk` multiplies by the value balance in variable time
  over only the balance's significant bits, instead of a constant-time
  multiplication by a full-width scalar. The value balance is public
  transaction data ([#673](https://github.com/zakura-core/common/pull/673)).
- `CommitmentSum::into_bvk` retains the computed binding verification key's
  point instead of serializing and decoding it, avoiding a redundant field
  inversion and square root
  ([#675](https://github.com/zakura-core/common/pull/675)).
- Batch validation retains the derived binding verification key through the
  signature queue, avoiding a second redundant decode during verification
  ([#675](https://github.com/zakura-core/common/pull/675)).
- Spend preparation reuses the stored randomized verification-key point for
  affine coordinates and the existing small-order check, and signature
  batching retains the key instead of decoding it again
  ([#677](https://github.com/zakura-core/common/pull/677)).

## [5.0.0] - 2026-11-02

### Added

- Added `ValueCommitment::try_point`, which decompresses and validates the
  commitment on demand, and `ValueCommitment::from_bytes_unvalidated`
  ([#638](https://github.com/zakura-core/common/pull/638)).
- Added `CommitmentSum::try_sum`, which sums value commitments or returns
  `None` if any of them is not a valid point that is not of small order
  ([#638](https://github.com/zakura-core/common/pull/638)).

### Changed

- Stopped enabling `bls12_381/bits` and `jubjub/bits` from the `circuit`
  feature, and removed the `bitvec` dependency ([#626](https://github.com/zakura-core/common/pull/626)).
- `ValueCommitment` holds its 32-byte encoding instead of a Jubjub point.
  `to_bytes` returns the stored bytes without recompressing, and a parsed
  `cv` is validated when a bundle is verified rather than when it is parsed.
  The set of accepted `cv` encodings is unchanged; rejection moves from
  parsing to verification
  ([#638](https://github.com/zakura-core/common/pull/638)).
- Building a bundle with no spends and no outputs no longer derives its binding
  keys before discarding it, which makes coinbase construction for transparent
  or Orchard-only payouts cheaper
  ([#659](https://github.com/zakura-core/common/pull/659)).

- With the `multicore` feature, `BatchValidator::check_bundle` parses a
  bundle's Groth16 proofs in parallel when it has 4 or more, which cut bundle
  preparation for a 374-spend Mainnet block by about a third
  ([#670](https://github.com/zakura-core/common/pull/670)).

### Removed

- Removed `ValueCommitment::as_inner`; use `try_point`. `CommitmentSum`'s
  `AddAssign` and `SubAssign` now take `&jubjub::ExtendedPoint`
  ([#638](https://github.com/zakura-core/common/pull/638)).
- Removed `Add<&ValueCommitment>` and `Sub<&ValueCommitment>` for
  `ValueCommitment`, `Add<&ValueCommitment>` for `CommitmentSum`, and
  `Sum<ValueCommitment>` and `Sum<&ValueCommitment>` for `CommitmentSum`,
  which could not fail on an invalid commitment; use `CommitmentSum::try_sum`
  ([#638](https://github.com/zakura-core/common/pull/638)).

## [4.0.0] - 2026-10-20

### Added

- Added `builder::Builder::build_coinbase`, which builds a coinbase bundle
  without extended spending keys; dummy notes keep their existing
  derivation and random-number consumption
  ([#587](https://github.com/zakura-core/common/pull/587)).
- Added the default-enabled `wallet` feature gating the ZIP 32 wallet
  derivation APIs; builds with `--no-default-features` keep the
  verification and direct-address APIs without the derivation dependency
  ([#587](https://github.com/zakura-core/common/pull/587)).

### Changed

- Updated the indexed-address derivation backend to AES 0.9 and FPE 0.7,
  sharing cipher 0.5 with note encryption while preserving address formats
  and public interfaces
  ([#565](https://github.com/zakura-core/common/pull/565)).

### Removed

- Removed `memuse::DynamicUsage` implementations for bundles, spend and output descriptions, compact outputs, `SaplingDomain` and prepared incoming viewing keys, together with the `memuse` dependency. Code that measured these types with `dynamic_usage()` or required `T: DynamicUsage` no longer compiles and must estimate sizes itself
  ([#589](https://github.com/zakura-core/common/pull/589)).

## [3.0.0] - 2026-10-13

### Added

- Added the opt-in `pinned-vk-only` feature and
  `circuit::pinned_verifying_keys()` accessor for the canonical Sapling keys,
  without bundled proving parameters. Added checked, size-bounded
  `SpendVerifyingKey::read` and `OutputVerifyingKey::read` constructors
  ([#556](https://github.com/zakura-core/common/pull/556)).

### Changed

- Changed public note-encryption, compact-output, output-description, and
  recovery signatures and trait implementations to the
  `zakura-note-encryption` type family. Upstream byte wrappers and traits
  cannot be mixed with the fork
  ([#540](https://github.com/zakura-core/common/pull/540)).
- Generate dummy spent note addresses without indexed ZIP 32 derivation. Seeded
  dummy generation consumes additional randomness
  ([#551](https://github.com/zakura-core/common/pull/551)).
- Gate indexed ZIP 32 address generation and diversifier-index recovery behind
  the default-enabled `zip32-addresses` feature. Consumers disabling default
  features must opt in to retain these APIs; key derivation, direct address
  construction, and note decryption remain available without FF1
  ([#552](https://github.com/zakura-core/common/pull/552)).
- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.1.0] - 2026-09-29

### Added

- Added reusable prepared keys for Sapling batch validation, avoiding
  repeated fixed G2 preparation across validators
  ([#491](https://github.com/zakura-core/common/pull/491)).

### Changed

- Sped up small mixed Spend and Output proof batches using joint prepared
  verification ([#496](https://github.com/zakura-core/common/pull/496)).
- Sped up Sapling Spend nullifier public-input packing
  ([#497](https://github.com/zakura-core/common/pull/497)).
- Sped up repeated Sapling batch validation by retaining prepared G2 terms
  inside Spend and Output verifying keys
  ([#499](https://github.com/zakura-core/common/pull/499)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Changed

- Renamed the package from `sapling-crypto` to `zakura-sapling-crypto`; the
  library target keeps its original name, so existing `use` paths compile
  unchanged.
- Updated `ff` and `group` from 0.13 to 0.14 and `rand`/`rand_core` from 0.8/0.6
  to 0.10; every RNG-accepting API (including the transaction builder, the
  prover traits, PCZT signing and proving, note encryption, and batch
  validation) now bounds its RNG parameter on the new `Rng` trait instead of
  `RngCore`, and the `test-dependencies` `Distribution<Node>` impl is now on
  `StandardUniform` instead of `Standard`.
- Replaced the `bellman` dependency with `zakura-bellman` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `bls12_381` dependency with `zakura-bls12-381` 1.0.0, whose
  types appear in this crate's API.
- Replaced the `jubjub` dependency with `zakura-jubjub` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `redjubjub` dependency with `zakura-redjubjub` 1.0.0, whose
  types appear in this crate's API.
- Replaced the public `constants::PEDERSEN_HASH_EXP_TABLE` lazy static with the
  function `constants::pedersen_hash_exp_table()`, which lazily builds and
  returns the same table as a `&'static [Vec<Vec<SubgroupPoint>>]`.
- Retained `zcash_note_encryption` 0.4, which still uses `rand_core` 0.6; the
  encryptor returned by `sapling_note_encryption` therefore takes a `rand_core`
  0.6 RNG in `encrypt_outgoing_plaintext`, even though this crate's own APIs now
  take `rand_core` 0.10 RNGs.
- Raised the minimum supported Rust version to 1.91 and migrated the crate to
  the 2024 edition.

## Record of Fork

`zakura-sapling-crypto` began as a fork of the `sapling-crypto` crate and has
been developed independently in this repository since. This changelog starts
at the fork point: history up to that point is documented in the repository
the code was forked from, and this crate's version lineage restarted at
`1.0.0` rather than continuing the original `0.7.0` numbering.

- Forked from: `sapling-crypto 0.7.0`, published from
  [zcash/sapling-crypto](https://github.com/zcash/sapling-crypto) at commit
  [`8186b407`](https://github.com/zcash/sapling-crypto/commit/8186b407b47b595a2ea4f04c73d59fdd83bd401f).
- Imported into this repository in commit `a57d014096a67071a2c6522a160c7e0dfbeff0f4`.
