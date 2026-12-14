# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [7.0.0-rc.1] - 2026-12-13

### Added

- Added `pczt::Input::sign_p2pkh_external` and `pczt::ExternalSignerError`, which
  sign a P2PKH input with a key held outside the process, such as on a hardware
  wallet. They are available without the `transparent-inputs` feature
  ([#836](https://github.com/zakura-core/common/pull/836)).
- Added `pq::threshold::MAX_BODY_KEYS` (`200`), and extended
  `pq::threshold::Threshold::from_body` to recognize the full ZIP 374
  threshold body range (`1 <= n <= 200` candidate keys and
  `1 <= k <= min(n, 20)` required signatures) while `Threshold::sorted`
  keeps ZIP 48's `2..=20` policy bounds
  ([#894](https://github.com/zakura-core/common/pull/894)).
- Wallets can check Bonsai signatures for the smallest qualifying counters with
  `pq::bonsai::is_canonical` ([#905](https://github.com/zakura-core/common/pull/905)).

### Changed

- The `bip32` requirement now admits `0.6.0-pre.1`, so a hardware wallet that
  pins that pre-release can use the PCZT signer. Builds with
  `transparent-inputs` still resolve `0.6.0`
  ([#836](https://github.com/zakura-core/common/pull/836)).
- Updated Bonsai to `zpq-blake2-160` 0.4.0-rc.3. The signer clears its temporary
  40-byte secret after key generation. Callers still own and clear the original
  60-byte seed. Existing RC2 keys and signatures remain compatible
  ([#904](https://github.com/zakura-core/common/pull/904)).
- Fetch Bonsai 0.4.0-rc.3 from crates.io. The signing and verification code is unchanged
  ([#908](https://github.com/zakura-core/common/pull/908)).

### Fixed

- `pczt::Bundle::finalize_spends` no longer clears
  `required_time_lock_time` or `required_height_lock_time` on finalized
  legacy transparent inputs, matching ZIP 374 so the Transaction
  Extractor computes the same `nLockTime` that signatures committed to
  ([#894](https://github.com/zakura-core/common/pull/894)).
- `PqOutput::committing_to` now checks conditional balance, operation counts,
  and forbidden opcodes before a wallet commits funds to a script
  ([#901](https://github.com/zakura-core/common/pull/901)).

## [7.0.0-alpha.8] - 2026-12-11

### Added

- Added `pq::threshold::Threshold`, the k-of-n post-quantum body from
  ZIP 273 over up to 20 sorted keys. It builds the body and its
  commitment, reads a body back, and writes the spending script from the
  cosigners' signatures. It checks each selected signature's length and
  queries each key at most once
  ([#880](https://github.com/zakura-core/common/pull/880)).

## [7.0.0-alpha.7] - 2026-12-10

### Added

- `builder::Error::DuplicatePrevout` reports an input whose outpoint another
  input of the transaction already spends. `builder::Error` is not
  `#[non_exhaustive]`, so an exhaustive match on it must handle the new variant
  ([#890](https://github.com/zakura-core/common/pull/890)).

## [7.0.0-alpha.6] - 2026-12-10

### Added

- `pq::output::commitment_to` and `pq::output::COMMITMENT_PERSONALIZATION`,
  the format 0 commitment to a PQ spending script
  ([#862](https://github.com/zakura-core/common/pull/862)).

### Changed

- `PqOutput::committing_to` now refuses a body that every spend would
  reject, using `pq::check_body`, so a wallet cannot lock coins to a script
  that holds a refused opcode. It previously checked only the body's size
  ([#855](https://github.com/zakura-core/common/pull/855)).
- A format 0 PQ output now commits to its spending script with BLAKE2b-256
  personalized with `ZcashIP273Script`, instead of SHA-256. Every PQ output
  commitment and PQ address changes: `pq::output::PqOutput::committing_to`,
  `pq::output::PqOutput::authenticate_spend` and `pq::single_key::commitment`
  all use the new hash
  ([#862](https://github.com/zakura-core/common/pull/862)).
- The Bonsai checker verifies raw signatures with implicit SIGHASH_ALL for v7 PQ inputs ([#865](https://github.com/zakura-core/common/pull/865)).
- Replaced `pq::output::signing_context(network, parameters)` with
  `pq::output::SIGNING_CONTEXT`. All networks use the same six bytes,
  `ZcashT`. The v7 signature digest commits to the spent output's format
  and scheme. PQ signatures made with the previous network-specific
  contexts fail verification under the new context
  ([#871](https://github.com/zakura-core/common/pull/871)).
- Removed the network argument from `pq::output::PqOutput::verify_spend`
  ([#871](https://github.com/zakura-core/common/pull/871)).
- Updated `zpq-blake2-160` to the published 0.4.0-rc.2 release. Bonsai now takes the signing context itself and binds it to
  the message as FIPS 205 pure SLH-DSA does: a zero byte, the context length,
  the context, then the message. `pq::bonsai::SigningKey::sign` and
  `pq::bonsai::verify` keep their signatures and pass the context through
  instead of prefixing it, so every PQ signature changes. The release also
  derives different keys from the same seeds, so PQ public keys change, and
  with them the output commitments and addresses made from them. Keep the
  previous implementation to restore earlier keys and verify their
  signatures, and give new keys a fresh public seed
  ([#872](https://github.com/zakura-core/common/pull/872)).

## [7.0.0-alpha.5] - 2026-12-07

### Changed

- **Breaking:** Bonsai now uses `zpq-blake2-160` 0.4.0-rc.1. The first 40 bytes of
  the 60-byte seed form one secret. The revised key derivation and tree hash change
  public keys and signatures. Keep the 0.3.0 implementation to recover old keys
  or verify old signatures.

## [7.0.0-alpha.4] - 2026-12-06

### Changed

- PQ transparent scheme 1 now uses Bonsai with BLAKE2s and BLAKE2b.
  The same seed produces a different public key. SHA-2 signatures no longer
  verify, even though the key and signature lengths are unchanged
  ([#838](https://github.com/zakura-core/common/pull/838)).

## [7.0.0-alpha.3] - 2026-12-06

### Changed

- `pq::ParameterSet::from_address_scheme` returns `None` for an address
  scheme with no parameter set, so a sender refuses that payment before
  building it
  ([#812](https://github.com/zakura-core/common/pull/812)).

## [7.0.0-alpha.2] - 2026-12-05

### Added

- Added `pq::ParameterSet::address_scheme` and `from_address_scheme`, which
  convert between a parameter set and the `zcash_address::unified::PqScheme`
  that a Unified Address receiver names
  ([#806](https://github.com/zakura-core/common/pull/806)).
- Added `pq::PQ_SCHEME_BONSAI`, the scheme number of Bonsai within format 0
  ([#810](https://github.com/zakura-core/common/pull/810)).

### Changed

- `pq::ParameterSet::check_budget` and `pq::output::PqSpend::sig_op_count`
  now never exceed twenty checks, whatever the size of the input script
  ([#810](https://github.com/zakura-core/common/pull/810)).

## [7.0.0-alpha.1] - 2026-12-05

### Added

- Added `zip48::P2shFullViewingKey`, `zip48::P2shIncomingViewingKey` and the
  P2SH viewing key items that ZIP 316 Revision 2 carries
  ([#782](https://github.com/zakura-core/common/pull/782)). Their constructors and
  parsers refuse a repeated cosigner public key with
  `P2shViewingKeyError::DuplicatePubKeys`, as `zip48::FullViewingKey::standard`
  does.
- Added the `pq` module, which verifies spends of post-quantum (Bonsai)
  transparent outputs: `pq::output::PqOutput` with `authenticate_spend` and
  `verify_spend`, `pq::single_key`, `pq::ParameterSet`, and the Bonsai
  primitives in `pq::bonsai`
  ([#790](https://github.com/zakura-core/common/pull/790)).

### Changed

- Bonsai is now the crates.io `zpq-sha2-160` 0.2.0 release instead of a git
  revision. Its domain-separation labels all carry v1, so Bonsai keys and
  signatures differ from those made with the earlier revision
  ([#802](https://github.com/zakura-core/common/pull/802)).

## [6.0.0-rc.1] - 2026-11-29

### Added

- Added `builder::TransparentBuilder::build_v7_coinbase`, which builds the
  outputs-only transparent bundle of a ZIP 248 v7 coinbase transaction
  ([#754](https://github.com/zakura-core/common/pull/754)).

## [5.0.0] - 2026-11-02

### Changed

- Sped up `Script::read` by reading script bytes in bulk
  ([#631](https://github.com/zakura-core/common/pull/631)).
- Changed the script types in public signatures, such as `address::Script`
  and `TransparentAddress::script`, from the `zcash_script` package to
  `zakura-zcash-script`. Import paths are unchanged, but upstream
  `zcash_script` types cannot be mixed with the fork's
  ([#634](https://github.com/zakura-core/common/pull/634)).

### Fixed

- Fixed signing P2SH multisig inputs whose redeem script contains an
  uncompressed public key. `Bundle::apply_signatures` now signs for keys in
  either encoding, and the PCZT spend finalizer uses the signatures for the
  compressed keys, returning `UncompressedPubkeyInScript` only when they do not
  meet the threshold
  ([#641](https://github.com/zakura-core/common/pull/641)).
- Fixed signed P2SH multisig spends with 4–7 keys, whose redeem script
  pushes the previous encoding broke
  ([#647](https://github.com/zakura-core/common/pull/647)).

### Security

- Changed `zip48::FullViewingKey::standard` to reject repeated public keys
  with the new `FullViewingKeyError::DuplicatePubKeys`. A repeated key let
  its holder count once per occurrence toward the multisig threshold
  ([#641](https://github.com/zakura-core/common/pull/641)).

## [4.0.0] - 2026-10-20

### Added

- Added the default `pczt` feature, which gates the `pczt` module and
  `builder::TransparentBuilder::build_for_pczt`, and the `bip32` feature, which
  gates the conversions between `keys::TransparentKeyScope` /
  `keys::NonHardenedChildIndex` and `bip32::ChildNumber`
  ([#580](https://github.com/zakura-core/common/pull/580)).
- Added the default-enabled `wallet` feature gating the ZIP 32 wallet
  derivation APIs; builds with `--no-default-features` keep the
  verification and direct-address APIs without the derivation dependency
  ([#587](https://github.com/zakura-core/common/pull/587)).
- Added `coinbase::Error::InvalidBuilderConfiguration`, returned when a
  coinbase builder is given a standard transaction configuration, so
  that case is reported separately from `coinbase::Error::UnexpectedInputs`
  ([#587](https://github.com/zakura-core/common/pull/587)).

### Changed

- The `bip32` dependency is now optional and the `zcash_script` descriptor
  feature is requested only by `transparent-inputs`, so builds without default
  features and without `transparent-inputs` no longer compile BIP 32. Such
  builds that use the PCZT types or the `ChildNumber` conversions must enable
  `pczt` or `bip32`; `transparent-inputs` now implies `pczt`
  ([#580](https://github.com/zakura-core/common/pull/580)).

## [3.0.0] - 2026-10-13

### Changed

- Updated to stable `bip32` 0.6, `secp256k1` 0.33, and `zcash_script` 0.6 as
  required by the cipher backend migration. `TransparentSignatureContext` no
  longer has lifetime/type parameters; `prepare_transparent_signatures` and
  PCZT input signing/signature methods no longer accept a secp256k1 context
  ([#545](https://github.com/zakura-core/common/pull/545)).
- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.0.0] - 2026-09-23

### Added

- Added the `zakura-transparent` package as a source-compatible fork of
  `zcash_transparent 0.10.0`, preserving the `zcash_transparent` library target
  and public API ([#471](https://github.com/zakura-core/common/pull/471)).

### Changed

- Renamed the package from `zcash_transparent` to `zakura-transparent`; the
  library target keeps its original name, so existing `use` paths compile
  unchanged.
- Replaced `zcash_protocol` with the `zakura-protocol` package while preserving
  the `zcash_protocol` dependency key and public type paths.
- Raised the minimum supported Rust version from 1.88 to 1.91.

## Record of Fork

`zakura-transparent` began as a fork of the `zcash_transparent` crate and has
been developed independently in this repository since. This changelog starts
at the fork point: history up to that point is documented in the repository
the code was forked from, and this crate's version lineage follows the Zakura
Common workspace rather than continuing the original `0.10.0` numbering.

- Forked from: `zcash_transparent 0.10.0`, published from
  [zcash/librustzcash](https://github.com/zcash/librustzcash) at commit
  [`97aefdc3`](https://github.com/zcash/librustzcash/commit/97aefdc39a037da9c4f19a0e8a450d2c7932f53e).
