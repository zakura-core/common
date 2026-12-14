# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [0.0.4-rc.1] - 2026-12-13

### Changed

- `OP_SIZE` now reads the length of the top stack item without copying its bytes
  ([#902](https://github.com/zakura-core/common/pull/902)).

### Fixed

- `pq::check_body` now rejects scripts with unbalanced conditionals, more than
  201 counted operations, or `OP_VERIF` or `OP_VERNOTIF` in any branch
  ([#901](https://github.com/zakura-core/common/pull/901)).

## [0.0.4-alpha.6] - 2026-12-10

### Added

- Added `interpreter::Error::Pq160BitHash`, which a post-quantum script
  returns when it contains `OP_RIPEMD160`, `OP_SHA1` or `OP_HASH160`
  ([#854](https://github.com/zakura-core/common/pull/854)).
- Added `interpreter::Error::PqCopyOpcode`, which a post-quantum script
  returns when it contains `OP_2DUP`, `OP_3DUP`, `OP_OVER`, `OP_2OVER`,
  `OP_PICK` or `OP_TUCK`
  ([#855](https://github.com/zakura-core/common/pull/855)).
- Added `pq::check_body`, which refuses a post-quantum body that every
  spend would reject before running it: one past the size bound, one that
  does not parse, and one containing an opcode that is invalid anywhere in a
  post-quantum script
  ([#855](https://github.com/zakura-core/common/pull/855)).
- Added `interpreter::Error::PqDupSize`, which a post-quantum script returns
  when an executed `OP_DUP` or `OP_IFDUP` finds an item longer than 520 bytes
  ([#856](https://github.com/zakura-core/common/pull/856)).
- Added `interpreter::Error::PqOperandSize`, which a post-quantum script
  returns when an executed `OP_SHA256`, `OP_HASH256`, `OP_EQUAL`,
  `OP_EQUALVERIFY` or `OP_VERIFY` reads an item longer than 520 bytes
  ([#857](https://github.com/zakura-core/common/pull/857)).

### Changed

- A post-quantum script that contains `OP_RIPEMD160`, `OP_SHA1` or
  `OP_HASH160` as an opcode is invalid, whether or not the opcode executes.
  Legacy scripts keep all three opcodes, and post-quantum scripts keep
  `OP_SHA256` and `OP_HASH256`. This is a consensus change
  ([#854](https://github.com/zakura-core/common/pull/854)).
- A post-quantum script that contains `OP_2DUP`, `OP_3DUP`, `OP_OVER`,
  `OP_2OVER`, `OP_PICK` or `OP_TUCK` as an opcode is invalid, whether or
  not the opcode executes. `OP_DUP` and `OP_IFDUP` remain the only opcodes
  that copy a stack item in a post-quantum script. Legacy scripts keep all
  eight opcodes. This is a consensus change, made in place because
  post-quantum outputs are not yet active on any network
  ([#855](https://github.com/zakura-core/common/pull/855)).
- In a post-quantum script, an executed `OP_DUP` or `OP_IFDUP` fails when
  the item on top of the stack is longer than 520 bytes, the legacy
  stack-element limit; `OP_IFDUP` fails on such an item even when it is
  false. A script can still push and consume a signature-sized argument
  directly. Legacy scripts are unchanged. This is a consensus change, made
  in place because post-quantum outputs are not yet active on any network
  ([#856](https://github.com/zakura-core/common/pull/856)).
- In a post-quantum script, an executed `OP_SHA256`, `OP_HASH256`,
  `OP_EQUAL`, `OP_EQUALVERIFY` or `OP_VERIFY` fails when an item it reads is
  longer than 520 bytes, the legacy stack-element limit. `OP_SIZE` is
  unchanged. Legacy scripts are unchanged. This is a consensus change
  ([#857](https://github.com/zakura-core/common/pull/857)).
- In a post-quantum script, an executed `OP_SWAP`, `OP_ROT`, `OP_2SWAP` or
  `OP_2ROT` fails when any item whose position it changes is longer than
  520 bytes, the legacy stack-element limit, with
  `interpreter::Error::PqOperandSize`. Legacy scripts are unchanged. This is
  a consensus change
  ([#858](https://github.com/zakura-core/common/pull/858)).
- The message of `interpreter::Error::PqOperandSize` no longer lists opcode
  names; the error already carries the opcode that failed
  ([#858](https://github.com/zakura-core/common/pull/858)).
- In a post-quantum script, an executed `OP_ROLL n` fails when any of the
  `n + 1` items it moves is longer than 520 bytes, the legacy stack-element
  limit, with `interpreter::Error::PqOperandSize`. `OP_0 OP_ROLL` moves
  nothing and is not checked. Legacy scripts are unchanged. This is a consensus change
  ([#859](https://github.com/zakura-core/common/pull/859)).
- PQ signature opcodes pass the complete signature argument to the checker. The largest argument is 7,812 bytes ([#865](https://github.com/zakura-core/common/pull/865)).

## [0.0.4-alpha.3] - 2026-12-06

### Changed

- Reduced the maximum serialized post-quantum input script from 512 KiB to
  170 KiB (174,080 bytes), including all arguments and the pushed script body
  ([#815](https://github.com/zakura-core/common/pull/815),
  [#822](https://github.com/zakura-core/common/pull/822)).

## [0.0.4-alpha.2] - 2026-12-05

### Added

- Added `pq::MAX_INPUT_CHECKS`, the most signature checks with a non-empty
  signature one post-quantum input may run
  ([#810](https://github.com/zakura-core/common/pull/810)).

### Changed

- `pq::CheckBudget::new` now caps a budget at `pq::MAX_INPUT_CHECKS` checks,
  however large the input script, as the draft post-quantum transparent ZIP
  requires. A spend that runs more is invalid
  ([#810](https://github.com/zakura-core/common/pull/810)).
- Renamed the post-quantum opcodes `pq::OP_CHECKBONSAISIG`,
  `pq::OP_CHECKBONSAISIGVERIFY` and `pq::OP_CHECKBONSAISIGADD` to
  `pq::OP_CHECKPQSIG`, `pq::OP_CHECKPQSIGVERIFY` and `pq::OP_CHECKPQSIGADD`;
  their byte values are unchanged
  ([#810](https://github.com/zakura-core/common/pull/810)).
- Renamed the post-quantum size limits `pq::MAX_PUSH_BYTES`,
  `pq::MAX_INPUT_BYTES` and `pq::MAX_SCRIPT_BYTES` to
  `pq::MAX_ARGUMENT_BYTES`, `pq::MAX_INPUT_SCRIPT_BYTES` and
  `pq::MAX_BODY_BYTES`; their values are unchanged
  ([#810](https://github.com/zakura-core/common/pull/810)).
- Renamed `pq::SpendingInput::redeem_script` to `pq::SpendingInput::body`, and
  `pq::Error::MissingScript` to `pq::Error::MissingBody`
  ([#810](https://github.com/zakura-core/common/pull/810)).

## [0.0.4-alpha.1] - 2026-12-05

### Added

- Added the `pq` module, which evaluates the scripts that spend post-quantum
  transparent outputs: `pq::eval_script`, `pq::SpendingInput`,
  `pq::CheckBudget`, the `pq::SignatureChecker` trait, `pq::Error`,
  `pq::signature_check_count`, the opcodes `pq::OP_CHECKBONSAISIG`,
  `pq::OP_CHECKBONSAISIGVERIFY` and `pq::OP_CHECKBONSAISIGADD`, the hash type
  `pq::SIGHASH_ALL`, and the size limits `pq::MAX_INPUT_BYTES`,
  `pq::MAX_PUSH_BYTES`, `pq::MAX_STACK_BYTES` and `pq::MAX_SCRIPT_BYTES`
  ([#789](https://github.com/zakura-core/common/pull/789)).
- `interpreter::CallbackTransactionSignatureChecker` no longer needs the
  `signature-validation` feature, and has an inherent `check_lock_time` that
  checkers for other signature schemes can reuse
  ([#790](https://github.com/zakura-core/common/pull/790)).

### Changed

- `interpreter::Error` has the new variants `StackBytes`, `PqLegacyCheckSig`,
  `PqMultisig`, `PqCheckBudget`, `PqNullFail` and
  `PqMinimalIf` for post-quantum spends
  ([#789](https://github.com/zakura-core/common/pull/789)).
- `interpreter::Error` has the new variant `PqSignatureSize`, for Bonsai spends
  ([#790](https://github.com/zakura-core/common/pull/790)).

## [0.0.3-rc.1] - 2026-11-29

### Added

- Added `interpreter::Flags::SigHashAllOnly` and `interpreter::Error::SigHashNotAll`.
  Under the flag, every nonempty signature passed to `OP_CHECKSIG`,
  `OP_CHECKSIGVERIFY`, `OP_CHECKMULTISIG`, or `OP_CHECKMULTISIGVERIFY` must use
  `SIGHASH_ALL`, including signatures the operation does not go on to check.
  This is the ZIP 248 rule for transparent inputs signed with sighash
  variant 0. `Error` is exhaustive, so the new variant breaks exhaustive
  matches ([#752](https://github.com/zakura-core/common/pull/752)).

## [0.0.2] - 2026-11-13

### Changed

- Replaced the `hex` dependency with `const-hex`; script ASM and descriptor
  key rendering now hex-encode without per-byte string formatting
  ([#742](https://github.com/zakura-core/common/pull/742)).

## [0.0.1] - 2026-10-31

### Added

- Added the complete `zcash_script 0.6.0` implementation as the
  `zakura-zcash-script` package, retaining the `zcash_script` library target,
  the script, interpreter, solver, descriptor, and signature APIs, features,
  and no-std support. The package keeps upstream's Apache-2.0 license,
  inherits Common's edition 2024 and MSRV, and starts at its own version,
  `0.0.1`
  ([#634](https://github.com/zakura-core/common/pull/634)).

### Changed

- Changed `pattern::pay_to_script_hash` and `descriptor::sh` to return a
  `Result`, failing for redeem scripts longer than 520 bytes, which a P2SH
  spend cannot push. Added the `pattern::Error::RedeemScriptTooLarge` and
  `descriptor::Error::RedeemScriptTooLarge` variants
  ([#641](https://github.com/zakura-core/common/pull/641)).
- Changed `pattern::push_pubkey`, and the builders that use it, to reject
  public keys that are not 33 bytes starting with `0x02` or `0x03`, or 65
  bytes starting with `0x04`, with the new `pattern::Error::InvalidPubKey`
  ([#641](https://github.com/zakura-core/common/pull/641)).
- Changed `pattern::check_multisig` to reject thresholds of 0 or above the
  number of keys, with the new `pattern::Error::InvalidThreshold`, and more
  than 20 keys ([#641](https://github.com/zakura-core/common/pull/641)).

### Fixed

- Fixed `descriptor::multi` and `descriptor::sortedmulti` accepting a
  threshold of 0, which produces an output that anyone can spend
  ([#641](https://github.com/zakura-core/common/pull/641)).
- Fixed the encoding of `OP_PUSHDATA1`, `OP_PUSHDATA2`, and `OP_PUSHDATA4`
  lengths, which were written as script numbers instead of fixed-width
  unsigned fields. Pushes of 128–255 bytes gained an extra byte that the
  parser read as data, so P2SH multisig spends with 4–7 keys were invalid.
  Script parsing and evaluation are unchanged
  ([#647](https://github.com/zakura-core/common/pull/647)).

### Security

- Fixed `pattern::sha256_htlc_with_unconditional` omitting `OP_DUP` in its
  unconditional branch, which let anyone who knew the hashed public key
  spend with their own key
  ([#641](https://github.com/zakura-core/common/pull/641)).

## Record of Fork

Forked from [`zcash_script 0.6.0`](https://crates.io/crates/zcash_script/0.6.0),
from [upstream commit 8d2fc24](https://github.com/ZcashFoundation/zcash_script/commit/8d2fc24b63a3f38fab25517e223e421b8f07aa68)
(`zcash_script/` in that repository). The published artifact's SHA-256 is
`10106859d08a2a4119af8a0fa8db72afe35647768b562f94b7a2124adad41275`, and its
sources are byte-identical to that commit's. The import keeps the script,
interpreter, solver, descriptor, and signature code unchanged, and uses
Common's edition 2024 and MSRV. It retains an independent package version,
initially `0.0.1`, until it joins Common's coordinated version. The other
changes are `rustfmt` for edition 2024, which only reorders imports and
rewraps lines, and two test-only fixes so the tests compile in every feature
combination: the crate tests gate their signature-validation imports, and the
descriptor tests import `ToString` from `alloc` instead of `std`. The
`libfuzzer-sys` development dependency, which only upstream's fuzz workspace
used, is dropped. Upstream authors and the Apache-2.0 license are retained.
