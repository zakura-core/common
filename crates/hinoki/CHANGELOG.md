# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [0.6.0] - 2026-12-28

### Added

- Read the number of queries at each BEEP level with `HinokiKey::beep_query_counts`
  ([#1236](https://github.com/zakura-core/common/pull/1236)).
- Added `BinaryCircuitBuilder::repeated_part`, which builds a part of a block once and repeats it on other wires without ending the block
  ([#1237](https://github.com/zakura-core/common/pull/1237)).

### Changed

- Changed the digest of every key: the long sections of a key are hashed in chunks of 64 KiB on all workers, so keys build faster. A fingerprint pinned for an earlier digest no longer matches
  ([#1231](https://github.com/zakura-core/common/pull/1231)).
- Skip work when computing the constant part of binary bindings in proving and verification
  ([#1240](https://github.com/zakura-core/common/pull/1240)).
- Batch binary binding reads so accelerated BLAKE2Xs builds can generate several weights at once
  ([#1241](https://github.com/zakura-core/common/pull/1241)).
- Reduce temporary memory for Pallas projection when product groups use only part of the equality table
  ([#1242](https://github.com/zakura-core/common/pull/1242)).
- Reduce allocation and scheduling overhead in the last rounds of Pallas proving
  ([#1243](https://github.com/zakura-core/common/pull/1243)).
- `HinokiKey::into_verifier` now releases the bit sumcheck chunk index to
  reduce the memory each verification key retains
  ([#1250](https://github.com/zakura-core/common/pull/1250)).
- Avoid copying Pallas weights when extracting digits for the fp64 bit sumcheck
  ([#1251](https://github.com/zakura-core/common/pull/1251)).
- `BinaryCircuitBuilder::repeated_block` now reuses blocks that start with
  circuit inputs. Block descriptions passed to `PrebuiltBlocks::announce`
  now include the number of initial circuit inputs. Regenerate saved
  descriptions before reusing them
  ([#1258](https://github.com/zakura-core/common/pull/1258)).

## [0.5.0] - 2026-12-27

### Added

- Added `BinaryCircuitBuilder::set_bound_cells`, which names the cells of the bindings made so far, for a caller that learns the cells after it has built the circuit
  ([#1173](https://github.com/zakura-core/common/pull/1173)).
- Added `BinaryCircuitBuilder::append`, which appends a part of a circuit that was built in another builder, with `word_additions_left` and `bound_cells` for a caller that uses it
  ([#1187](https://github.com/zakura-core/common/pull/1187)).
- Added `PrebuiltBlocks`, `PrebuiltBlock` and
  `BinaryCircuitBuilder::with_prebuilt_blocks`, which build the repeated
  blocks of a binary circuit on other threads before the circuit comes to them
  ([#1221](https://github.com/zakura-core/common/pull/1221)).

### Changed

- Raise the compact BEEP mask from 2,048 to 3,072 random pad words. Proofs
  made with the smaller mask no longer verify, so regenerate stored proofs.
  The mask change alone leaves key digests and device keys unchanged
  ([#1126](https://github.com/zakura-core/common/pull/1126)).
- Reduced large reallocation requests when compiling binary projection blocks
  and preparing their evaluators ([#1150](https://github.com/zakura-core/common/pull/1150)).
- Changed the digest of every key: a key's fields and the placement of its binary slots are hashed in a shorter form, so keys build faster. A fingerprint pinned for an earlier digest no longer matches
  ([#1175](https://github.com/zakura-core/common/pull/1175)).

## [0.4.0] - 2026-12-26

### Added

- Added the opt-in `experimental-field` feature, which requires `std`.
  Hinoki uses 128-bit batches on x86-64 targets that guarantee PCLMULQDQ.
  Targets that also guarantee AVX2 and VPCLMULQDQ can use 256-bit batches
  ([#1062](https://github.com/zakura-core/common/pull/1062)).
- Added `BinaryCircuitBuilder::repeated_block`, which builds a block of gates
  once and copies it when the same block is needed for other wires. The
  circuit is the same as if every block were built
  ([#1096](https://github.com/zakura-core/common/pull/1096)).
- Added `KeygenOptions::compile_with`, which compiles the field side of a
  key while a closure builds the binary circuit. The caller names the
  bindings of that circuit in advance. The key is the one that
  `KeygenOptions::compile` makes. Building it takes less time and more
  memory ([#1099](https://github.com/zakura-core/common/pull/1099)).
- Added `BinaryCircuit::bindings`, the cells a circuit binds and the width
  of each binding
  ([#1099](https://github.com/zakura-core/common/pull/1099)).
- Added `BinaryCircuitBuilder::with_block_digest`, which makes the key digest
  hold each distinct block of a binary circuit once. A key that uses it is
  built faster and has a different digest, which also depends on where the
  circuit's blocks end
  ([#1111](https://github.com/zakura-core/common/pull/1111)).
- Added `BinaryCircuitBuilder::with_compression_blocks`, which makes each
  compression of a participating hash gadget a block of its own, so that a
  circuit of many hashes builds each distinct compression once
  ([#1119](https://github.com/zakura-core/common/pull/1119)).
- Added `KeygenOptions::compile_synthesized`, which compiles a key from a
  `CircuitLayout`, so that a caller that has run `CircuitLayout::from_circuit`
  to find its cells does not synthesize the circuit a second time
  ([#1122](https://github.com/zakura-core/common/pull/1122)).

### Changed

- Place the BEEP zero padding after the masked witness. When an explicit
  Johnson slack is set, derive query counts from the tighter degree bound.
  The new opening format requires regenerated proofs and device keys
  ([#1082](https://github.com/zakura-core/common/pull/1082)).
- Cover the number of occupied message words in `HinokiKey::key_digest`,
  since it now sets the opening's query schedule. Pinned key digests change
  ([#1082](https://github.com/zakura-core/common/pull/1082)).
- Reduced the time `parallel-projection` adds to building a key. Keys and
  proofs are unchanged
  ([#1089](https://github.com/zakura-core/common/pull/1089)).
- Reduced the binary field multiplications of a proof by about 9% in the
  binary gate sumcheck, the commitment encoder and the opening. Proofs are unchanged
  ([#1091](https://github.com/zakura-core/common/pull/1091)).
- Reduced the binary field multiplications of the GKR reduction in a proof
  by about 7%. Proofs are unchanged
  ([#1092](https://github.com/zakura-core/common/pull/1092)).
- Reduced the time to build a binary circuit, and with it the time to build
  a key that has one. Keys and proofs are unchanged
  ([#1093](https://github.com/zakura-core/common/pull/1093)).
- Reduced the cost of copying a `BinaryWire`, which makes building a binary
  circuit faster, most of all on x86-64. Keys and proofs are unchanged
  ([#1094](https://github.com/zakura-core/common/pull/1094)).
- Reduced the time to build a binary circuit by a few percent. Keys and
  proofs are unchanged
  ([#1101](https://github.com/zakura-core/common/pull/1101)).
- Reduced the time to build a binary circuit with a large block by one to
  two percent when more than one worker is free. Keys and proofs are
  unchanged ([#1102](https://github.com/zakura-core/common/pull/1102)).
- Reduced the time to compile the field circuit of a key by a few percent.
  Keys and proofs are unchanged
  ([#1103](https://github.com/zakura-core/common/pull/1103)).
- Reduced the time to compute the digest of a key whose binary circuit has
  projection boundaries by overlapping its encoding and hashing. The digest
  is unchanged ([#1105](https://github.com/zakura-core/common/pull/1105)).
- Made the commitment encoder's lowest stage cheaper, which cuts the
  commitment phase of proving by about 4% on x86-64. Proofs are unchanged
  ([#1106](https://github.com/zakura-core/common/pull/1106)).
- Changed how a key digest writes a binary circuit, so that there is less to
  hash when a key is built. The digest of every key with a binary circuit
  changes, and proofs made for the old digest no longer verify
  ([#1109](https://github.com/zakura-core/common/pull/1109)).
- Changed the key digest to hash the long parts of a binary circuit in
  chunks on all workers, so a key with a large binary circuit is built
  faster. The digest of every key with a binary circuit changes, and proofs
  made for the old digest no longer verify
  ([#1112](https://github.com/zakura-core/common/pull/1112)).
- Use one-limb twiddle products in the experimental x86-64 SIMD encoder
  when the public twiddles fit, reducing additive FFT work while preserving
  proof bytes ([#1113](https://github.com/zakura-core/common/pull/1113)).
- Sped up verification: the BEEP opening check takes about a fifth less
  time on Apple silicon and about 70% less in a default x86-64 build, and
  allocates about a fifth of the memory
  ([#1114](https://github.com/zakura-core/common/pull/1114)).
- Changed the key digest to mark each chunk digest of a binary circuit and
  to hash several chunks at a time with NEON or AVX2, so a key with a large
  binary circuit is built faster. The digest of every key with a binary
  circuit changes, and proofs made for the old digest no longer verify
  ([#1115](https://github.com/zakura-core/common/pull/1115)).

### Fixed

- Fixed a wrong field product that an optimized x86-64 build with
  `experimental-field` could compute while expanding an evaluation row
  ([#1123](https://github.com/zakura-core/common/pull/1123)).

## [0.3.0] - 2026-12-26

### Added

- Added the opt-in `parallel-projection` feature. Provers and verifiers can
  evaluate independent aligned blocks in parallel. Eligible keys retain an
  extra execution schedule. The feature enables `multicore`
  ([#1063](https://github.com/zakura-core/common/pull/1063)).
- Added the opt-in `merkle-batches` feature. On x86-64 CPUs with AVX2, the
  prover can hash eight salted Merkle leaves or eight parent nodes at once
  ([#1078](https://github.com/zakura-core/common/pull/1078)).
- Added the opt-in `xof-batches` feature. On x86-64 builds that target AVX2,
  Hinoki can generate eight BLAKE2Xs output blocks at once
  ([#1087](https://github.com/zakura-core/common/pull/1087)).

### Changed

- Reduced peak proving heap for circuits with a prepared binary projection
  by folding the first three ring-switch rounds before allocating the
  binary weight columns. In the 5×5 Ironwood payment benchmark, peak heap
  fell by 53 MiB on both hosts and proving time fell by 18% on Linux and
  5% on macOS ([#1084](https://github.com/zakura-core/common/pull/1084)).
- **Breaking:** Key generation now inlines eligible private arithmetic by default,
  regardless of how the binary circuit was built. Unfactored relations keep
  intermediate products when inlining would nest them in another product.
  Remove calls to `with_private_advice_inlining()`.
  Use `KeygenOptions::default().without_private_advice_inlining().compile(...)`
  to reproduce the previous layout
  ([#1038](https://github.com/zakura-core/common/pull/1038)).
- Sped up proving on AArch64 with NEON by batching salted Merkle leaves,
  Merkle parents, and BLAKE2Xs output blocks
  ([#1060](https://github.com/zakura-core/common/pull/1060)).
- Batched additive FFT butterflies in builds targeting little-endian AArch64
  with both PMULL and EOR3
  ([#1065](https://github.com/zakura-core/common/pull/1065)).
- Use the vector PMULL backend for binary-field multiplication when the
  little-endian AArch64 build target enables PMULL, including targets
  without SHA3 instructions
  ([#1066](https://github.com/zakura-core/common/pull/1066)).
- Keep the evaluated binary witness of a circuit with
  `BinaryCircuitBuilder::projection_boundary` calls as bits until it is
  packed, reducing the cost of generating the witness
  ([#1074](https://github.com/zakura-core/common/pull/1074)).
- Reduced the memory a proving key holds for a circuit's Pallas constraints
  to less than half. **Breaking:** Regenerate device keys written by earlier
  builds because the encoding has changed
  ([#1083](https://github.com/zakura-core/common/pull/1083)).
- Select PCLMULQDQ for binary field multiplication on x86-64 at compile
  time. Builds without the target feature use portable multiplication
  ([#1061](https://github.com/zakura-core/common/pull/1061),
  [#1085](https://github.com/zakura-core/common/pull/1085)).

## [0.2.1] - 2026-12-25

### Changed

- Sped up witness generation for circuits with a binary witness. The binary
  gates of a carry chain are now evaluated a word at a time, which makes that
  stage of proving about three times faster
  ([#1051](https://github.com/zakura-core/common/pull/1051)).
- Keys hold one copy of the blocks that repeat between
  `BinaryCircuitBuilder::projection_boundary` calls. Building a key and
  proving use less memory, and proofs are faster. Key digests and proofs are
  unchanged ([#1064](https://github.com/zakura-core/common/pull/1064)).
- Circuits that use `BinaryCircuitBuilder::projection_boundary` now evaluate
  blocks a word at a time, speeding up witness generation without changing
  key digests or proofs
  ([#1071](https://github.com/zakura-core/common/pull/1071)).

### Fixed

- Proving keys of circuits with temporary products no longer keep an
  evaluation schedule, which took gigabytes for a large circuit and sped
  nothing up ([#1058](https://github.com/zakura-core/common/pull/1058)).

## [0.2.0] - 2026-12-25

### Added

- Added the `device-key` feature for preparing serialized proving keys and
  `device-prover` for using them on devices without `std` ([#956](https://github.com/zakura-core/common/pull/956),
  [#960](https://github.com/zakura-core/common/pull/960)).
- Hinoki enforces the widths that a circuit requires with
  `ConstraintSystem::require_advice_width`, at no cost beyond the bits of each
  cell ([#1010](https://github.com/zakura-core/common/pull/1010)).
- Added an experimental masked layer for temporary binary products, behind
  the `unstable-temporary-products` feature
  ([#988](https://github.com/zakura-core/common/pull/988)).
- Hinoki callers can opt into eliminating private arithmetic cells when
  the rewritten gates fit within degree six ([#998](https://github.com/zakura-core/common/pull/998)).

### Changed

- Switched codeword commitments to personalized BLAKE2s-256, transcripts,
  key digests and proof of work to BLAKE2s, and byte streams to BLAKE2Xs.
  Regenerate proofs, key digests and serialized device keys
  ([#981](https://github.com/zakura-core/common/pull/981),
  [#982](https://github.com/zakura-core/common/pull/982),
  [#1022](https://github.com/zakura-core/common/pull/1022)).
- Sped up proof-of-work searches on x86-64 with AVX2 and on AArch64.
  With `multicore`, workers share larger searches ([#1046](https://github.com/zakura-core/common/pull/1046),
  [#1052](https://github.com/zakura-core/common/pull/1052)).
- `BinaryCircuitBuilder::build` now returns a `Result` so that a temporary
  product without a following gate reports a construction error
  ([#988](https://github.com/zakura-core/common/pull/988)).

## [0.1.0] - 2026-12-23

### Added

- Added an experimental prover and verifier for Halo 2 circuits over Pallas.
  `HinokiKey` and `HinokiProof` support proofs with a packed binary witness
  ([#950](https://github.com/zakura-core/common/pull/950)).
  The soundness and zero-knowledge analysis is incomplete.
- Added `BinaryCircuitBuilder` support for binding binary circuits to cells
  with a shared context ([#951](https://github.com/zakura-core/common/pull/951)).

## Record of Fork

The Hinoki backend moved from `zakura-halo2-proofs` into its own crate in
[commit 3065edc1](https://github.com/zakura-core/common/commit/3065edc1).
It retains an independent package version, initially `0.1.0`.
