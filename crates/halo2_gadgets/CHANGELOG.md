# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.14] - 2027-01-01

### Added

- Added `temporary::hash_256s_node_at` and `temporary::hash_256s_path_level`,
  which hash a BLAKE2s tree node and route a path level as the functions of
  the same names do, with temporary carries in the additions of the
  compression
  ([#1235](https://github.com/zakura-core/common/pull/1235)).

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Added `CanonicalWords::select` to the Hinoki reduction gadget, which selects one of two canonical integers with a bit
  ([#1329](https://github.com/zakura-core/common/pull/1329)).
- Added `CapturedHash::bind_temporary`, which binds a captured BLAKE2b hash
  with temporary carries in its additions
  ([#1361](https://github.com/zakura-core/common/pull/1361)).
- Added `PreparedNode` to the unstable Hinoki BLAKE2 gadgets: the gates of
  `hash_256s_node_at` before its compression, for a caller that builds them as
  a block of their own
  ([#1373](https://github.com/zakura-core/common/pull/1373)).
- Added `hash_256s_path_level` to the unstable Hinoki BLAKE2 gadgets for
  routing and hashing one authentication path level
  ([#1387](https://github.com/zakura-core/common/pull/1387)).
- Added `CompleteCurveConfig::prepare_multiply`, which works out what a
  multiplication of a fixed generator needs of the generator and keeps it for
  the multiplications that follow. A caller runs it on another thread, before
  or beside the synthesis of its circuit
  ([#1406](https://github.com/zakura-core/common/pull/1406)).
- Added `CheckedWord::select`, which picks one of two arrays of words with one
  bit ([#1434](https://github.com/zakura-core/common/pull/1434)).

### Changed

- A BLAKE2b compression built with temporary carries keeps each bit of the
  word it XORs as one derived wire. It has the same gates and committed bits,
  but a circuit that uses it has a different description and key digest
  ([#1339](https://github.com/zakura-core/common/pull/1339)).
- Changed `CompleteCurveConfig::blind` and `sinsemilla_commit` to add the
  blinding point by an incomplete addition of two nonidentity points with
  distinct x-coordinates, where they added completely. A commitment that meets
  doubling, cancellation or an identity blinding point has no satisfying witness
  ([#1347](https://github.com/zakura-core/common/pull/1347)).
- Sped up the witness of the Hinoki reduction chip's range checks. Keys and
  proofs are unchanged
  ([#1428](https://github.com/zakura-core/common/pull/1428)).

### Removed

- Made `PreparedNode` and its wire conversion private. Use
  `hash_256s_path_level` for path levels or `hash_256s_node_at` when both
  children are available
  ([#1387](https://github.com/zakura-core/common/pull/1387)).
- Removed the `unstable-hinoki-temporary-products` feature. `unstable-hinoki`
  now includes the binary BLAKE2 layout with temporary products
  ([#1419](https://github.com/zakura-core/common/pull/1419)).

## [8.0.0-alpha.10] - 2026-12-28

### Added

- Added `CapturedHash::bind_grouped`, which binds a captured BLAKE2b hash so
  that equal hashes can share an aligned projection
  ([#1151](https://github.com/zakura-core/common/pull/1151)).

### Changed

- Changed the circuit that `Prefix::finish` builds for a terminal BLAKE2s block:
  the blocks of one prefix now share a committed slot for each literal bit that
  they have in the same place with the same value. The digest is unchanged
  ([#1176](https://github.com/zakura-core/common/pull/1176)).

## [8.0.0-alpha.9] - 2026-12-27

### Added

- Added `compression_bodies`, the functions that build a BLAKE2 compression as
  a repeated block
  ([#1221](https://github.com/zakura-core/common/pull/1221)).

## [8.0.0-alpha.8] - 2026-12-26

### Added

- Added `CapturedHash::bindings`, the cells that `CapturedHash::bind` binds
  and the width of each binding
  ([#1099](https://github.com/zakura-core/common/pull/1099)).

### Changed

- Reduced the time to build a circuit that repeats BLAKE2 compressions, by 38
  to 61% for the Ironwood payment and key switch keys. Keys and proofs are
  unchanged ([#1096](https://github.com/zakura-core/common/pull/1096)).

## [8.0.0-alpha.5] - 2026-12-25

### Added

- Added, behind the `unstable-hinoki` feature, Hinoki gadgets for ChaCha20 and
  the Pasta curves' `hash_to_field`, and a chip for the simplified SWU map to
  Pallas and to the x-coordinates of its quadratic twist
  ([#1007](https://github.com/zakura-core/common/pull/1007)).
- Added BLAKE2s-256 recovery tree gadgets behind `unstable-hinoki`.
  Pass a `TreeDomain` to `hash_256s_leaf_at` or `hash_256s_node_at` to
  select the pool and layer. Nodes can omit the right child
  ([#1008](https://github.com/zakura-core/common/pull/1008),
  [#1023](https://github.com/zakura-core/common/pull/1023),
  [#1047](https://github.com/zakura-core/common/pull/1047)).
- Added Hinoki gadgets for complete twisted Edwards curves over a field other
  than the Pallas base field, such as Jubjub (`edwards`)
  ([#1011](https://github.com/zakura-core/common/pull/1011)).
- Added temporary carries and reusable BLAKE2s and BLAKE2b prefixes behind
  `unstable-hinoki-temporary-products` ([#1033](https://github.com/zakura-core/common/pull/1033)).
- Added a way to reuse the message wires from a captured BLAKE2b binding
  ([#957](https://github.com/zakura-core/common/pull/957)).
- Added a default `std` feature. Without it the gadgets build on `core` and
  `alloc` ([#959](https://github.com/zakura-core/common/pull/959)).
- Added `blake2b::message_bits` behind `unstable-hinoki`, so a prover without
  `std` can order BLAKE2b's input bits. `blake2b::binary::message_bits`
  still re-exports it
  ([#959](https://github.com/zakura-core/common/pull/959)).
- Added `utilities::reduction::ReductionConfig::require_canonical_words`, which
  checks that range-checked words encode an integer below a field's modulus
  ([#979](https://github.com/zakura-core/common/pull/979)).
- Added personalized BLAKE2b-288 hashing for binary circuits
  ([#983](https://github.com/zakura-core/common/pull/983)).
- Added reusable BLAKE2b block prefixes and an optional aligned layout for
  hashing multiple messages with the same prefix
  ([#992](https://github.com/zakura-core/common/pull/992)).
- Added an option to constrain varying personalization bits before the
  BLAKE2s-256 rounds ([#993](https://github.com/zakura-core/common/pull/993)).

### Changed

- Replaced the experimental `hash_256s_with_shared_rounds` helper.
  Use `hash_256s` for ordinary messages and `hash_256s_node_at` for tree
  nodes. Ordinary messages still use a zero salt ([#1024](https://github.com/zakura-core/common/pull/1024),
  [#1047](https://github.com/zakura-core/common/pull/1047)).
- Without `std`, fixed-base multiplication rebuilds its window tables on each
  call instead of caching them
  ([#959](https://github.com/zakura-core/common/pull/959)).

## [8.0.0-alpha.4] - 2026-12-23

### Added

- Added `ecc::chip::{CompleteAddChip, CompleteAddConfig}` for witnessing and
  adding Pallas points with a degree-6 complete addition gate, which
  represents the identity as `(0, 0)`
  ([#951](https://github.com/zakura-core/common/pull/951)).
- Added `ecc::chip::CompleteCurveConfig`, for Sinsemilla hashes and
  commitments and for fixed- and variable-base scalar multiplication, with
  soundness that does not assume discrete logarithms are hard
  ([#951](https://github.com/zakura-core/common/pull/951)).
- Added `utilities::hinoki::blake2b`, a BLAKE2b-512 chip over the Pallas base
  field that takes its personalization as a parameter, and
  `utilities::hinoki::blake3`, a single-chunk BLAKE3 derive-key gadget over the
  same lanes
  ([#951](https://github.com/zakura-core/common/pull/951)).
- Added `utilities::hinoki::reduction`, which reduces 512-bit integers modulo
  the Pallas base or scalar field and encodes field elements as checked limbs
  and bits ([#951](https://github.com/zakura-core/common/pull/951)).
- Added `utilities::hinoki::rigidity`, through which these chips assign the
  values they compute. With the `test-rigidity` feature, a test can replace
  one assigned value to check that the constraints reject it
  ([#951](https://github.com/zakura-core/common/pull/951)).
- Added the `unstable-hinoki` feature, which adds binary BLAKE2b-512 and
  BLAKE3 circuits for the Hinoki backend and a capture mode in which a
  BLAKE2b lane delegates its hashes to them
  ([#951](https://github.com/zakura-core/common/pull/951)).

### Changed

- Marked the generator index as the key of the Sinsemilla lookup table. The
  constraints, verifying keys and proofs do not change
  ([#1003](https://github.com/zakura-core/common/pull/1003)).
- The crate now depends on `bitvec`, `blake3` and
  `num-bigint`, and enables the `bits` feature of `ff` and
  `zakura-pasta-curves`
  ([#951](https://github.com/zakura-core/common/pull/951)).

## [5.2.0] - 2026-11-04

### Changed

- Sped up fixed-base window-table and Lagrange-coefficient generation
  (`compute_lagrange_coeffs`, `find_zs_and_us`) by roughly 15×
  ([#679](https://github.com/zakura-core/common/pull/679)).

## [5.0.0] - 2026-11-02

### Changed

- Relaxed the `PrimeFieldBits` bounds on the lookup range check, running sum,
  Sinsemilla message and generator-table APIs, `bitrange_subset` and
  `decompose_word` to `PrimeField`. Fields used with them must encode `Repr`
  as the little-endian bytes of the canonical value ([#626](https://github.com/zakura-core/common/pull/626)).
- Stopped enabling `ff`'s `bits` feature ([#626](https://github.com/zakura-core/common/pull/626)).

## [3.0.0] - 2026-10-13

### Changed

- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

### Removed

- Removed the `unstable-sha256-gadget` feature and the entire
  `halo2_gadgets::sha256` API, including the SHA-256 gadget and Table16 chip.
  The `nightly` feature no longer enables SHA-256 support
  ([#548](https://github.com/zakura-core/common/pull/548)).

## [2.0.0] - 2026-09-23

### Changed

- Reduced variable-base multiplication witness-generation latency by retaining
  projective accumulators across fused doubling and addition steps, and by
  sharing one batch inversion across slope and affine-coordinate witnesses. In
  two-Action post-NU6.3 Orchard proofs with six workers, the combined witness
  and rational-advice phase improved by 2.58% on Apple M4 and 1.29% on x86-64
  Linux. Full-proof point estimates improved by 0.46% and 0.29%, respectively
  ([#411](https://github.com/zakura-core/common/pull/411)).
- Updated fixed-base witness accumulation to advance cached projective powers
  directly, removing 518 field squarings per Action and shrinking its private
  state from 160 to 128 bytes. One-Action witness assignment improved by
  14.4 us (2.6%) on Apple M4 with ten workers and by 8.6 us (0.7%) on x86-64
  Linux with six workers and assembly enabled; four-Action Linux assignment
  improved by 18.6 us (1.0%). Proofs, constraints, and public APIs are
  unchanged
  ([#455](https://github.com/zakura-core/common/pull/455)).

## [1.2.0] - 2026-09-08

### Changed

- Reduced prepared Orchard Merkle witness-assignment latency by retaining only
  required Sinsemilla running-sum handles and batching remaining assignments
  ([#360](https://github.com/zakura-core/common/pull/360)).
- Improved Sinsemilla witness-generation performance on Apple AArch64 when
  the Pasta `aarch64-asm` feature is enabled
  ([#405](https://github.com/zakura-core/common/pull/405)).
- Reduced Orchard witness-synthesis latency by avoiding temporary allocations
  while decomposing range-check and full-width fixed-base witnesses
  ([#407](https://github.com/zakura-core/common/pull/407)).
- Reduced Orchard witness-synthesis latency by streamlining fixed-base scalar
  multiplication witnesses
  ([#408](https://github.com/zakura-core/common/pull/408)).

## [1.1.0] - 2026-09-04

### Added

- Added opaque APIs for preparing Sinsemilla Merkle-path arithmetic before
  assigning the corresponding circuit witnesses
  ([#340](https://github.com/zakura-core/common/pull/340)).

### Changed

- The lookup range check and running-sum decomposition gadgets now scale each
  running-sum step with a partial Montgomery reduction on Pasta fields
  ([#295](https://github.com/zakura-core/common/pull/295)).
- Changed generic fixed-base window preprocessing to advance public window
  scales iteratively instead of recomputing each power with constant-time
  exponentiation, reducing full-width Lagrange-coefficient generation by
  14.7% on Apple M4 and 16.3% on x86_64 Linux. Orchard uses precomputed
  coefficient tables, so these measurements do not represent an Orchard
  key-generation speedup
  ([#333](https://github.com/zakura-core/common/pull/333)).
- Reduced variable-base multiplication witness-generation time by precomputing
  the incomplete double-and-add chain before assigning circuit cells
  ([#337](https://github.com/zakura-core/common/pull/337)).
- Avoided redundant cell-handle clones in the variable-base multiplication
  overflow check ([#341](https://github.com/zakura-core/common/pull/341)).
- Reduced Ironwood witness-assignment time by batching unused-cell assignments
  in variable-base multiplication and retaining handles only for running sums
  consumed by later constraints
  ([#342](https://github.com/zakura-core/common/pull/342)).
- Reduced Sinsemilla witness-assignment time by batching cells whose handles
  are not consumed by later constraints
  ([#344](https://github.com/zakura-core/common/pull/344)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Changed

- Renamed the package from `halo2_gadgets` to `zakura-halo2-gadgets`; the
  library target keeps its original name, so existing `use` paths compile
  unchanged.
- Replaced the `halo2_proofs` dependency with `zakura-halo2-proofs` 1.0.0,
  whose types appear throughout this crate's API.
- Replaced the `halo2_poseidon` dependency with `zakura-halo2-poseidon` 1.0.0,
  which this crate re-exports as `poseidon::primitives`.
- Replaced the `sinsemilla` dependency with `zakura-sinsemilla` 1.0.0, which
  this crate re-exports as `sinsemilla::primitives`.
- Replaced the `pasta_curves` dependency with `zakura-pasta-curves` 1.0.0,
  whose types appear in this crate's API.
- Updated `ff` and `group` from 0.13 to 0.14; the field and curve trait bounds
  throughout the gadget APIs now come from those versions, so consumer types
  must implement the 0.14 traits.
- Sped up witness generation in the ECC, Poseidon, and Sinsemilla gadgets and
  the range-check and decomposition utilities, reducing proof creation time for
  circuits built from them.
- Raised the minimum supported Rust version to 1.91 and migrated the crate to
  the 2024 edition.

## Record of Fork

`zakura-halo2-gadgets` began as a fork of the `halo2_gadgets` crate and has
been developed independently in this repository since. This changelog starts
at the fork point: history up to that point is documented in the repository
the code was forked from, and this crate's version lineage restarted at
`1.0.0` rather than continuing the original `0.5.0` numbering.

- Forked from: `halo2_gadgets 0.5.0`, published from
  [zcash/halo2](https://github.com/zcash/halo2) at commit
  [`d751768a`](https://github.com/zcash/halo2/commit/d751768afe0d2105b349dd93f73fde7f2eade088).
- Imported into this repository in commit `16d18d2a43d0aecdfcf9e9d02469c16ebf20e50b`.
