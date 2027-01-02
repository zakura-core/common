# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [0.8.0] - 2027-01-01

### Changed

- Batched GKR, binary-circuit, and Pallas multiplication triple checks using
  BBCGI19 polynomial interpolation instead of per-layer SPDZ sacrifices,
  reducing proof sizes by ~815 bytes and halving compact-work nesting pressure.
  Existing key pins and proofs need a coordinated protocol upgrade
  ([#1474](https://github.com/zakura-core/common/pull/1474)).
- Truncated trailing zero suffixes during BEEP folding and added fused AArch64 NEON/PMULL kernels (including precomputed shifted-scalar R/F multiplication and 3-stage LCH butterflies) for BEEP folding, DEEP evaluation, row evaluation, fixed-scalar sweeps, and coset FFTs. Proofs and key digests are unchanged
  ([#1502](https://github.com/zakura-core/common/pull/1502)).
- Stopped absorbing the Merkle authentication data of a BEEP opening into
  the transcript at every level, as the last level already did. Every proof
  changes, and a proof made before this change no longer verifies. Key
  digests are unchanged
  ([#1511](https://github.com/zakura-core/common/pull/1511)).
- Sped up one-worker Pallas equation batching and factor projection in proving
  and verification
  ([#1518](https://github.com/zakura-core/common/pull/1518)).
- Optimized single-core `fp64` bit-sumcheck verification by deferring row reductions with `Fq2Products`, precomputing 15-bit terminal limb tables, skipping zero-weight slots, unpacking 20-bit limbs word-wise, and adding an AArch64 NEON `LimbMixes` backend. Proofs, key digests, and verifier captures are unchanged
  ([#1520](https://github.com/zakura-core/common/pull/1520)).
- Optimized single-core BitZ and BEEP verification by fusing BitZ verifier reductions without materializing `Vec<Factor>` or `row_images`, accelerating Miller-Rabin primality checks with Montgomery multiplication, caching `NovelBasis` tables, and reusing scratch buffers in terminal BEEP checks. Proofs, key digests, and verifier captures are unchanged
  ([#1521](https://github.com/zakura-core/common/pull/1521)).
- Sped up verification of proofs with temporary products: the verifier evaluates a group of repeated blocks that has no temporary products with three terms per register in place of seven. Proofs and key digests are unchanged
  ([#1528](https://github.com/zakura-core/common/pull/1528)).
- Reduced the memory a verification allocates: the verifier evaluates its groups of repeated blocks one after another in one buffer and keeps only the slots and imports of each. Proofs and key digests are unchanged
  ([#1529](https://github.com/zakura-core/common/pull/1529)).

## [0.7.2] - 2027-01-01

### Added

- Added the opt-in `hinoki-trace` feature for recording synthetic prover runs
  with deterministic test entropy. Captures contain private witness data.
  Use this feature only for synthetic fixtures
  ([#1483](https://github.com/zakura-core/common/pull/1483)).
- Added the `verifier-fingerprint` feature and its `fingerprint` module, which
  record one run of the verifier and export it for the Lean model.
  `HinokiKey::capture_verifier` and `HinokiVerifier::capture_verifier` record
  the transcripts, the proof-of-work and Merkle checks, and the claims that the
  stages hand on.
  `HinokiKey::dump_hinoki_lean_fixture_honest` and
  `dump_hinoki_lean_fixture_rejected` render an accepting or a rejecting run as
  a Lean fixture, `HinokiKey::export_key` writes the inputs of the key's
  digests, and `HinokiProof::stage_offset` gives where a stage starts to read a
  proof. Keys, proofs and verification are unchanged
  ([#1496](https://github.com/zakura-core/common/pull/1496)).

### Changed

- Added AArch64 NEON BLAKE2s grinding, hashing, and XOF alongside batched Merkle verification and fused coset FFTs. Proofs and key digests are unchanged
  ([#1468](https://github.com/zakura-core/common/pull/1468)).
- Sped up fp64 limb weight evaluation in the prover and verifier on x86-64
  with AVX2 and `experimental-field` enabled
  ([#1497](https://github.com/zakura-core/common/pull/1497)).
- Eliminated redundant full-witness buffer allocations during proving and overlapped binary operand placement with commitment and arithmetic reductions. Proofs and key digests are unchanged
  ([#1503](https://github.com/zakura-core/common/pull/1503)).
- Skipped trailing zero suffixes in commitment additive-NTT encoding (`TopStage`, `evaluate_coset_sparse`) and queried row evaluation (`evaluate_rows`). Proofs, roots, and key digests are unchanged
  ([#1504](https://github.com/zakura-core/common/pull/1504)).
- Replaced Karatsuba fixed-scalar multiplication in `binary_field_x86` (`PCLMULQDQ` and AVX2+`VPCLMULQDQ`) with precomputed shifted-scalar (R/F) multiplication. Proofs and key digests are unchanged
  ([#1505](https://github.com/zakura-core/common/pull/1505)).
- Reduced allocation and computation when preparing BitZ opening weights by
  writing the row coordinates directly
  ([#1515](https://github.com/zakura-core/common/pull/1515)).

## [0.7.1] - 2027-01-01

### Changed

- Derived the BEEP opening schedule once per proof instead of once per use,
  which shortens verification slightly. Proofs and key digests are unchanged
  ([#1498](https://github.com/zakura-core/common/pull/1498)).

## [0.7.0] - 2026-12-31

### Added

- Added `BinaryCircuitBuilder::off_the_pool`, which builds a circuit on the
  calling thread alone, for a part that another thread waits for
  ([#1285](https://github.com/zakura-core/common/pull/1285)).
- Added `off_the_pool`, which runs work with every binary circuit builder
  on the thread kept off the thread pool, and `is_off_the_pool`
  ([#1317](https://github.com/zakura-core/common/pull/1317)).
- Added `BinaryCircuitBuilder::add_with_temporary_carries`, which adds two words with carries that are by turns a temporary product and a gate, and `BinaryWire::xor_into`, which writes the XOR of two wires where it is kept. Circuits built with them are unchanged, and hash gadgets with temporary carries are built faster
  ([#1319](https://github.com/zakura-core/common/pull/1319)).
- Added `BinaryCircuitBuilder::add_with_carries` and `carries_of_three`, which add words with a gate for each carry, and `derive_each` and `commit_word_operands`, which name the bits of a word in place. Circuits built with them are unchanged, and hash gadgets with standard or word additions are built faster
  ([#1323](https://github.com/zakura-core/common/pull/1323)).
- Added `BinaryCircuitBuilder::repeated_block_with_inputs`, which builds a
  block once and copies it as `repeated_block` does, for a block that makes
  inputs of the circuit between its gates
  ([#1373](https://github.com/zakura-core/common/pull/1373)).
- Added `BinaryCircuitBuilder::input_bits` and `InputBits`, which allocate
  many input bits at once and make the wires of a part of them when it is
  read ([#1389](https://github.com/zakura-core/common/pull/1389)).
- Added `CircuitLayout::from_configured`, which synthesizes a circuit as
  `CircuitLayout::from_circuit` does, for a caller that has configured the
  circuit already and hands over the constraint system and the configuration
  ([#1406](https://github.com/zakura-core/common/pull/1406)).
- Added `HinokiKey::beep_fold_work`, the proof-of-work bits of a BEEP fold at
  each level
  ([#1465](https://github.com/zakura-core/common/pull/1465)).

### Changed

- Leaves of the first Merkle tree no longer carry a random salt. Leaves of the
  second tree still do. Proofs are about 1.2 KB smaller for the payment and key
  switch circuits, and slightly faster to make. The proof format changes, so
  regenerate stored proofs. Keys and key digests are unchanged
  ([#1072](https://github.com/zakura-core/common/pull/1072)).
- Reject an opening profile whose disclosed values would leave less than one
  row of mask pads unused. Building a key with such a profile now fails with
  `invalid BEEP parameters`
  ([#1072](https://github.com/zakura-core/common/pull/1072)).
- Parallelize column combination for large witnesses in multicore proving
  ([#1245](https://github.com/zakura-core/common/pull/1245)).
- `PrebuiltBlock::build` builds its block off the thread pool on whatever
  thread calls it
  ([#1317](https://github.com/zakura-core/common/pull/1317)).
- Speed up proving for circuits with aligned temporary products
  ([#1321](https://github.com/zakura-core/common/pull/1321)).
- Speed up binary sumcheck operand preparation during proving
  ([#1322](https://github.com/zakura-core/common/pull/1322)).
- Speed up binary witness generation for aligned circuits with temporary products
  ([#1327](https://github.com/zakura-core/common/pull/1327)).
- Evaluate the binary witness while synthesizing Halo2 advice for large stock
  proofs when multiple workers are available
  ([#1332](https://github.com/zakura-core/common/pull/1332)).
- Use the stored coefficient indices to skip field multiplication by zero, one,
  and minus one while preparing Pallas sumcheck tables
  ([#1333](https://github.com/zakura-core/common/pull/1333)).
- Scan packed binary product operands in the first sumcheck round and fetch
  field weights only for products that contribute
  ([#1337](https://github.com/zakura-core/common/pull/1337)).
- Prepare large Pallas sumcheck factor tables across disjoint product ranges
  when multiple workers are available
  ([#1338](https://github.com/zakura-core/common/pull/1338)).
- Use a separate worker for binary witness evaluation on Linux when the calling
  thread and Rayon pool leave CPU capacity available
  ([#1341](https://github.com/zakura-core/common/pull/1341)).
- Shorten witness preparation for large multicore proofs by assembling the
  arithmetic witness while the binary circuit evaluates
  ([#1358](https://github.com/zakura-core/common/pull/1358)).
- Reduced the cost of hashing BEEP opening weights for both proving and
  verification. Provers and verifiers must use the same opening statement
  encoding. Regenerate stored proofs when switching to the compact encoding
  ([#1382](https://github.com/zakura-core/common/pull/1382)).
- Sped up the fp64 bit sumcheck of a proof on several workers: its digits,
  column sums and limb weights are computed on all of them, and each round
  of its dense tail is one pass over the tables
  ([#1388](https://github.com/zakura-core/common/pull/1388)).
- Sped up the GKR reduction of a proof's opening: its row rounds use the
  vector field kernels on x86-64, and its short rounds no longer wake the
  worker threads
  ([#1390](https://github.com/zakura-core/common/pull/1390)).
- Shortened proving with more than one worker by sharing the remaining
  single-threaded parts of the BEEP commitment and opening among the workers.
  Proofs are unchanged
  ([#1393](https://github.com/zakura-core/common/pull/1393)).
- Sped up the start of a proof's BitZ reduction on several workers: the
  integer folds and the prime fingerprints are prepared on all of them
  ([#1394](https://github.com/zakura-core/common/pull/1394)).
- Reduced the memory a proof's GKR reduction touches: the tables of its
  finished layers are filled again by later layers instead of allocated
  anew, which removes about ten thousand page faults a proof on Linux
  ([#1395](https://github.com/zakura-core/common/pull/1395)).
- Shortened the witness commitment by hashing Merkle rows without copying
  them first, and on x86-64 with `merkle-batches` by hashing leaves and nodes
  in eight AVX2 lanes. Proofs are unchanged
  ([#1397](https://github.com/zakura-core/common/pull/1397)).
- Removed a field product for each value of the largest folded table of a
  proof's GKR reduction
  ([#1398](https://github.com/zakura-core/common/pull/1398)).
- Sped up proving and verifying on several workers: the Pallas gate and
  lookup reductions now run their sums over the relation on all workers.
  Proofs are unchanged
  ([#1405](https://github.com/zakura-core/common/pull/1405)).
- Sped up proving on several workers: the blocks of a binary circuit are
  evaluated on all workers, each once the blocks that it reads are done.
  Proofs are unchanged
  ([#1408](https://github.com/zakura-core/common/pull/1408)).
- Replaced the seeded BEEP witness mask with a fixed pad placement. Proofs
  no longer carry the 32-byte masking seed, so regenerate Hinoki proofs
  when upgrading. Key digests are unchanged
  ([#1431](https://github.com/zakura-core/common/pull/1431)).
- Key generation now refuses an opening whose masked blocks need more than
  1,680 copied pads, or whose disclosed values exceed the pads that the
  placement holds
  ([#1431](https://github.com/zakura-core/common/pull/1431)).
- Sped up proving: the Pallas gate and lookup reductions reduce each of
  their sums of products once instead of each product, and no longer work
  out a round coefficient that is not sent. Proofs are unchanged
  ([#1435](https://github.com/zakura-core/common/pull/1435)).
- Sped up the ring switch of a proof, which now sums witness words and
  weights a byte at a time instead of a bit at a time. Proofs are unchanged
  ([#1436](https://github.com/zakura-core/common/pull/1436)).
- Sped up the ring switch of a proof, which now reads the projected binary
  weights once before its packed rounds, and with one worker binds and sums
  each later round in one pass. Proofs are unchanged
  ([#1437](https://github.com/zakura-core/common/pull/1437)).
- Sped up proving and verifying on one worker: the Pallas gate and lookup
  reductions weight the last factor of each product with one multiplication
  fewer, and one worker no longer fills tables that exist for several to
  share. Proofs are unchanged
  ([#1438](https://github.com/zakura-core/common/pull/1438)).
- Made the binary gate sumcheck of a proof faster: the prover keeps the gates
  of a key's products as runs in place of a table that it built for each
  proof, and reads a word of packed operands at a time. Proofs and key digests
  are unchanged
  ([#1439](https://github.com/zakura-core/common/pull/1439)).
- Sped up proving and verifying on several workers: a round of the Pallas
  gate sumcheck asks the workers once for all its tables, and the tables,
  the lookup selection's folds and the equality tables that were built on
  the calling thread are shared. Proofs are unchanged
  ([#1440](https://github.com/zakura-core/common/pull/1440)).
- Made the binary claim of a proof faster: the prover reads the weights of a
  group's temporary products as the rows and lanes that they are products of,
  and no longer makes each weight. Proofs and key digests are unchanged
  ([#1441](https://github.com/zakura-core/common/pull/1441)).
- Sped up the ring switch of a proof, which now proves one more round from
  sums by witness byte and writes its tables for the projected binary
  columns a round later, at half the size. Proofs are unchanged
  ([#1442](https://github.com/zakura-core/common/pull/1442)).
- Made the binary claim of a proof faster: the projection after a layer of
  temporary products starts from the group templates that the layer's weights
  were read from. Proofs and key digests are unchanged
  ([#1443](https://github.com/zakura-core/common/pull/1443)).
- Sped up proving and verifying on several workers: the weights that the
  Pallas gate sumcheck's terminal claim adds for the factors of each product
  are worked out and added a piece of the products to a worker, where every
  worker read all of them before. Proofs are unchanged
  ([#1444](https://github.com/zakura-core/common/pull/1444)).
- Made the binary claim of a proof faster, most of all on Linux: the prover
  reads the second round of the gate sumcheck from the packed operands and
  makes its table of right factors at half the size. The evaluator of a block
  without a program always has its step decoder expanded in its loop, which
  the witness of a proof on several workers depends on. Proofs and key digests
  are unchanged
  ([#1445](https://github.com/zakura-core/common/pull/1445)).
- Made the bit sumcheck of a proof about a fifth faster: its packed rounds
  reduce a word's sums once and the products of a share of words together,
  and the prover folds dense tables a round sooner. Proofs and key digests
  are unchanged
  ([#1459](https://github.com/zakura-core/common/pull/1459)).
- Made the bit sumcheck of a proof about a tenth faster again: its first and
  dense rounds reduce the products of a share together, and a limb's weight
  takes one multiplication a digit. Proofs and key digests are unchanged
  ([#1463](https://github.com/zakura-core/common/pull/1463)).
- Added the public field `fold_raise` to `OpeningProfile`: the rows by which
  each fold of BEEP's first level raises the agreement it asks for, which
  lowers the fold's proof of work. Zero keeps a key as it was. Key generation
  fails for a raise without Johnson slacks, or one that would take the key
  more queries. `HinokiKey::into_device` panics for a key with a raise
  ([#1465](https://github.com/zakura-core/common/pull/1465)).
- Added AArch64 NEON/PMULL batch kernels behind the existing binary field API with automatic portable fallback. Proofs and key digests are unchanged
  ([#1467](https://github.com/zakura-core/common/pull/1467)).
- Reduced BEEP proof generation work by reusing the witness mask layout when
  building the opening weights
  ([#1473](https://github.com/zakura-core/common/pull/1473)).
- Tightened BEEP explicit-slack schedules using the exact finite-field
  Reed-Solomon Johnson-regime mutual correlated agreement exceptional bound
  from Dao, Kominers, and Thaler (ePrint 2026/2056, Theorem 4.4 / Corollary
  6.6) with BEEP Theorem 3.4 Part 2 and automatic lossless per-fold agreement
  raises at both levels, cutting OOD samples and fold proof-of-work across
  explicit-slack profiles and binding the schedule under domain tag
  `beep-dkt26-v1`
  ([#1476](https://github.com/zakura-core/common/pull/1476)).
- Sped up the Pallas gate sumcheck by using upper-limb Montgomery challenges.
  The verifier key digest now binds the protocol tags. Existing key pins and
  proofs need a coordinated protocol upgrade ([#1477](https://github.com/zakura-core/common/pull/1477)).
- Absorb BEEP vectors into the opening transcript with one frame per vector
  to reduce prover and verifier hashing. The framing changes challenges, so
  provers and verifiers need a coordinated upgrade
  ([#1480](https://github.com/zakura-core/common/pull/1480)).
- Renamed two transcript labels to `Halo2 BitZ reduction v1` and
  `Halo2 BitZ masked BEEP bridge v1`. Key digests change, and proofs made
  before this change no longer verify. Provers and verifiers need to upgrade
  together
  ([#1482](https://github.com/zakura-core/common/pull/1482)).
- Reduced transcript hashing for BitZ and ring-switch openings. The v2
  transcripts change proof challenges and key digests, so provers and
  verifiers need matching versions
  ([#1485](https://github.com/zakura-core/common/pull/1485)).
- Reduced hashing when generating and verifying BEEP openings while preserving
  proof compatibility ([#1487](https://github.com/zakura-core/common/pull/1487)).

### Removed

- Removed the `unstable-temporary-products` feature. Temporary products are
  always built
  ([#1419](https://github.com/zakura-core/common/pull/1419)).

### Fixed

- Preserve projection boundaries when reusing binary-circuit parts
  ([#1318](https://github.com/zakura-core/common/pull/1318)).
- Build announced projection blocks without waiting on their own cache entries,
  and count them as used only after a successful copy
  ([#1318](https://github.com/zakura-core/common/pull/1318)).
- Build a projection block again when it holds a copied one, so that reusing it
  does not commit a word operand twice
  ([#1318](https://github.com/zakura-core/common/pull/1318)).
- Accept advice from a reloaded copy of a device key and return an error for
  missing witness advice
  ([#1318](https://github.com/zakura-core/common/pull/1318)).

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
