# us-code: what the code does and what soundness rests on today (salted P vs hybrid P_h)

> **Corrected after review.** This note was corrected by the consolidation according to
> `us-review.md`; the consolidated statement is `unsalt-sound.md`, which wins wherever the two differ.
> Corrections made in this note: (1) section 7: the reduction makes at most Q + q_T queries (one transcript replay), not Q. (2) summary
> and section 6: the key digest contains the frame but is not an input to verification, so the relabelling
> needs no case for it. The error exponents of section 4.2 were not re-run by the reviewer.

Scope: read-only study of `/home/user/common/crates/hinoki/src` at HEAD `b0ef6e6` (working tree clean),
the unapplied diff `formal/experiments/models/hyb/thm/hybrid.clean.diff` (= `formal/notes/hybrid.md` section 9),
and the docs. Nothing under `src/` was modified; no Lean was written by this task. Scratch scripts:
`/tmp/claude-0/s/819529963963/scratchpad/us/code/{params.py,hashcheck.py,multiproof.py}`.

Status words: READ = read in the source, cited by file:line. RUN = executed by me in this task.
SKETCH = paper argument written here, not machine-checked, not reviewed. INHERITED = taken from an earlier
note, not re-derived. All paths below are relative to `/home/user/common/crates/hinoki/` unless absolute.

P = protocol as coded today (both trees salted). P_h = P plus the diff of hybrid.md section 9.

---------------------------------------------------------------------------------------------------
## 0. Summary of findings

1. (READ) The salt enters the verifier in exactly two places: as the first 32 bytes of the leaf-hash input
   (`src/pcs/beep/mod.rs:956-960`, `src/pcs/commitment.rs:607-611`) and as an absorbed transcript message
   (`beep/mod.rs:953-955` via `framed_bytes`, 677-687). No other verifier check reads it. No verifier check
   reads the salt *seed* (prover-only, never on the wire).
2. (READ + RUN) Every hash role has its own BLAKE2s parameter block (personalisation, key length, tree
   parameters); the 9 non-XOF-block roles and the XOF output blocks are pairwise distinct as parameter
   blocks, before and after the diff. Within the labelled role (`HinokiS1`) the 11 non-test labels give
   length-prefixed prefixes none of which is a prefix of another. The diff adds one new parameter block
   (`HinokiB1`) and removes nothing.
3. (READ + RUN) The Merkle verifier fixes the depth to log2(positions), selects left/right from the bits of
   the transcript-derived position, and never reads a leaf hash from the wire (it recomputes it). In a
   free-hash model (79,008 position sets, exhaustive up to height 4) the value compared with the root always
   has each recomputed leaf hash at depth exactly `height` on the path given by its position bits.
4. (READ) P_h's verifier is P's verifier with: one flag bit more in the frame byte (the frame also enters the key digest, but the key digest is not
   an input to verification: the transcript absorbs the relation digest, which has no frame; section 6,
   F6; added after review), level-0 leaf hash
   `HinokiB1(tag(i) || row)` instead of `HinokiA1(salt_i || row)`, the level-0 salts neither read nor
   absorbed, and the length pre-filter reduced by `32 * q0`. Nothing else on the verifier side changes.
5. (READ) The repository contains NO soundness proof of P. `docs/protocol.md:380-382`, `docs/piop.md:533-534`
   and `CHANGELOG.md:126` say so explicitly. What exists is a per-round parameter target ("about 2^-128
   counting work bits") and one local lemma (ring-switch batch, `docs/piop.md:423-455`).
6. (SKETCH, section 7) The code facts above support a zero-loss relative statement in the random-oracle
   model for every profile whose two trees have different lane counts (all three pinned profiles: 16 and 8
   lanes): an accepting P_h proof maps to an accepting P proof (insert salts `tag(i)`), under an injective
   renaming of oracle inputs. This is offered to the theorem tasks as a sketch; it is not machine-checked.
7. No soundness weakness introduced by the diff was found. Observations about either protocol that are not
   the question asked are listed separately in section 8.

---------------------------------------------------------------------------------------------------
## 1. Every hash use (READ; layouts cross-checked RUN where stated)

The crate uses BLAKE2s-256 (`blake2s_simd` 1.x) everywhere in the proof system; BLAKE3 appears only in
prover-side device code (`src/lowmem/mod.rs:389-394`) and a test RNG (`beep/mod.rs:457`), never in
verification.

### 1.1 Table of roles (a role = one BLAKE2s parameter block)

BLAKE2s parameter block fields: digest length, key length, fanout, depth, leaf length, node offset (48 bit),
node depth, inner length, salt (8 bytes, always zero here; not the Merkle "salt"), personalisation (8 bytes).

| # | role | parameter block | input (bytes) | where |
|---|---|---|---|---|
| R1 | Merkle internal node, BOTH trees | personal `HinokiN1`, otherwise default (32,0,1,1,0,0,0,0) | `left(32) || right(32)` = 64, exactly one block | `commitment.rs:451,454,591-600`; batched 555-589 |
| R2 | salted leaf, BOTH trees in P; level 1 only in P_h | personal `HinokiA1` | `salt(32) || row`, row = `lanes` field elements, each 16 bytes little-endian (`binary_field.rs:22-28`, a bijection u128 <-> bytes). 288 bytes for 16 lanes, 160 for 8 lanes | `commitment.rs:452,457-458,607-622`; batched 516-553 |
| R3 | position-bound leaf, level 0 in P_h only (diff) | personal `HinokiB1` | `tag(i)(32) || row(256)` = 288; `tag(i)` = `i as u64` LE then 24 zero bytes | diff, `commitment.rs` hunk at 450 and 605 |
| R4 | labelled digest: transcripts, work, mixer, key and relation digests | personal `HinokiS1` | `len(label) as u64 LE || label || role-specific body` | `suite.rs:20-31` |
| R5 | keyed BLAKE2Xs root: row salts, field masks, binary weights | key length 32 (the seed), node offset `0xffff << 32`, no personal | the literal label: `Hinoki/S1/row-salts`, `Hinoki/S1/field-masks`, `Hinoki/S1/binary-weights` | `suite.rs:38-48,92-94` |
| R6 | unkeyed BLAKE2Xs root (`expand`) | key length 0, node offset `0xffff << 32`, no personal | a 32-byte R4 digest | `suite.rs:33-36,92-94` |
| R7 | BLAKE2Xs output block `index` | fanout 0, depth 0, leaf length 32, node offset `0xffff << 32 | index`, inner length 32 | the 32-byte R5/R6 root | `suite.rs:55-64,143-146` |
| R8 | device seed (prover only, feature `device-prover`) | key length 32, personal `HinokiS1` | `draws(8) || random(32)` | `lowmem/mod.rs:150-156` |
| R9 | unsalted test leaf (`cfg(test)` only) | personal `HinokiL1` | row | `commitment.rs:455-456,602-605` |
| R10 | plain BLAKE2s (tests only) | default | - | `transcript/mod.rs:234`, circuit tests |

RUN (`hashcheck.py`): (i) `hashlib.blake2s(L||R, person=b"HinokiN1")` and
`hashlib.blake2s(salt||row, person=b"HinokiA1")` reproduce the two digests pinned in
`commitment.rs:885-911`, which confirms "personalisation only, payload only, no label or length prefix" for
R1 and R2; (ii) the parameter blocks of R1-R6, R8-R10 and of R7 for index 0, 1, 2^32-1 are pairwise
distinct (12 blocks); R7 differs from every other role for every index because it alone has
(fanout, depth) = (0, 0).

### 1.2 Labels under R4 (`HinokiS1`) and their bodies

| label | body | use | where |
|---|---|---|---|
| `Halo2 BitZ circuit proof v1` | transcript frames | circuit transcript | `transcript/mod.rs:39-41`, `proof/mod.rs:204-220` |
| `Halo2 BitZ Akita reduction v1` | transcript frames | BitZ reduction transcript | `pcs/mod.rs:36,357,407` |
| `Halo2 BitZ ring switch v1` | transcript frames | ring-switch transcript | `pcs/mod.rs:370,417` |
| `Halo2 BEEP opening v1` | transcript frames | BEEP opening transcript | `beep/mod.rs:595` |
| `Halo2 BEEP witness binding v1` | transcript frames | the two binding points | `beep/mod.rs:259-263` |
| `Halo2 BEEP compact mixer v1` | `mixer_seed(32)`, then finalize and expand (R6, R7) | mixer stream: 8 bytes per pad index, 16 per scale, redraw a zero scale | `beep/compact_mask.rs:53-78` |
| `Halo2 BitZ opening proof of work v1` | `digest(32) || bits(u32 LE) || nonce(u64 LE)` | grinding of Exchange and BEEP transcripts | `transcript/mod.rs:22,93-102` |
| `zcash/halo2-blake2s-bitz/work/v1` | `seed(32) || nonce(u64 LE)`, 10 bits | sumcheck round work | `proof/reductions/sumcheck.rs:14,46-61` |
| `zcash/halo2-hinoki/key/v2` | fixed-width fields incl. the 6-byte frame | key digest (pins a verifier; NOT absorbed by any transcript) | `proof/mod.rs:158-167`, `beep/mod.rs:243-250` |
| `zcash/halo2-bitz/native-pallas-key/v1` | relation description | relation digest (absorbed by the circuit transcript) | `proof/keygen.rs:194-274` |
| `zcash/halo2-hinoki/device-seed/v1` | key digest, instance, advice | prover-only seed key | `lowmem/mod.rs:579-590` |

RUN: none of the 11 prefixes `len(label) || label` is a prefix of another (distinct labels of equal length
differ inside the label; labels of different length differ in the first 8 bytes).

### 1.3 Transcript operations (READ, `transcript/mod.rs:28-143`)

* absorb(m): `0x00 || len(m) as u64 LE || m` (lines 32-49). `absorb_fields` is the same frame per field
  (52-73; equivalence tested at 281-310).
* squeeze(n): update `0x01 || n as u64 LE`; output = first n bytes of BLAKE2Xs(finalize(state)) (R6, R7);
  then the n output bytes are hashed back in, unframed (75-81).
* grind/check_work(bits): `D = finalize(state)` with no marker; the nonce must satisfy
  leading_zeros(first 8 bytes LE of `HinokiS1("...proof of work v1" body D || bits || nonce)`) >= bits; then
  absorb(nonce as 8 bytes) (93-142).
* The frame stream is uniquely parseable left to right (marker, length, payload). A string ending in a
  dangling squeeze header with n > 0 cannot also be a complete frame sequence, so a grind digest
  (finalize on complete frames) and a challenge root (finalize after a squeeze header) are never taken at
  the same byte string. Every squeeze in the verifier has n in {16, 32} (`field`, `context`, work seed).

### 1.4 Can inputs of different roles collide as (parameter block, byte string) pairs?

No, before or after the diff, for the trivial reason that the roles have pairwise distinct parameter
blocks (1.1). Within a role:

* R4: distinct labels give non-prefix-comparable starts (1.2); each label has one body layout.
* R1: both trees' nodes share R1 and the node hash binds neither level, index nor tree. Inputs are always
  exactly 64 bytes.
* R2 in P: level-0 and level-1 leaves share `HinokiA1`. Their inputs differ in length (288 vs 160) when the
  second fold is 3 (`recursive_k: 3`, all pinned profiles); they have the SAME length 288 when
  `second_fold_log = 4` (admitted by `Policy::new`, `beep/mod.rs:95`). So in P the two trees' leaves are
  domain-separated by length only, and not at all for `recursive_k = 4`. In P_h level 0 uses R3 and level 1
  uses R2, so the two trees' leaves are separated by personalisation for every admissible profile.
* Leaf vs node: separated by personalisation (R2/R3 vs R1), not by length. The task's concern "a 16-element
  unsalted leaf is 256 bytes; a node is 64; a salted leaf 288 or 160" is settled by the personalisation;
  note also that the P_h level-0 leaf input is 288 bytes, not 256 (the 32-byte tag replaces the salt).
* The row length is never prover-controlled: the verifier splits the opened fields with
  `chunks_exact(width)`, `width = params.lanes()` from the policy (`beep/mod.rs:939,956-957`).

Caveat on what "cannot collide" means: distinct (parameter block, input) pairs. Treating different
parameter blocks as independent random oracles is a modelling assumption about BLAKE2s (the block is XORed
into the IV), not something the code proves.

---------------------------------------------------------------------------------------------------
## 2. The verifier's Merkle check (READ `commitment.rs:803-877`, `beep/mod.rs:937-963`; RUN model check)

* Positions: `Transcript::positions` (`beep/mod.rs:715-721`) squeezes field elements, takes
  `bits & (positions - 1)`, inserts into a `BTreeSet` until `queries` distinct values exist, returns them
  ascending. `positions` is a power of two (`Code::positions`, `commitment.rs:84-86`).
  `Policy::new` rejects `queries > positions` (`beep/mod.rs:122-127`), so the loop terminates.
* The wire carries, per level: the opened rows, the siblings, and (P: both levels; P_h: level 1 only) one
  32-byte salt per opened row. It never carries leaf hashes or positions; the verifier recomputes both.
* `verify(root, leaves, positions, hashes, siblings)` (845-877) rejects unless: positions nonempty, one hash
  per position, last position < leaves, strictly increasing, and `siblings.len() ==
  sibling_count(positions, leaves)` exactly. It then runs `walk` for `leaves.ilog2()` levels: at each level
  each active node takes its neighbour if that is active (even position, next active = position + 1),
  otherwise the next wire sibling; parent = `node(hash, sibling)` if the position is even, else
  `node(sibling, hash)`; parent position = position / 2. Accept iff the single remaining value equals the
  root.
* Consequences (READ, and RUN in a free-hash model, `multiproof.py`): path length is fixed (= log2 leaves:
  18/17, 19/18, 13/13 for the pinned geometries); left/right is selected by the bits of the position; a
  leaf cannot be presented at another depth (it would need an R2/R3 output equal to an R1 output, or a
  value used at two depths) or another position; every wire sibling is used exactly once; no caps (the
  root is one hash); the number of siblings is determined by the positions, so there is no slack in the
  encoding. RUN: for all 65,808 nonempty position sets of trees of height 1-4, 12,000 random sets of height
  5-10 and 1,200 random sets with the pinned (height, queries) pairs, with arbitrary atoms as siblings,
  the term compared with the root contains each leaf atom exactly once, at depth = height, on the path
  given by the bits of its position (most significant bit first). This is a check of my Python port of
  `walk`/`verify`, not of the Rust binary.
* Final level: the wire omits one lane per row (the first lane with nonzero fold weight); the verifier
  reconstructs it from the final message so that the fold relation holds, then Merkle-checks the
  reconstructed row (`beep/mod.rs:634-675,942-967`). Equivalent to reading the lane and checking the fold.
* The leaf hash input per level: P: `salt_j || row_j`; P_h level 0: `tag(indices[j]) || row_j` with
  `indices[j]` the verifier's own position (diff, `beep/mod.rs` hunk at 950). So in P_h the position is
  bound twice: by the path and inside the leaf preimage.

---------------------------------------------------------------------------------------------------
## 3. What Fiat-Shamir binds (READ)

Four chained transcripts plus the binding transcript.

1. Circuit transcript (`proof/mod.rs:204-220`, `proof/verifier.rs:74-96`): application domain, relation
   digest, log rows, instance (lengths and cells), ROOT_0, the 6-byte frame, a tag, mixer seed, the two
   binding values, a tag; then work, challenges, the Pallas and bit sumchecks; finally a 32-byte context is
   squeezed.
2. Reduction and ring-switch transcripts (`pcs/mod.rs:330-347`): context, ROOT_0, mixer seed, binding
   values, shape frame, the 6-byte frame, tags; the ring-switch transcript also absorbs the whole reduction
   stream (371, 418). A second 32-byte context is squeezed (596-600).
3. Binding transcript (`beep/mod.rs:252-263`): ROOT_0, frame, data_words, mixer seed -> 2 binding points.
4. BEEP opening transcript (`beep/mod.rs:769-1005`), in order:
   a. ROOT_0, frame, data_words, mixer seed (792); binding values (793); context (794); every extended
      weight (795); target (796); batch work; gamma.
   b. level 0, each of 4 folds: DEEP points squeezed; DEEP evaluations absorbed; 2 polynomial coefficients
      absorbed; fold work; x; batch work; gamma (812-897).
   c. ROOT_1 absorbed (913-914); level-1 pins squeezed; pin claims absorbed (915-923).
   d. query work (937); LEVEL-0 POSITIONS squeezed (938).
   e. opened level-0 rows absorbed (947); siblings absorbed, one frame each (950-952);
      **P only: the q0 level-0 salts absorbed, one 32-byte frame each (953-955)**; Merkle check (961).
   f. batch work; gamma over pins and queries (982-983).
   g. level 1, each of 3 folds as in b; FINAL MESSAGE absorbed and its inner product checked (899-905);
      query work; LEVEL-1 POSITIONS squeezed; reconstructed full rows absorbed (673); siblings absorbed;
      level-1 salts absorbed (both P and P_h); Merkle check; fold check; end. Nothing is squeezed after the
      level-1 openings.

Answers to the task's questions:

* Is the salt absorbed anywhere? Yes, in P: level-0 salts at (e), before the challenges of (f); level-1
  salts at the very end, after the last challenge. Nowhere else. The salt SEED is never absorbed.
  In P_h the level-0 salts do not exist; nothing is absorbed in their place; level 1 unchanged.
* Are opened leaves absorbed? Yes: rows and siblings at both levels (leaf hashes themselves are not, they
  are functions of absorbed data in P; in P_h of absorbed data and the positions).
* Are query positions derived after both roots and the final message? Level-0 positions: after ROOT_0,
  all level-0 fold messages, ROOT_1 and the level-1 pin claims, but BEFORE the level-1 folds and the final
  message (the level-0 answers are batched into the level-1 claim at (f), so this order is inherent).
  Level-1 positions: after everything including the final message. Each position draw is preceded by
  `query_work` bits of grinding.
* Does any challenge depend on the level-0 salts in P? Yes: every challenge from (f) on. That dependence is
  not needed for binding the opened rows (the rows and siblings are absorbed, and the salt only feeds the
  leaf hash, which is checked against the already absorbed root); in P_h it is gone.

---------------------------------------------------------------------------------------------------
## 4. Soundness parameters as the code computes them, and what the repository claims

### 4.1 `Policy::security` (READ `beep/mod.rs:293-430`)

Per level, with n = positions, rate 2^-l, explicit slack 2^-p (`slack_logs`):
agreement threshold a = ceil(sqrt(n * dim)) + ceil(n / 2^p) rows, b = n - a "bad" positions, list bound
L = floor(n (a - (dim-1)) / (a^2 - n (dim-1))) (`johnson`, 396-409); queries = least q with
prod_{i<q} (a-i)/(n-i) <= 2^-(129 - query_work), computed with upward rounding (`distinct_queries`,
413-430); fold work = ceil_log2(b + 1 + 2L), batch work = ceil_log2(L); DEEP samples per fold =
ceil(fold_sample_bits / (128 - half_log)) with fold_sample_bits = max(default schedule,
128 + 3(128 + ceil_log2 L) - 2 floor_log2(b+1)); binding samples = ceil((128 + 2 ceil_log2 L)/(128 - log)),
required <= 2. Constants: TARGET = 128, FIELD_BITS = 128, JOHNSON_SLACK_LOG = 8 (19-29). All of these and
the frame are covered by the key digest (243-250).

### 4.2 The pinned geometries (RUN: `params.py`, a Python port of 293-430; INHERITED packed_log)

The packed_log of the pinned circuits (16, 17 for the Recovery ladder; 13 for the key-switch
authorization) is INHERITED from `formal/notes/hyb-scope.md` (which ran the real `Policy::new`); I did not
re-run the real keys. The port is calibrated against five independent sources: the repository test
`beep/mod.rs:1177-1190` ((37, 28) at packed_log 15), `docs/protocol.md:292-294`, the table in
`crates/orchard/src/circuit/halo2/recovery/key_switch/authorization.md:97-100` (58 (116.8), 33 (116.1);
37 (111.0), 28 (111.5)), the task's query counts (38/28, 58/33) and hyb-scope's fold samples
[6,6,6,5,5,5,5]. All reproduced.

| profile | level | rows n | lanes / leaf bytes | tree height | agreement a | list L | queries | log2 query error (distinct) | plus work | fold / batch work |
|---|---|---|---|---|---|---|---|---|---|---|
| Recovery 6-8~14-10, N=2^16, work 18 | 0 | 262,144 | 16 / 288 | 18 | 32,784 | 5,736 | 38 | -114.000 | -132.000 | 18 / 13 |
| | 1 | 131,072 | 8 / 160 | 17 | 8,320 | 456 | 28 | -111.435 | -129.435 | 17 / 9 |
| Recovery 6-8~14-10, N=2^17, work 18 | 0 | 524,288 | 16 / 288 | 19 | 65,568 | 6,373 | 38 | -113.987 | -131.987 | 19 / 13 |
| | 1 | 262,144 | 8 / 160 | 18 | 16,640 | 469 | 28 | -111.404 | -129.404 | 18 / 9 |
| key-switch auth 4-7~12-11, N=2^13, work 13 | 0 | 8,192 | 16 / 288 | 13 | 2,050 | 769 | 58 | -116.801 | -129.801 | 13 / 10 |
| | 1 | 8,192 | 8 / 160 | 13 | 729 | 355 | 33 | -116.145 | -129.145 | 13 / 9 |

Sum of the two query terms "with work": 2^-129.21, 2^-129.18, 2^-128.44. Final message lengths 512,
1,024, 64 words. These are the code's parameter targets for the query rounds only, not soundness errors of
the protocol.

### 4.3 What the repository claims, and where

* `docs/protocol.md:367-382` ("Security"): experimental; parameters from BEEP Theorem 4.6 and
  list-decoding inside the Johnson radius; raw query bounds 111.03 and 111.50 bits (the 2^15-word
  stand-in), "about 128.24 bits in the work model"; and: "A composed analysis still needs to establish
  round-by-round soundness, end-to-end classical security in the random-oracle model, and zero knowledge."
* `docs/piop.md:540-590` ("Error budget"): per-challenge target about 2^-128 "with no margin for the
  losses of a composed analysis", counting each work bit as a security bit; statistical BEEP sum 2^-108.2,
  2^-124.2 counting work, for the 2^15 stand-in; a list of five parts of the opening that BEEP Theorem 4.6
  does not cover (binding evaluations, interleaved DEEP samples of the first fold, distinct queries, the
  final message, all proof of work); the BEEP paper "is a preprint and proves the theorem in outline".
* `docs/piop.md:423-455`: one local proof (ring-switch batch), "takes the committed message as fixed.
  Tying that message to the Merkle root through the binding evaluations and BEEP belongs to the composed
  argument, which remains open."
* `docs/piop.md:533-534`: "The protocol also needs a composed soundness argument."
* `CHANGELOG.md:126`: "The soundness and zero-knowledge analysis is incomplete."
* `crates/orchard/.../key_switch/authorization.md:88-104`: "These are the opening's parameter targets, not
  a proof of the composed system's soundness."

So: NO written soundness proof of the salted protocol exists in the repository, and no knowledge-soundness
or extractability claim is made anywhere. No budget anywhere accounts for a hash term (Merkle collisions,
Fiat-Shamir query count). A soundness statement for P_h can therefore only be relative to P.

---------------------------------------------------------------------------------------------------
## 5. The hybrid diff, hunk by hunk (READ; `git apply --check` RUN at the repository root: passes)

Verifier-side (shared prove/verify code counts as verifier-side):

| hunk | change | effect on verification |
|---|---|---|
| `beep/mod.rs` @23 | `COMPACT_MASK_FLAGS` 0b1100_0000 -> 0b1110_0000 | frame byte 0 changes (e.g. 0xcf -> 0xef). The frame is absorbed by the circuit transcript (`proof/mod.rs:216`), both Exchange transcripts (`pcs/mod.rs:336`), the binding transcript and the BEEP transcript (`beep/mod.rs:254`), and enters the key digest (244). RUN: for every admissible packed_log (10..=18) bit 5 is free, the low 5 bits still decode packed_log, and the sets of P and P_h values of the byte are disjoint. So every challenge of P_h is drawn at a transcript string that P never hashes, and P and P_h keys have different key digests. |
| `beep/mod.rs` @172 | `accepts_proof_len`: salts counted for `level > 0` only | decode pre-filter (`proof_encoding.rs:48-58`): fixed part shrinks by 32 * q0 (1,216 bytes for 38 queries; 1,856 for 58). Not a security check; the exact sibling count is enforced in `verify`. |
| `beep/mod.rs` @950 | level 0: no `framed_bytes` for salts; leaf = `hash_bound_leaf(row, position)` with `position` from the verifier's `indices`; level > 0 unchanged | the only change to the accept predicate besides the frame: (i) q0 * 32 wire bytes are not read, (ii) q0 absorb frames are not hashed, (iii) the leaf hash is R3(tag(i) || row) in place of R2(salt || row). |
| `commitment.rs` @450, @605 | `BOUND_LEAF_PERSONAL = "HinokiB1"`, `position_tag`, `hash_bound_leaf`, `hash_tagged_leaf`; `hash_salted_leaf` now delegates with `salted = true` | defines R3; R2 is byte-for-byte unchanged (same state, same updates). `position as u64` is exact (positions < 2^21 for admissible policies). |

Prover-only: `commit(params, message, salted)` (level 0 passes `false`, level 1 `true`; `pcs/mod.rs:267`,
`beep/mod.rs:910`), `commit_salted(.., Option<Seed>)`, `commit_salted_roots`, `fill_leaf_tags`,
`hash_salted_leaves(.., salted, ..)` and its batched form, `coset_subtree`, `RowSource::Salted { seed:
Option }`, `Oracle::salts` (unreachable for an unsalted oracle; the level-0 call is removed). Tests and
pinned constants adjusted. There is a single commitment implementation in the crate (the low-memory path
is `commit_salted_roots` in the same file), and no other crate contains Merkle or leaf code (grep for
`HinokiA1`, `HinokiN1`, `row-salts`, `accepts_proof_len` outside `crates/hinoki/src`: none).

Not changed: `proof_encoding.rs` (the opening is one u32-length-prefixed stream, 105-108, 110-113; it just
gets shorter), `verifier.rs`, `suite.rs`, `transcript/`, node hashing, the multiproof, level 1 entirely,
all parameters of section 4 (queries, work, samples are functions of the policy, not of the salts).

Encoding and malleability:

* Trailing bytes are rejected at every layer in both protocols: `proof_encoding.rs:54`
  (`!bytes.is_empty()`), `pcs/mod.rs:409` (reduction), `beep/mod.rs:1047` (`Wire::Verify([])`).
  The diff does not touch these.
* Can a P proof be re-encoded as a P_h proof? Dropping the 38 salts gives a well-formed P_h byte string,
  but it is rejected except with the probability of a fresh attempt: all challenges differ (frame byte in
  every transcript) and the level-0 leaf hashes are under another personalisation with a tag in place of
  the salt. Conversely, inserting the salts `tag(i_j)` into a P_h proof gives a well-formed P byte string;
  it verifies under P only if the P transcript reproduces the same challenges and R2 reproduces the R3
  values, which for real BLAKE2s it does not. (In the idealised model of section 7 this insertion is
  exactly the reduction.) The length filters do not separate the two encodings (the sibling-count window is
  hundreds of hashes wide); they need not.
* Field elements: every 16-byte string is a valid element, so there are no non-canonical encodings in the
  BEEP stream. Nonces: several nonces satisfy a work check, but each nonce is absorbed before the next
  challenge, and every grind is followed by a challenge, so replacing one invalidates the rest.
* The only wire data after the last challenge are the level-1 rows, siblings and salts (both protocols).
  They are checked against ROOT_1 by the Merkle check; changing them needs a second preimage or collision.
  In P the level-0 salts are both absorbed and Merkle-bound; in P_h there is nothing there to maul.
* Neither protocol claims non-malleability or simulation extractability; none was examined.

---------------------------------------------------------------------------------------------------
## 6. The interface a relative soundness theorem can use (all READ above)

F1. Level-0 leaf: P: R2(s || r), s in {0,1}^256 read from the wire (a malicious prover chooses it freely),
    r = 16 elements; P_h: R3(tag(i) || r), i = the verifier's position. Both 288 bytes. Level-1 leaf: R2,
    160 bytes on all pinned profiles, identical in P and P_h.
F2. The verifier computes all leaf hashes itself. Node hash R1, identical in P and P_h.
F3. Merkle: fixed depth, path = position bits, exact sibling count (section 2).
F4. Transcript: identical in P and P_h except (a) the frame byte wherever the frame is absorbed, (b) the q0
    frames `0x00 || 32 as u64 LE || salt_j` between the level-0 siblings and the following batch-work
    digest. The level-0 positions are a function of bytes already in the transcript string (the squeezed
    bytes are hashed back in), so (b) is a function of the transcript prefix once salts are fixed to tags.
F5. Everything else the verifier computes (weights, mixer, claims, fold checks, work thresholds, counts) is
    the same function of the policy, the wire data and the challenges in P and P_h.
F6. The key digest is not an input to verification; the relation digest (absorbed) does not contain the
    frame.

---------------------------------------------------------------------------------------------------
## 7. Remark: a zero-loss reduction these facts support (SKETCH; not machine-checked; for the theorem tasks)

Model (hypotheses, all named):
(M1) Each BLAKE2s parameter block of section 1.1 is an independent random oracle on byte strings of any
     length (finalising a prefix of a longer input is just another oracle query). In particular R2, R3, R4
     are independent. This is an idealisation of BLAKE2s, not a property of the code.
(M2) Lane counts of the two levels differ (16 and 8: true for the three pinned profiles, false for
     `recursive_k = 4`).
(M3) Soundness (or knowledge soundness) of P is defined for a Q-query adversary against the verifier of
     the P key with the same relation, shape and policy; the instance may be chosen adaptively.

Claim. Under M1-M3, for every adversary A_h against P_h making Q oracle queries there is an adversary B
against P making at most Q + q_T queries (CORRECTED after review: B replays the transcripts once to learn
the level-0 positions; q_T hash evaluations, no Merkle hash; q_T = 0 if the game counts the verifier's
queries) whose proof is accepted by the P verifier exactly when A_h's proof is accepted by the P_h
verifier, for the same instance. Hence eps_{P_h}(Q) <= eps_P(Q + q_T), and any (straight-line or
rewinding) extractor for P that handles randomised stateful provers applies to B.

Construction. B runs A_h and answers its queries from its own oracles:
* R1, R5-R7 and R4 strings under labels that carry no frame (work hashes, mixer): passed through.
* R3 on 288-byte inputs: answered with R2 on the same input. R2 on 160-byte inputs: passed through.
  R3 on other lengths and R2 on other lengths: fresh lazily sampled values. By M2 the P verifier queries R2
  only at lengths 288 (level 0) and 160 (level 1), so simulated R2 and R3 are independent random
  functions and agree with what the P verifier will compute.
* R4 strings s under the five frame-bearing labels whose frame message carries the P_h flag: answered with
  R4(phi(s)), where phi flips the flag bit to P's value and, if s contains the complete level-0 sibling
  frames of the BEEP transcript, inserts the q0 frames `0x00 || 32 || tag(i_j)` right after them (the i_j
  are read off s by F4). phi is injective and its image (strings with the P flag) is disjoint from its
  domain. R4 strings in the image of phi: fresh lazily sampled values. All other R4 strings: passed
  through. The simulated R4 is a random function. "The frame message" is located by offset: for a fixed
  key the frame sits at a fixed place in each of the five transcripts (after the application domain,
  relation digest, log rows and the instance, whose shape the key fixes, and the root in the circuit
  transcript; after context, root, mixer seed, binding values and shape frame in the Exchange transcripts;
  after the root in the binding and BEEP transcripts), so phi is defined per key. No verifier finalises a
  transcript before its frame is absorbed.
When A_h outputs a P_h proof, B inserts the salts `tag(i_j)` after the level-0 siblings (it can compute the
i_j by replaying the transcript with the simulated oracle). By F1-F5 the P verifier on B's proof makes,
step by step, the image under the renaming of the P_h verifier's queries on A_h's proof, receives the same
answers, and reaches the same decision.

Reading: P_h is P with the prover's level-0 salts forced to the public values tag(i), up to an injective
renaming of hash inputs. Restricting the prover's message space cannot raise the soundness error.

What this does NOT give: (a) an absolute soundness bound for P_h (none exists for P); (b) anything outside
M1, e.g. a collision-resistance-only statement, where the natural claim is instead "Merkle binding of the
level-0 tree needs collision resistance of R3 and R1 in place of R2 and R1"; (c) the case
`recursive_k = 4`, where the simulation above would make simulated R2 and R3 the same function on 288-byte
inputs and is not faithful; (d) a statement about the real BLAKE2s. Since this note was written the
sketch was re-derived by the reviewer (`us-review.md` section 1) and its translation was executed on
honest proofs by `us-proof.md` section 5; it is not machine-checked.

---------------------------------------------------------------------------------------------------
## 8. Observations about EITHER protocol that are not the question asked

None of these is an attack; none was introduced by the diff.

O1. (P and P_h) No soundness proof and no hash-term accounting exist (4.3). The query rounds have
    statistical error 2^-111.4 to 2^-116.8 and reach the 2^-128 target only by counting 13 or 18 grinding
    bits as security bits; `docs/piop.md:540-547` states this.
O2. (P) The two trees' leaves share `HinokiA1`; they are separated by input length only, and not at all
    when `recursive_k = 4` (not used by any pinned profile). P_h separates them by personalisation.
O3. (P and P_h) Node hashes of both trees share `HinokiN1` and bind no level, index or tree identity.
    Depth and position are enforced by the verifier's walk and the leaf/node personalisation, which is the
    standard arrangement.
O4. (docs) `docs/protocol.md:282-294` and `authorization.md:97` describe the JoinSplit at 2^15 packed words
    with 37 level-0 queries; the pinned Recovery keys are reported by `hyb-scope.md` at 2^16 / 2^17 words
    with 38 (INHERITED; consistent with my port). Documentation, not code.
O5. (not examined) `Policy` derives serde `Deserialize` under the device features (`beep/mod.rs:52-63`); a
    key loaded that way does not pass through `Policy::new`. I did not trace whether a verifier can be
    built from such a key. The relation digest hashes one table "without a length"
    (`circuit/relation/split_lookup.rs:24`); not examined. The reductions before BEEP (Pallas, bit
    sumcheck, GKR, ring switch) were not examined beyond their transcript framing.

---------------------------------------------------------------------------------------------------
## 9. What was and was not done

RUN by me: `hashcheck.py` (two repository hash vectors reproduced with hashlib; 12 parameter blocks pairwise
distinct; label prefixes; frame flag disjointness), `multiproof.py` (free-hash model of the multiproof,
79,008 position sets; honest completeness of the model), `params.py` (port of `Policy::security`, six
levels of the three pinned geometries, calibrated as in 4.2), `git apply --check` of the diff.
NOT done: no build or test of the Rust crate, patched or unpatched (the earlier `hyb/thm` harness runs are
INHERITED: 6 honest P_h proofs verify, 258-259 single-bit corruptions each rejected, 39 tests pass); no
adversarial test of the patched verifier; no Lean; no re-run of the real keys to confirm packed_log; no
review of the reductions before BEEP; no check of the BEEP paper's Theorem 4.6.
