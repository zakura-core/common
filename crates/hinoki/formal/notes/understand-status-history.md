# Hinoki ZK status, history, salt cost, reusable harnesses (status-history)

Repo `/home/user/common`, crate `crates/hinoki`. HEAD = branch `claude/friendly-lamport-5ffrwe`
(= `main` tip `deab2d3`). The repository is a SHALLOW clone (`.git/shallow` has 10 graft
points; earliest hinoki history is 2026-12-12). Anything older than that is not recoverable here.

All statements below are read from files/commits unless tagged **[inference]** or **[memory]**.

---------------------------------------------------------------------------------------------

## 1. Documented ZK status today (exact text and locations)

### 1.1 `crates/hinoki/docs/protocol.md` section 10 "Zero knowledge" (lines 334-365)

- l.336-338: "Hinoki and Longfellow both mask sumcheck messages with additive pads, commit to
  pads alongside the witness, and salt their Merkle leaves. **Salting randomizes the leaf hashes
  separately from the transcript masks.**" (this is the only stated rationale for salts anywhere
  in the docs).
- l.346-350: "For the Recovery circuit, Pallas and fp64 sumchecks use additive masks. Committed
  bit pads mask bridge sums, row folds, and quotients. Binary gates, GKR, and ring switching
  carry pad corrections. The BEEP commitment uses the compact mask with 2,048 random pad words
  in a 32,768-word domain and salted Merkle leaves."
- l.354-363 (the open-gap paragraph, verbatim):
  "BitZ's reported instantiation in section 7.3 omits zero knowledge. BEEP section 4.2 adapts
  Zook's folding and code switching without its zero-knowledge layer. Earlier fixed-challenge
  rank experiments exercised selected BEEP disclosures. Hinoki's masks require a joint hiding
  argument for the sampled rows, DEEP evaluations, final message, and earlier transcript. The
  compact mixer reuses pads across packed words. The bridge-sum pads enter both the Pallas
  fingerprints and the fp64 terminal check. A rank argument for BEEP's linear disclosures must
  bound the probability of bad mixer seeds and challenges. **Zero knowledge for the Recovery
  circuit with the compact mask remains open.**"
- Section 11 l.380-382: "A composed analysis still needs to establish round-by-round soundness,
  end-to-end classical security in the random-oracle model, and zero knowledge."

### 1.2 `crates/hinoki/docs/piop.md`

- l.12-13: "The witness commitment uses the compact BEEP mask with salted Merkle leaves."
- l.47: prover "Applies the compact mask, Reed-Solomon encodes the interleaved message, and
  builds a salted BLAKE2s-256 Merkle tree. Sends the root, public mixer seed, and two binding
  evaluations."
- l.52-58: unread committed data: bits between last witness bit and next 128-bit boundary are
  free; "so are the committed words between the 2,048 pads and the first data word"; a 255-bit
  slot may hold x+p. (Honest prover writes zeros in the gap words; see compact_mask.rs.)
- l.124-134 keyed BLAKE2Xs streams: Row salts `Hinoki/S1/row-salts`, "Fresh random seed per
  commitment", "Row i reads 32 bytes at offset 32i"; Field masks `Hinoki/S1/field-masks`,
  "Fresh random seed per batch", 16 bytes per field element. "The prover reveals the salts for
  the opened rows and keeps the salt and mask seeds private."
- l.494-503 (BEEP opening encoding): "For each level the proof gives the opened rows, the
  32-byte siblings, and one 32-byte salt per row. At the final level each row omits the first
  lane whose fold weight is nonzero"; "A leaf uses personalization `HinokiA1`. Its payload is
  the 32-byte salt followed by the complete row in lane order, with each field element encoded
  as 16 little-endian bytes." Parent: personalization `HinokiN1`, 64-byte payload, one block.
  NOTE: the leaf payload contains NO position/index and no tree/level id. Without a salt, two
  equal rows (in the same tree or across the two trees) would hash identically (Zook App. B
  hashes H(x, f(x)) with the position; see section 6).
- l.514-539 "Zero-knowledge masking" details block. l.521-531: compact mask "adds a scaled pad
  to each occupied word and stores each of the 2,048 random pads at an anchor in the same
  message. The mixer spreads the pads across the final-fold blocks that hold data. The verifier
  extends the opening weights to cancel the pad contributions. The public mixer seed is bound
  into the transcript before the circuit reductions... reading 8 bytes for each pad selection
  and 16 bytes per scale, drawing another scale if it is zero."
  l.533-539: "**Proving joint hiding of the full transcript with the compact mask remains open.
  The protocol also needs a composed soundness argument.**"
- l.454-456 (ring switch soundness): tying the committed message to the root "belongs to the
  composed argument, which remains open."
- l.584-596: parts of the opening outside BEEP Theorem 4.6 (binding evaluations and their
  batching challenge; interleaved DEEP samples of the first fold; distinct instead of
  independent queries; final message checked directly; all proof of work).

### 1.3 Other status statements

- `crates/hinoki/CHANGELOG.md` l.121-124 (0.1.0): "The soundness and zero-knowledge analysis is
  incomplete."
- `crates/hinoki/src/pcs/beep/compact_mask.rs` l.1-11 module doc: "The lane rule covers the
  tested Boolean fold schedules. Joint hiding for the full Fiat-Shamir transcript remains an
  open argument." and "The final message sends one combination of each block, and the row at
  the zero point opens the first pad of every lane. A data word alone in its block would rest
  on a single pad, so the words below the first data word in its block are mixed too."
- `papers/hinoki.txt` (the PDF writeup) is the same text as protocol.md (section 10 at
  l.448-468; "salt" appears at l.126, 450, 459 only). No extra ZK content.

### 1.4 Gaps declared open, as a list

1. Joint hiding of the full FS transcript with the compact mask (sampled rows at both levels,
   DEEP evaluations, binding evaluations, final message, earlier masked reductions) - OPEN
   even WITH salts.
2. A rank argument for BEEP's linear disclosures bounding the probability of bad mixer seeds
   and bad challenges - OPEN.
3. Pad reuse: the compact mixer reuses 2,048 pads over the whole message; the bridge-sum pads
   enter both the Pallas fingerprints and the fp64 terminal check - flagged as needing a joint
   argument.
4. BitZ section 7.3 instantiation and BEEP section 4.2 come without a ZK layer in the papers.
5. Composed soundness (round-by-round, RO-model end-to-end) - OPEN (not our question, but any
   reduction must not assume it).
Nothing in the current docs or code claims or proves anything about UNSALTED leaves.

---------------------------------------------------------------------------------------------

## 2. What the code does today (salts, masks, levels) - file:line

- Salt type: `Seed = [u8; 32]` (`src/pcs/commitment.rs:60-61`). Salt stream:
  `suite::salts(seed)` = keyed BLAKE2Xs, label `Hinoki/S1/row-salts` (`src/suite.rs:39-41`);
  row i reads 32 bytes at offset 32*i (`commitment.rs:148-150`, `759-775`).
- Leaf: `hash_salted_leaf(row, salt)` = BLAKE2s-256, personalization `HinokiA1`, input
  salt || row (`commitment.rs:446-458`, `607-611`). No position in the input.
- Both commitments are salted, each with its own fresh seed: `beep::commit` =
  `params.commit_salted(message, random_seed()?)` (`src/pcs/beep/mod.rs:432-434`); the
  intermediate (level-1) oracle is committed with the same function on the folded message
  `state.message` (`beep/mod.rs:908-911`). IMPORTANT: the level-1 message gets NO fresh pads;
  it is the 16x fold of the masked level-0 message, so its randomness is exactly what survives
  of the 2,048 pads. The final 256-word message is sent in the clear (`beep/mod.rs:899-905`).
- Opening: per level the prover sends opened rows, siblings, then one salt per queried row
  (`beep/mod.rs:945-959`); verifier recomputes leaves with `hash_salted_leaf` and checks the
  multiproof.
- Compact mask (`src/pcs/beep/compact_mask.rs`): `PAD_WORDS = 2048` (l.18).
  `mask` (l.84-98): message[0..2048] = fresh uniform pads (from `random_fields`, keyed
  BLAKE2Xs `Hinoki/S1/field-masks` under a fresh seed); message[2048..first_block] = 0;
  for every pos >= first_block: message[pos] = data(pos) + scale(pos) * message[pad(pos)]
  (data = 0 for the few words below `start` in the first occupied block).
  `visit` (l.47-82): per final lane (lane = pos mod final_lanes, final_lanes =
  2^(packed_log - final_log)), pads are chosen WITHOUT replacement within a lane from the pads
  with `pad % final_lanes != lane` (partial Fisher-Yates driven by 8-byte draws `% remaining`),
  scale is a nonzero 16-byte draw. Stream = unkeyed BLAKE2Xs of
  BLAKE2s(domain "Halo2 BEEP compact mixer v1", public mixer seed). The mixer seed is public
  (in the proof header) and is drawn by the prover (`prepare_message`, beep/mod.rs:219-222).
  `extend_weights` (l.100-114): verifier adds scale*weight at the pad anchor (char 2, so the
  pad contribution cancels in the inner product).
  So the masked message is  m = (p, 0, d + S p)  with S a public sparse 0/scale matrix: an
  affine image of the 2,048-dimensional pad space, shifted by the witness - exactly the
  non-uniformity the task warns about.
- Policy sanity checks (`beep/mod.rs:118-136`): rejects a profile unless
  `data_words.div_ceil(final_lanes) <= 2048 - ceil(2048/final_lanes)` and
  `view_count() <= PAD_WORDS`. `view_count` (l.143-163) counts disclosed field elements:
  2 binding samples + per fold (2*fold_samples + 2) + queries*(lanes - [final level]) +
  next-level binding samples, + the final message length. This is a pure DIMENSION COUNT
  ("mask budget covers the number of disclosed linear functions", doc comment l.79-80); it is
  not a rank check and proves nothing about independence.
- Recovery profile `beep-mask-pallas-compact:6-8~14-10` (orchard
  `crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs:45`), modelled in
  the test `smaller_compact_profile_counts_distinct_queries_and_mask_views`
  (`beep/mod.rs:1161-1199`, `Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10]))`):
  packed_log 15 (32,768 words), level 0: 16 lanes, rate 1/64, 131,072 rows, 37 queries;
  level 1: message 2,048 words, 8 lanes, rate 1/256, 65,536 rows, 28 queries; final message
  256 words; final_lanes = 128. `view_count() = 1136`:
  2 (binding) + [14+14+12+12 = 52] (4 folds, fold_samples 6,6,5,5) + 37*16 = 592 (rows)
  + 2 (level-1 binding) + 3*12 = 36 (3 folds, 5 samples each) + 28*7 = 196 (rows, one lane
  omitted) + 256 (final message) = 1,136 < 2,048 pads.
  **[inference]** so at most 1,136 of 2,048 pad dimensions are consumed by BEEP's field
  disclosures; >= 912 F-dimensions (>= 116,736 bits) of pad entropy remain jointly. Whether
  EVERY unopened row keeps >= 1 unexplained dimension given (view, witness) is exactly the
  unproven rank statement.
- Other profiles in the tree: `beep-mask-pallas-compact:6-8` (tests, gadgets),
  `...:4-7~12-11` (key-switch authorization / device profile,
  `crates/orchard/src/circuit/halo2/recovery/key_switch/authorization.rs:55`),
  `...:6-7`, `...:4-5` (tests), and `Policy::new(16,[6,7],18,4,33_427,None)` with
  view_count 1,496 (`beep/mod.rs:1150-1159`). A salt-removal claim must hold per profile, or
  be checked per key by a public test.
- Randomness source: `random_seed` (`beep/mod.rs:453-476`): OS RNG, or on a device
  `lowmem::device_seed` = keyed BLAKE2s over (draw index, device bytes) under a key derived
  from key digest, instance, advice and binary inputs (`src/lowmem/mod.rs:142-160`, commit
  `73dd5d5`). With a stuck device RNG all seeds (pads AND salts) become deterministic
  functions of the witness; in that degraded mode neither salted nor unsalted leaves have
  entropy beyond the witness. Not a difference between the two designs, but the entropy
  hypothesis of any unsalted theorem is "pads uniform and independent of the witness".

---------------------------------------------------------------------------------------------

## 3. Cost of salts (Recovery profile, exact)

Proof bytes:
- 37 + 28 = **65 salts x 32 bytes = 2,080 bytes** (`beep/mod.rs:1175-1177`: "The opening
  carries 1,134 fields, 18 nonces, one new root and 65 salts. The two trees need 15..=434 and
  12..=312 siblings."; `accepts_proof_len` adds `queries * size_of::<Seed>()` per level,
  l.175-183).
- Reported Recovery proof: 62,894 bytes (portable) / 63,054 (ARM64 asm) (protocol.md l.329-330).
  Salts are therefore ~3.3% of the proof. For comparison in the same opening: fields
  1,134 x 16 = 18,144 bytes (of which opened rows 37*16*16 = 9,472 and 28*7*16 = 3,136);
  siblings 27..746 x 32 bytes; nonces 18 x 8 = 144; root 32.
- Per opened row: +32 bytes on a 256-byte (level 0) or 112-byte (level 1) row.

Prover hashing **[inference, from payload sizes; BLAKE2s block = 64 bytes]**:
- Level 0 leaf payload 32 + 16*16 = 288 bytes -> 5 compressions; unsalted 256 bytes -> 4.
- Level 1 leaf payload 32 + 8*16 = 160 bytes -> 3 compressions; unsalted 128 bytes -> 2.
- Salt stream: 196,608 rows x 32 bytes = 6.29 MB of BLAKE2Xs = 196,608 compressions.
- Leaf-related compressions: salted 131,072*5 + 65,536*3 + 196,608 = 1,048,576;
  unsalted 131,072*4 + 65,536*2 = 655,360 (-37.5%). Parents (196,606 compressions) unchanged.
  Whole-tree hashing: 1,245,182 -> 851,966 compressions (-31.6%).
- Verifier: 65 leaf hashes each one compression shorter.
- Code/complexity: the low-memory prover regenerates salts per coset when re-encoding
  (`commitment.rs:643-668`); SIMD leaf batching is specialised to "salted" payloads
  (`hash_salted_leaves_batched`, `padded_leaf_bytes`, l.500-551; CHANGELOG #1060, #1078).
  Removing salts would change every pinned proof fixture
  (`src/proof/tests/*.proof|*.bin`, orchard `circuit_proof_test_case_ironwood_recovery.bin`),
  the known-answer vector at `commitment.rs:885-912`, and the wire format (piop.md l.494-500).

---------------------------------------------------------------------------------------------

## 4. Why salts were added - what history says

- Salts PREDATE the shallow boundary. The oldest reachable hinoki code (`c8d5839`,
  2026-12-12, `crates/halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`) already has
  `commit_salted`, `SALTED_LEAF_DOMAIN = "Halo2 BitZ salted codeword Merkle leaf v1"` (BLAKE3
  at the time) and "Each queried row carries a salt". No commit or PR text introducing salts
  is available; `git log -S salt` only finds later refactors (BLAKE3 -> BLAKE2b-288 `ed722a0`
  -> BLAKE2s-256 `8c68ae5`, one-block parents `d7dcc2a`, NEON/AVX2 batching `cba2de4`,
  `ea3888d`, low-memory recommit `3667070`).
- The only stated rationale is protocol.md l.337-338 (quoted above): BCS-style, "Salting
  randomizes the leaf hashes separately from the transcript masks" - i.e. it DECOUPLES leaf
  hiding from the (unproven) mask/rank argument. **[inference]** That decoupling is what would
  be lost: without salts, leaf hiding becomes an additional consumer of the same 2,048 pads
  whose sufficiency is the open problem.
- The salted commitment had a formal model: commit `5ec1825` (2026-12-22, "docs(halo2_proofs):
  bound salted BEEP commitments in the classical random oracle model": "Count seed and salt
  guesses across both trees and replay requested rows from the public field transcript. Keep
  joint correction failures explicit in the wide profile bound."). See section 5.

---------------------------------------------------------------------------------------------

## 5. The "fixed-challenge rank experiments" and the earlier Lean effort (W375)

- The phrase "Earlier fixed-challenge rank experiments exercised selected BEEP disclosures"
  exists only in protocol.md / the PDF (first seen in `docs/hinoki/Hinoki.md` at `29cc5aa`,
  2026-12-22, already in `cbc4edc`/`23c7b9d` 2026-12-12). **No Rust code for rank experiments
  exists** in the current tree (`grep -ri rank crates/hinoki/src` finds only the unrelated
  advice-selection `rank()` in `proof/prover.rs:52,146`, `lowmem/mod.rs:571`) nor in any
  reachable commit (checked trees `c8d5839`, `23c7b9d`, `cbc4edc`, `5ec1825`, `33d5639`,
  `3065edc`, `29cc5aa`). The experiments themselves predate the shallow history or were never
  committed. There is nothing to rerun.
- What DOES exist in history: a large Lean 4.36 (Std-only, no Mathlib) development,
  **142 files / 20,574 lines, `docs/hinoki/W375*.lean`**, by Roman Akhtariev, 25 commits
  2026-12-22 00:00 -> 16:09 (-0300), `5ec1825` .. `33d5639`. It lived on the side branches
  `roman/mac/codex/nu9-masked-products|nu9-masked-model|...`, is an ancestor of main, but the
  files were dropped at merges `8257187` / `edc6983` (2026-12-23) and are NOT in the current
  tree. I extracted the last version (tree `33d5639`) to
  `/tmp/claude-0/s/819529963963/scratchpad/history/w375/docs/hinoki/` (includes the old
  `PIOP.md`). "W375" = "one extra layer of masked binary products" (the
  `unstable-temporary-products` layer, PR #988) on a WIDE profile: 65,536-word message =
  2,048 pads + 63,488 data words, 256 final lanes x 256 blocks, two groups of four binary
  folds, final message 256 words. It is NOT the Recovery 32,768-word / 128-final-lane profile.
- Relevant pieces (all explicitly conditional; the header of `W375Joint.lean` says "It does
  not prove end-to-end zero knowledge for Hinoki"):
  * `W375Salted.lean` (447 lines) - **ideal salted leaves in the classical ROM**. Model:
    `Coins {salt : I -> S, label : I -> H, table : S -> R -> H}`; adaptive `Client` with
    `ask` (oracle query) and `reveal i` (open leaf i, returns salt and row); the observer is
    given ALL leaf hashes up front ("Give the observer even the entire vector of leaf
    hashes"); two commitments in one leaf domain, second rows may depend on all first labels
    (`Plan`). Main theorem `saltedBound`: real vs ideal (independent labels, oracle programmed
    only on reveal) differ by at most `n*(n-1+q)/|S|` ("With n leaves, q oracle queries and
    256-bit independent salts the error is at most n*(n-1+q)/2^256"). The proof never uses any
    property of the rows: the hiding comes ENTIRELY from the salt being unguessed
    (`guesses`, `oneSalt`, `resample`). Stated limits: "This model does not replace the keyed
    salt stream in Rust, handle quantum queries or identify the concrete digest with a random
    function."
    => This is the salted baseline that an unsalted theorem must replace: the analogue is
    "row i unpredictable given the view" instead of "salt i unguessed", i.e. Zook Lemma B.2
    (section 6). The file's game structure (Client/ask/reveal, swap/replay, counting with a
    common denominator) is directly reusable; `guesses` would collect guessed ROWS and the
    bound becomes q * max_i Pr[row_i = guess | view, witness] (+ row-collision terms because
    the leaf input has no position).
  * `W375Composition.lean` - two domain-separated ROs (seed-expansion streams + leaf oracle),
    theorem `authentication`, `commitments`, `wideCost`.
  * `W375Replay.lean` - connects the two-oracle commitment experiment to the adaptive field
    view (`replayBound`, `wideReplay`); "a conditional theorem about a protocol model, not a
    verified decoder for Rust's concrete proof bytes"; residual joint failures kept explicit.
  * `W375Joint.lean` (977 lines) - joint field-message simulation, `conditionalZK` is "a
    finite-distribution reduction"; root/authentication simulation and earlier reductions are
    "external obligations".
  * `W375Opening.lean`, `W375Coverage.lean`, `W375Paths.lean`, `W375Schedule.lean`,
    `W375Concrete.lean`, `W375Mixer*.lean`, `W375Obstruction.lean`, `W375Scan.lean`,
    `W375BatchRank.lean`, `W375LocalRank.lean`, `W375DirectRank.lean`, `W375LaterRank.lean`,
    `W375ReferenceLimit.lean`... - the "rank argument": freeze public challenges on one path;
    each disclosure is a linear row over (payload, pads); need ONE pad translation correcting
    all disclosures simultaneously (`Opening.checkExact`: exact finite criterion, exponential
    as specified); bounds over random mixers / scales / challenges. Recorded outcomes:
    `RandomMixer.fromScan` "gives a conditional bound of 2^-122. The full schedule still needs
    a proof of the moving and grouped span conditions outside the exclusions";
    `Concrete.concreteBound` "No small bound on their frequency is established here";
    `W375ReferenceLimit.lean`: the rank certificate at reference multiplier zero provably
    cannot cover all draws ("The 47 field equalities in the reference premise cannot cover the
    first-query coincidences"); `W375Coverage.lean`: "failure to supply these certificates
    does not imply a privacy failure".
  **Bottom line: the previous attempt did not close joint hiding even for the wide profile and
  with salts; it ended with conditional bounds and explicit residual hypotheses.** Its
  "rank" notion is rank of the disclosed linear forms restricted to the pad space - the same
  object needed for the unsalted question (unopened rows are more linear forms on the same
  pads).
- A fresh, empty Lean project exists untracked at `crates/hinoki/formal/` (lakefile requires
  mathlib `v4.37.1`, toolchain `leanprover/lean4:v4.37.1`, `HinokiZK/Basic.lean` =
  `import Mathlib`). The agent proxy rejected `cache.mathlib.org` (HTTP 403, seen in tool
  output while I worked), so the Mathlib cache may be unavailable; the W375 files are Std-only.

---------------------------------------------------------------------------------------------

## 6. Longfellow / Ligero / Zook on leaf hiding

- What the Hinoki docs say about Longfellow (protocol.md l.336-345): both "mask sumcheck
  messages with additive pads, commit to pads alongside the witness, and salt their Merkle
  leaves"; "Longfellow pads the Ligero rows and proves constraints on the padded transcript";
  Hinoki instead uses committed multiplication triples and batches into BitZ/BEEP. Links:
  Longfellow draft sections 4, 5, 6.5. Nothing more is said (no nonce size, no argument).
- **[memory, not in repo docs]** In the Longfellow draft's Ligero commitment each Merkle leaf
  is SHA-256 over a fresh random per-column nonce (32 bytes) followed by the column, and the
  opened columns' nonces are sent in the proof; in addition each Ligero row is extended with
  fresh random elements (as many as opened columns) and extra random blinding rows are
  committed, so that opened columns are uniform. I.e. Longfellow has BOTH per-row fresh
  randomness sized to the query count AND a per-leaf nonce. Verify against the draft before
  citing.
- **Zook Appendix B "Hiding Merkle commitments without salts"** (`papers/zook.txt`
  l.5124-5225; referenced from l.497 and l.4433-4437) is the direct precedent:
  * Lemma B.1 (residual entropy): rows f_i = Enc(v_i, r_i) with FRESH independent seeds
    r_i in R^{t+1} (one more seed coordinate than the number t of opened columns). Conditioned
    on the opened columns f_i[S], |S| <= t, and on one linear combination sum_i r_i c_i of the
    seeds (the folded seed), any unopened column (f_i(x))_i is uniform on a coset of
    N_c = {y : sum y_i c_i = 0}, so each value has probability <= |R|^-(K-1). Messages v_i are
    FIXED in the lemma (= conditioning on the witness).
  * Lemma B.2 (hiding): leaf digest h_x = H(x, f(x)) - POSITION INCLUDED. If
    Pr[f(x) = sigma | z] <= 2^-kappa for every unopened x, every sigma and every value of the
    view z, then (z, real digests) vs (z, uniform strings) differ by at most T * 2^-kappa for
    a T-query adversary. Root and paths are functions of leaf digests, so the commitment and
    openings are simulatable "provided that z contains the opened symbols f[S]".
  * Application: "By Lemma B.2 with kappa = log2|F|, the commitment to each f_i is hiding
    without salts"; cost: one more coordinate in every folded seed instead of one salt per
    opened leaf.
  Differences that matter for Hinoki **[inference]**:
  (a) Zook has per-row fresh seeds with a counted budget t+1 and an exact bijection argument;
      Hinoki has 2,048 pads shared through a public mixer, so B.1 does not apply verbatim -
      the hypothesis "Pr[row_x = sigma | view, witness] <= 2^-kappa for every unopened x" must
      be established by a rank argument on the compact-mask geometry (the open item of
      section 1.4), now additionally for all 131,072 + 65,536 - 65 unopened rows.
  (b) z must include EVERYTHING else the verifier sees that depends on the pads (all masked
      reductions before BEEP reuse committed pad words; DEEP/binding evaluations; fold
      messages; final message), not just opened columns and one folded seed.
  (c) Hinoki's level-1 oracle has no fresh randomness of its own; BEEP (unlike Zook) has no
      ZK layer.
  (d) Hinoki's leaf hash has no position; B.2 as stated needs H(x, .) or an extra argument
      that distinct unopened rows collide with negligible probability / that equalities are
      simulatable.
  (e) BCS16 (`papers/bcs.txt`) contains no occurrence of the word "salt" in the text dump
      (grep count 0); look for its ZK-by-leaf-randomization construction under other wording.

---------------------------------------------------------------------------------------------

## 7. Reusable harnesses for computing disclosure ranks

Nothing computes ranks today. Building blocks that exist:
- `compact_mask::Layout::{visit, mask, extend_weights}` (`src/pcs/beep/compact_mask.rs`):
  `visit(seed, |pos, pad, scale| ..)` enumerates the public mixer matrix S exactly as the
  prover/verifier do; tests there show how to instantiate a `Layout` directly. This gives the
  pad -> message linear map  p |-> (p, 0, S p).
- Row functionals: `Code::evaluate_rows(message, positions)` (`src/pcs/commitment.rs:204-..`)
  and `NovelBasis::at(log, F::from_bits(position))` give, for row x and lane l, the weight
  vector over the lane's coefficients (row symbol = sum_j w_j(x) * m[lanes*j + l]). Composing
  with S gives each row symbol as an explicit linear form on the 2,048 pads (plus a
  witness-dependent constant).
- Disclosed-view functionals: `Policy::binding_weights` / `interleaved_evaluation_weights`
  (`beep/mod.rs:264-271`, `517-..`), `batch_interleaved`, `batch_weights`, `bind_low`, and the
  single driver `prove_or_verify` (`beep/mod.rs:769-1005`), which is written generically over
  `Wire::Prove|Verify` and already tracks a `weights` vector through folds and batches - an
  instrumented copy (test-only) can record every disclosed field element as a linear form on
  the initial message.
- `Policy::new`, `Policy::view_count`, `Policy::security(..).{queries, fold_samples,
  binding_samples}` give the exact disclosure schedule per profile (test
  `smaller_compact_profile_counts_distinct_queries_and_mask_views`, `beep/mod.rs:1161`).
- Deterministic runs: `with_fixed_randomness(key, || ..)` (`beep/mod.rs:446-451`, only under
  `cfg(all(test, feature = "device-key"))`) makes every seed a keyed-BLAKE3 function of a
  counter, so two provers/transcripts can be compared byte for byte.
- A test-only UNSALTED commitment already exists: `Code::commit` + `hash_leaf` with
  personalization `HinokiL1` and `RowSource::Encoded` (`commitment.rs:92-117`, `455-463`,
  `602-605`; used by `encoding_and_multiproofs` and
  `salted_streaming_matches_materialized_rows_and_leaves`, l.1026, 1076). It stores the full
  codeword, handy for experiments.
- End-to-end: `src/proof/tests/mod.rs::compact_beep_round_trips_and_binds_the_mixer_seed`
  (l.627-666) proves and verifies a tiny circuit under `beep-mask-pallas-compact:6-7`;
  `binary_circuit.rs` uses `word_profile("beep-mask-pallas-compact:6-8", Some(16))`.
- Binary field arithmetic `src/binary_field.rs` (`F`, `dot`) for Gaussian elimination over
  F_2^128; a 2,048-column elimination with ~1,136 view rows plus 16 (or 8) candidate row forms
  per unopened leaf is cheap, but 196,608 leaves x 16 forms needs the reduced view basis
  computed once and each leaf form reduced against it (about 2M reductions of length 2,048).
- NOT reusable: the W375 Lean "rank" files model the wide 65,536-word profile and an
  idealised field experiment; they are specifications/criteria, not executable checks of the
  Rust profile (their own headers say so).

Rule reminder: do not modify repo sources; any harness should live in the scratchpad or be a
throwaway copy.

---------------------------------------------------------------------------------------------

## 8. Assessment for the salt-removal question (my reading; hypotheses flagged)

- Status quo is "ZK open even with salts". So the honest deliverable is a REDUCTION:
  unsalted-ZK <= salted-ZK (ideal-leaf game as in W375Salted) + T * 2^-kappa + collision
  terms, where kappa = min over unopened rows x (both trees) of the min-entropy of row x given
  (entire view, witness), in the ROM (Zook Lemma B.2 shape). kappa is a linear-algebra
  quantity: 128 * [row forms of x not contained in span(view forms) over the pad space] when
  pads are uniform; kappa = 0 for a row whose 16 (resp. 8) pad-forms all lie in the view span.
- A row with all forms in the view span is harmless only if its witness-dependent constant is
  also determined by the view (then it is simulatable); otherwise it is the dangerous case
  (hash = deterministic function of (view, witness): offline witness-guess test). The current
  code has no check excluding this; `view_count() <= 2048` is only a count.
- Structural facts that make kappa > 0 plausible but unproven **[inference]**: every lane
  polynomial of the level-0 code has its 128 lowest coefficients equal to raw pads
  (positions 0..2047 = 128 blocks of 16 lanes), views total 1,136 < 2,048. Known structural
  loss at level 1: the fold of each level-1 row with the public fold weights is computable
  from the final message, so a level-1 row has at most 7 (not 8) free symbols; and the final
  message + pins + level-1 rows all draw on the SAME surviving pad combinations.
- Things the salted design gives for free and an unsalted design must argue: (1) per-row
  unpredictability from pads only; (2) position/tree binding of leaf hashes (no index in the
  payload today); (3) independence from every other pad consumer (pre-BEEP masked
  reductions); (4) per-profile validity (small device profiles too); (5) degraded-RNG mode.
- If the rank condition cannot be proved for all mixer seeds/challenges, a cheap protocol
  tweak in the spirit of Zook App. B is available: add dedicated fresh randomness to each
  committed lane polynomial sized to (#disclosures touching it + 1) and hash (position, row);
  or keep one short salt. Removing salts saves only 2,080 bytes (3.3%) of the Recovery proof
  and ~31% of tree-hash compressions for the prover.
