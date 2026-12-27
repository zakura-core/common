# hyb-thm: the hybrid (level-0 unsalted, level-1 salted): protocol, two-tier theorem, relative form

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` (N = 2^15, level-0 tree 16 lanes /
2^17 rows / 37 opened, level-1 tree 8 lanes / 2^16 rows / 28 opened), 2,048 pad words (the code) and
2,560 (constant changed), single proof, honest prover, stock prover path. Read in full for this note:
`target100.md`, `t100-lvl0.md`, `src/pcs/commitment.rs`, `src/pcs/beep/mod.rs`, `src/transcript/mod.rs`;
in part: `docs/zk-unsalted.md` sections 2-4, `t100-indep.md` sections 1-4 and 7, `k0.md` section 1,
`src/pcs/mod.rs`, `src/proof/mod.rs`, `src/proof/prover.rs`, `src/suite.rs`, `HinokiZK/Main.lean` (statement
of `unsalted_leaf_hiding_position_bound`), `HinokiZK/LeafHiding.lean` (statement of `leafHiding_abs`).
No Rust source, doc, Lean file or model was changed; nothing was committed. The diff of section 2 exists
only in this note and in the scratch directory, where it was compiled and run against verbatim copies of
the sources.

Scratch directory: `/tmp/claude-0/s/819529963963/scratchpad/hyb/thm/` (files in section 10).

Status words: PROVED (complete argument in this note, from the stated model and the cited lemmas),
PROVED-MOD (complete except for named hypotheses or inherited results), LEAN (an existing machine-checked
statement of the repository is used as it stands), INHERITED (taken from an earlier note, not re-derived
here), RUN (executed in the scratch harness), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

1. **The hybrid is a result in relative form, with no dependence on A4.** Theorem REL (section 6): in the
   ideal-hash model (M) there is an efficient conversion `Conv`, which uses no secret, such that for every
   distinguisher that knows the witness,

       | Pr[D(honest hybrid proof) = 1 and not E_0] - Pr[D(Conv(honest salted proof)) = 1 and not E_0] |  <=  Delta_rel,

   where E_0 = "some unopened level-0 row has fewer than 2 free field elements" is a function of public
   data with Pr[E_0] <= 2^-114.13 + eps_coll, and Delta_rel is a sum of hash terms each of the form
   (query count) x (at most 2^17.6 + n_fin) / 2^256 plus the constant 2^-225.0. Consequently, if the salted
   protocol is zero knowledge with simulator S_s, then Conv o S_s simulates the hybrid, with error
   eps_s + Delta_rel outside E_0. "The hybrid proof shows nothing that the salted proof does not show."
   Status: PROVED-MOD (M), A2, A3-read, and the inherited results behind Theorem L0+. A4 is not used.
2. **The absolute two-tier theorem (Theorem HYB, section 5) is PROVED-MOD the same things plus A4.**
   Tier 1: Pr[E_0] <= 2^-114.13 + eps_coll (2,048 pads; 2^-114.27 from 2,560 on). Tier 2: outside E_0,
   eps_int + eps_prg + eps_fs + eps_salt1 + eps_leaf0, with
   eps_salt1 = ((Q_A + 28) 65,508 + C(65,508, 2)) / 2^256 (the BCS term of the 28 kept salts) and
   eps_leaf0 = (Q_B + 37) / 2^256 (position-bound level-0 leaf hash). A4 is exactly the hypothesis the
   salted protocol needs as well; it is the only OPEN item of the absolute form.
3. **The level-1 view enters the level-0 argument in exactly one place that needs care, and it is
   handled by the order of the hops** (section 4.4). Theorem L0+ is about the full linear view: its view
   rows contain the 224 lanes of the 28 opened level-1 rows, the 2 level-1 pins, the 30 DEEP rows of folds
   4-6 and the 256 final words (verified against `k0.md` section 1 and `t100-lvl0.md`, section 4.1 below).
   The level-1 *digests* are not linear; a hidden salted level-1 digest H_A(salt, row) depends on the
   pads, so the level-0 hop must not condition on it. Replacing the hidden level-1 digests by uniform
   values first (salted hop) removes the dependence. The salted hop uses no property of the level-1 rows
   at all (Lemma S): a level-1 row with one free element, with none (class B), or an alias row costs
   nothing once it is salted.
4. **The hybrid's simulator needs no row classification.** Outside E_0 no unopened level-0 row is class S
   (each has d_x >= 2), so every hidden digest of both trees is drawn uniformly. n_S = 0.
5. **Minimal change** (section 2): 126 insertions, 47 deletions in three files; applied to a scratch copy
   it compiles, the copied unit tests pass (39 passed, 1 ignored), honest proofs verify, sampled
   corruptions are rejected, and the fixed part of the opening goes from 20,400 to 19,216 bytes
   (-1,184 = 37 x 32). The verifier and the proof-length check must change; the level-0 leaf hash must
   have its own domain and should bind the position; the frame flag (hence key digest and every
   transcript) should change.
6. **What blocks an unconditional absolute claim**: A4 (OPEN, same as with salts). What the result still
   rests on, without being blocked: the inherited results and the single review behind Theorem L0+; the
   idealisation (M); the row model never having been compared with the executing prover; float sums in
   the matching tail p_14. With the position-free leaf hash the pair clause is needed in addition
   (section 7; a bound of the same size, 2^-114.13, follows from the proof of L0+ applied to row
   differences, derived here and independently by the parallel pair task, not reviewed).

---------------------------------------------------------------------------------------------------
## 1. The salts in the code today (READ)

Line numbers: `pcs/commitment.rs` = C, `pcs/beep/mod.rs` = B, `pcs/mod.rs` = P, `suite.rs` = S.

| step | level-0 tree | level-1 tree |
|---|---|---|
| seed drawn | P l.267 `beep::commit(policy.initial_params(), &message)` -> B l.432-434 `random_seed()` (B l.453-476: OS generator, or the device generator through `lowmem::device_seed`) | B l.910 `commit(new_params, &state.message)` inside `prove_or_verify`, same function |
| salts | keyed BLAKE2Xs `suite::salts(seed)`, label "Hinoki/S1/row-salts" (S l.39-41); the salt of row i is stream bytes [32 i, 32 i + 32) (C l.148-150 at commit, l.663-666 in the low-memory path, l.759-775 at opening) | same |
| leaf | BLAKE2s-256, personalisation `HinokiA1`, of salt (32 bytes) then the row, 16 bytes per lane (C l.452, 607-622; batched C l.516-553). 288 bytes at level 0, 160 at level 1. No position, level or length | same |
| node | BLAKE2s-256, personalisation `HinokiN1`, of left then right (C l.451, 591-600) | same |
| on the wire | per level, in this order: opened rows, multiproof siblings, then the salts of the opened rows in sorted position order, 32 bytes each (B l.947-955) | same; one lane of each opened row is omitted and reconstructed (B l.634-675) |
| transcript | the salts are absorbed after the siblings (`framed_bytes`, B l.677-687). For level 0 the next finalisation is the grind of B l.982. For level 1 nothing is squeezed after them | |
| verifier | recomputes the leaf from row and salt (B l.956-960), then `commitment::verify` (B l.961) | same |
| length check | `accepts_proof_len` adds `queries * 32` per level (B l.183) | |

Both trees go through the single function `Code::commit_salted` (C l.121) and its low-memory twin
`commit_salted_roots` (C l.178). The device prover path was not read beyond the fact that it reaches the
commitment through `beep::commit` and `random_seed`.

Numbers for the stand-in (B l.1175-1179, RUN): 1,134 field elements, 18 nonces, one level-1 root,
65 salts: fixed part 18,144 + 144 + 32 + 2,080 = 20,400 bytes, plus 27..746 siblings of 32 bytes.

---------------------------------------------------------------------------------------------------
## 2. The hybrid protocol P_h and the minimal change

### 2.1 Specification

P_h is the present protocol with these changes and no others.

(H1) **Level-0 tree.** No salt seed is drawn. The leaf of row i with lane values v_0..v_15 is

    leaf_0(i, v) = BLAKE2s-256[personalisation "HinokiB1"]( tag(i) || bytes(v) ),
    tag(i) = i as u64 little-endian, followed by 24 zero bytes (32 bytes).

    The encoding (i, v) -> tag(i) || bytes(v) is injective (fixed lengths). Input length 288 bytes, five
    compression calls, as today. Nodes as today.
(H2) **Level-1 tree.** Unchanged: seed from `random_seed()`, salt stream, leaf `HinokiA1`(salt || row).
(H3) **Wire.** The level-0 part of the opening is: opened rows, siblings. No salts. The level-1 part is
    unchanged: opened rows (one lane omitted), siblings, 28 salts.
(H4) **Transcript.** Nothing is absorbed in place of the level-0 salts. Every other absorption and every
    squeeze and grind is as today. (The level-1 salts are still absorbed; nothing is derived from the
    transcript after them.)
(H5) **Verifier.** Level 0: leaf_0(position, row) for each opened row, then the multiproof check.
    Level 1: as today.
(H6) **Frame.** Bit 5 of the first frame byte is set (0xcf -> 0xef for the stand-in). The frame is
    absorbed into the key digest (B l.243-250) and into every transcript (B l.254, P l.336,
    `proof/mod.rs` l.216), so keys, challenges and proofs of the two protocols are disjoint.

### 2.2 What must change and what need not

| item | must it change | why |
|---|---|---|
| prover commit of the level-0 tree | yes | (H1) |
| verifier | yes | it must not read level-0 salts and must hash the level-0 leaves by (H1). `prove_or_verify` is one function for both sides, so one edit covers both |
| `accepts_proof_len` | yes | 37 x 32 bytes fewer; otherwise every honest proof is rejected by the length check in `proof/proof_encoding.rs` l.56 |
| level-0 leaf domain | yes, as a matter of the model | the theorems treat the level-0 leaf oracle H_B as independent of the salted leaf oracle H_A. A separate personalisation gives that in (M). (Formally the inputs also differ in length, 288 against 160 bytes, but the relative theorem compares with the salted protocol, whose level-0 leaves are 288-byte `HinokiA1` inputs; a separate personalisation keeps those apart as well.) |
| position in the level-0 leaf | needed for the position-bound form of tier 2 (2^-256 per query, no pair clause) | Lemma L5p / Lean `unsalted_leaf_hiding_position_bound` needs an encoding injective in (leaf, row). Without it: section 7 |
| frame flag, key digest | not needed by any theorem of this note; recommended | the frame is what binds the profile into key and transcripts. Without the flag a salted-protocol key and a hybrid key have the same digest although their proofs are not interchangeable. With the flag: the pinned frames (B l.1165-1166), the pinned key digests (`proof/tests/binary_circuit.rs` l.324, l.1554) and stored proof fixtures (`words.proof`, the Orchard fixtures) must be regenerated |
| transcript domains, node hash, level-1 tree, mixer, PAD_WORDS | no | |
| soundness argument | not examined here | remark only: binding of a Merkle leaf does not use the salt; the position tag is redundant for binding because the authentication path already fixes the index |

### 2.3 Cost

* Proof: -1,184 bytes exactly (37 x 32). Stand-in opening: fixed part 20,400 -> 19,216 bytes; total
  range 21,264..44,272 -> 20,080..43,088 bytes (27..746 siblings). RUN: six salted proofs 42,448..43,056
  bytes with 689..708 siblings; six hybrid proofs 41,040..41,552 bytes with 682..698 siblings (sibling
  counts depend on the positions; the fixed parts are exactly 20,400 and 19,216).
* Hashing: unchanged number of compressions (level-0 leaf input 288 bytes in both). The prover no longer
  generates 2^17 x 32 bytes = 4 MiB of salt stream and draws one seed fewer. (A position-free leaf would
  be 256 bytes, four compressions; an 8-byte index prefix 264 bytes, five; putting the index into the
  BLAKE2s salt parameter would give four compressions and position binding but needs a change of the
  batched hashers, which take only a personalisation.)
* The count of seed draws changes by one. On the device path the seeds are derived from a draw counter
  (`lowmem::device_seed`), so all later seeds of a proof change; this is harmless and visible only to the
  byte-for-byte prover comparison tests, which change on both sides.

### 2.4 The diff (NOT APPLIED to the repository)

Produced by `mkpatch.py` on verbatim copies; `git apply --check` accepts it at the repository root
(RUN, check only). Full text in section 11 of this note and in `hyb/thm/hybrid.clean.diff`.
Summary of the hunks:

* `commitment.rs`: `commit_salted` and `commit_salted_roots` take `Option<Seed>`; `RowSource::Salted.seed`
  becomes `Option<Seed>`; new `BOUND_LEAF_PERSONAL = b"HinokiB1"`, `position_tag`, `fill_leaf_tags`
  (salt stream, or position tags when there is no seed), `hash_bound_leaf`, `hash_tagged_leaf`;
  `hash_salted_leaves` and its batched form take a flag that selects the personalisation; `Oracle::salts`
  is unreachable for a tree without seed; the batch test also checks the tagged leaves.
* `beep/mod.rs`: `commit(params, message, salted)`; the level-1 commit passes `true`; in
  `prove_or_verify` level 0 hashes `hash_bound_leaf(row, position)` and neither sends nor reads nor
  absorbs salts; `accepts_proof_len` counts salts for levels above 0 only; frame flag `0b1110_0000`;
  the two pinned frames and the size model of the test (28 salts) updated.
* `pcs/mod.rs`: the initial commit passes `false`.

RUN (`hyb/thm/harness`, a copy of the mechanism of `formal/experiments/rank/build.rs`, sources taken from
the patched copy): `cargo test` 39 passed, 0 failed, 1 ignored (the timing harness), among them
`smaller_compact_profile_counts_distinct_queries_and_mask_views` with the new size model and frames,
`salted_leaf_batches_match_individual_hashes` with the tagged leaves, and
`salted_streaming_matches_materialized_rows_and_leaves`; the prove/verify program: 6 honest hybrid proofs
of the stand-in verify, `accepts_proof_len` accepts them, 258 or 259 single-bit corruptions spread over
each proof are all rejected, truncation and extension by 32 bytes are rejected; the same with the
low-memory commit path forced (`commit_salted_roots`), 2 proofs. The unpatched copy gives the salted
sizes above. Not run: the full crate test suite (pinned key digests and proof fixtures would fail until
regenerated, section 2.2), the device prover, any other crate.

---------------------------------------------------------------------------------------------------
## 3. Model, hypotheses, definitions

### 3.1 Model (M_h)

Independent uniformly random functions (this is (M) of `t100-indep.md` section 2 with the leaf oracle
split in two):

* H : {0,1}* -> {0,1}^256: BLAKE2s under `HinokiS1`: transcript finalisations, mixer digest, work hash.
* X : {0,1}^256 -> streams: the unkeyed expander. A squeeze returns X(H(P)), P the absorbed string.
* X_k: for every 256-bit key and label an independent uniform stream (pads, binary masks, BitZ pads,
  level-1 salts).
* H_A: salted leaf hash (`HinokiA1`); H_B: level-0 leaf hash of P_h (`HinokiB1`); H_N: node hash.

A distinguisher D knows (statement, witness), may query before and after it receives the proof, and
makes at most Q_T queries to H, Q_X to X and the X_k together, Q_A, Q_B, Q_N to the others.

### 3.2 Hypotheses

* **(A2)** the secret seeds (pads, binary masks, BitZ pads, level-1 salts; n_seed of them, a small
  constant: one per `random_seed` call other than the mixer seed) and the mixer seed are uniform,
  mutually independent, independent of the witness and the oracles, fresh for the proof.
* **(A3-read)** the code facts of `t100-indep.md` section 1 and of document section 2.1, in particular:
  only binding and the BEEP opening read the masked message (INHERITED, not re-read); every field-valued
  BEEP disclosure is F-linear in the message; every transcript absorbs R_0 before its first squeeze, at
  an offset that depends only on the label and the public statement (READ here: `bind_policy` B l.252-257
  absorbs R_0 first; `Opening::exchange` P l.330-333 absorbs the 32-byte context, then R_0;
  `proof/mod.rs` l.204-219 absorbs domain, key digest, shape and the public instance, then R_0); the only
  BEEP abort is x_0 = 0.
  New code fact for P_h (READ on the patched copy): the transcript of P_h has the same sequence of
  finalisations as today's; between the level-0 position draws and the next grind the opened rows and
  at least 15 siblings are absorbed, so Lemma DI of `t100-indep.md` (the hash inputs of one honest proof
  are pairwise distinct strings) holds for P_h with the same proof, and with it Proposition IND.
* **(A4)** clear-view zero knowledge, used by Theorem HYB only. Exact statement in section 5.3.
* **Inherited results** behind Theorem L0+ (section 4.1): as listed in `target100.md` 1.1 and
  `t100-lvl0.md` section 0 item 2.

### 3.3 Definitions

Clear view z, interactive distribution D_int(x, w), public datum omega, linear model, excess d_x: as in
document sections 2.4-2.6. D_int hashes no rows and contains no digest and no salt, so **D_int is one and
the same distribution for the salted protocol, the unsalted protocol and P_h** (document 2.4).
V = V(omega) is the matrix of all clear BEEP values: 1,164 rows = the 1,150 rows "nc" of `k0.md` section 1
and the 14 fold-coefficient rows.

    E_0(omega)  :=  some unopened level-0 row x has d_x <= 1.

E_0 contains "some unopened level-0 row is class S or class B" (those have d_x = 0). It is a function of
omega alone and is computable from a proof in polynomial time (replay the verifier, then 131,035 rank
computations). Level-1 rows do not occur in E_0.

    eps_bad0 := sup over (statement, witness) of Pr_I[E_0],   I the product experiment of Proposition IND.

**Abort.** As in the document, all experiments are conditioned on the prover not aborting (x_0 != 0;
the caller's retry). The abort has probability 2^-128 per attempt and, by Proposition IND, is independent
of the witness; a statement proved for experiments that output a fixed symbol on abort transfers to the
conditioned experiments with the factor 1/(1 - 2^-128). This factor is not written below.

---------------------------------------------------------------------------------------------------
## 4. The lemmas

### 4.1 Tier 1: Theorem L0+ is about the full view (verification)

Checked in `t100-lvl0.md` and `k0.md` section 1:

* d_x in Theorem L0+ is "rank[VG; R_x G] - rank(VG) at the ACTUAL public datum" (`t100-lvl0.md` l.4-5),
  with a := rank(VG) and a'_x := rank((V + lanes x)G), V = nc + coef (its section 4 and 6.2).
* nc (1,150 rows = 2 + 74 + 592 + 2 + 224 + 256, `k0.md` l.90-101) contains: 2 header pins, 74 DEEP rows
  of all seven folds (44 of folds 0-3 and 30 of the level-1 folds 4-6), the 592 lanes of the 37 opened
  level-0 rows, **the 2 level-1 pins, the 224 lanes of the 28 opened level-1 rows (8-lane form; the wire
  omits one lane per row, which is in the span of the others and the final words for every challenge
  value), and the 256 final words**. With the 14 coefficient rows this is the document's count 1,164 =
  `view_count` + 28. The pre-BEEP messages are functions of the data and the challenges (A3).
* The level-1 positions enter its proof explicitly: "the 65 positional block slices" of (B7)
  (`t100-lvl0.md` 5.1) are 37 + 28, and the statement holds "for every position set" (no H-pos), hence
  for every Q1.

So conditioning on the level-1 openings and the final words is already inside d_x, and

**Theorem L0+ (INHERITED; `t100-lvl0.md` sections 3-7; one adversarial review, arithmetic recomputed
there and again in `hybnum.log`).** Under D_int, H-ind:
Pr[E_0] <= c_P/(2^128 - 1) + (1 + 2^-37)(p_14 + second-order terms) <= 2^-114.131 at 2,048 pads,
<= 2^-114.276 at 2,560 pads.

**Proposition T1 (tier 1 of the hybrid; PROVED-MOD (M_h), A2, A3-read, the inherited results).**
Pr_real(P_h)[E_0] <= eps_bad0 + eps_coll <= 2^-114.13 + 2^-217.
Proof. Proposition IND (`t100-indep.md` sections 3-5) derives D_int, H-ind and H-pos for the honest
prover up to statistical distance eps_coll <= (E[C(n_fin, 2)] + 3)/2^256. Its ingredients are Lemma LS,
Lemma U and Lemma DI; only Lemma DI looks at the transcript schedule, and it holds for P_h (3.2). The
leaf and node oracles do not occur in omega. So the law of omega under P_h is within eps_coll of its law
in I, where Theorem L0+ applies. QED

What does not occur in tier 1 of the hybrid: E_GP°, the alias floor (Proposition FL), (K_x), the 662-pad
matching, H-pos, Theorem GP7/GP6'. All of these concern level-1 rows only.

### 4.2 Lemma S (salted leaves; PROVED from LEAN `LeafHiding.leafHiding_abs`)

Let Y = (y_1..y_n) be any random rows, z' any random variable, s_1..s_n i.i.d. uniform on {0,1}^256 and
independent of (z', Y), and H_A a random function independent of (z', Y, s). Let O be a set of "opened"
indices, J := [n] \ O. Let A be an algorithm that receives z', the salts (s_j)_{j in O}, one digest per
index, has oracle access to H_A, and makes at most q queries to it besides evaluating the |O| opened
leaves. z' may contain everything else, **including all rows Y and the witness**. Then

    | Pr[A(z', s_O, (H_A(s_j, y_j))_{j in J}, ..) = 1] - Pr[A(z', s_O, (u_j)_{j in J}, ..) = 1] |
        <=  (q + |O|) |J| / 2^256  +  C(|J|, 2) / 2^256,        u_j independent uniform digests.

Proof. Apply Lemma L5 (document 4.2; LEAN `leafHiding_abs`, whose row type and view type are arbitrary)
with hidden "rows" X_j := (s_j, y_j) for j in J, view (z', s_O), simulable leaves rec_j := (s_j, y_j) for
j in O (a function of the view, since z' contains Y). Guessing bound: for every value of the view and
every sigma = (sigma_s, sigma_y), Pr[X_j = sigma | view] <= Pr[s_j = sigma_s | view] = 2^-256, because s_j
is independent of the view. So eps_j = 2^-256 for each of the |J| hidden leaves, and L5 gives
(q + |O|) |J| 2^-256 + delta_coll, delta_coll = Pr[the X_j, j in J, are not pairwise distinct]
<= Pr[two hidden salts coincide] <= C(|J|, 2)/2^256. Randomised A: average over its coins. QED

Consequences.
* No hypothesis on the rows is used. A hidden level-1 row may be known to the distinguisher entirely
  (class S or B, an alias row with d = 1, d = 0): the bound is the same. **This is the proof that the
  level-1 floor of Proposition FL, the event E_GP° and every other level-1 rank statement are irrelevant
  to the hybrid.**
* Numbers, level 1: |J| = 65,508, |O| = 28: per query 65,508/2^256 = 2^-240.0006; constant
  C(65,508, 2)/2^256 = 2^-225.001 (plus 28 x 65,508/2^256 = 2^-235.19).
* The factor |J| is the usual one for a salted leaf hash without position: one query (sigma_s, sigma_y) can
  match any leaf whose row is sigma_y. The constant is the chance of two equal 256-bit salts.

**Inner nodes and authentication paths.** Inner nodes, the root and the sibling digests are functions of
the leaf digests and H_N (Lemma L6 of the document), computed by the same procedure in both experiments
of Lemma S. So once the hidden leaf digests are uniform there is **no further term** for inner nodes,
provided the simulator builds the whole tree from 2^16 (resp. 2^17) uniform leaf digests, which is
efficient. Only a *lazy* simulator, which draws the at most 312 + 434 sibling digests directly, pays for
it:

**Lemma N (lazy siblings; PROVED).** Let a binary tree have uniform independent digests at the leaves of
a set T of pairwise disjoint complete subtrees with N_T inner nodes in all, and let r_v, v in T, be the
subtree roots computed with H_N. For an algorithm with Q_N queries to H_N that sees (r_v) and nothing
else that depends on the digests inside the subtrees: replacing (r_v) by independent uniform digests
changes its output distribution by at most Q_N N_T / 2^256 + C(|T|, 2)/2^256.
Proof. Order the inner nodes of the subtrees. As long as no query equals the input (left digest, right
digest) of an inner node of a subtree, the digests below are uniform given the view, each query equals a
given node's input with probability at most 2^-256, and the roots are values of H_N at unqueried points,
hence uniform and independent unless two root inputs coincide (the children pairs of two roots are
equal with probability at most 2^-256 per pair). QED
Every sibling of a multiproof is the root of a subtree without opened leaf (otherwise it would lie on a
path). With N_T < 2^17 + 2^16: at most Q_N 2^17.6 / 2^256. Theorem HYB uses the full-tree simulator and
does not need Lemma N.

### 4.3 Lemma B (unsalted, position-bound level-0 leaves; LEAN for one public datum)

Fix a public datum omega not in E_0 and the data vector. Pads r uniform on F^2048, message G r + iota(data),
linear view V m, hidden level-0 rows R_x m for the 131,035 unopened x. Let A be an algorithm that
receives the data, the view values and one digest per hidden level-0 leaf, has oracle access to H_B and
makes at most q queries to it (the 37 opened leaves included). Then

    | Pr[A(.., (H_B(tag(x) || R_x m))_x) = 1] - Pr[A(.., (u_x)_x) = 1] |  <=  q |F|^-2  =  q / 2^256.

Proof. This is Lean `HinokiZK.Main.unsalted_leaf_hiding_position_bound` with JH := the unopened level-0
leaves, K0 := F^16, enc(x, v) := tag(x) || bytes(v) (injective), d := 2, hypothesis `hd`: d_x >= 2 for
every x in JH, which is the definition of omega not in E_0. The statement is
|#real - #ideal| |F|^d <= q #coins. QED

Remarks. (1) Only level-0 leaves are in the model, with one row space F^16. The paper step of Theorem 2T
"take F^16 and pad level-1 rows with zeros" is not needed for the hybrid. (2) The opened level-1 rows are
rows of V, not leaves of the model. (3) No class-S leaf: n_S = 0. (4) Everything else A uses must be
independent of r given (omega, data, V m); see 4.4.

### 4.4 Where the level-1 view meets the level-0 argument

| level-1 object in the proof | how it enters the level-0 argument | treatment |
|---|---|---|
| 28 opened rows, 2 pins, DEEP values of folds 4-6, 256 final words | linear functionals of m | rows of V; inside d_x and inside Theorem L0+ (4.1) |
| level-1 positions Q1 and level-1 challenge points | part of omega | Theorem L0+ holds for every position set; the points are among the challenges of H-ind |
| 28 opened salts | uniform strings | after the PRG hop independent of r (a separate seed, A2); given to the reduction as part of its view |
| hidden level-1 leaf digests H_A(s_y, X_{1,y}), the level-1 inner nodes, root R_1, siblings | functions of the pads through the rows X_{1,y} | **this is the interaction.** The level-0 hop (Lemma B) conditions on the linear view only; its reduction may use only randomness independent of r. With the true digests in its input that fails: for a fixed table of H_A the value H_A(s_y, X_{1,y}) carries information on X_{1,y}, hence on r. Remedy: do the salted hop (Lemma S) first. Afterwards the hidden level-1 digests are uniform values independent of r, and R_1, the inner nodes and the siblings are functions of those, the opened rows, the opened salts and H_N |
| R_1 inside the transcript | changes the hash inputs after its absorption | challenge answers are fresh in D_int whatever the inputs are (Proposition IND); the programming points are recomputed by the common procedure Pi_h |
| a level-1 row with d = 1 or d = 0 | none for level-0 rows: E_0 does not mention level-1 rows, and Theorem L0+ gives d_x >= 2 for all level-0 rows whatever the level-1 rows are | Lemma S |

(The order "salted hop, then level-0 hop" can be replaced by one application of Lemma L5 to the union of
both leaf families with the guessing bounds 2^-256 and |F|^-2, conditioning on the clear view only. The
bound is the same. A parallel task is adding a Lean file `HinokiZK/Hybrid.lean` with statements of that
joint form; it is untracked, it is not used here, and nothing in this note depends on it.)

### 4.5 Lemma F (freshness of the transcript points in (M_h); PROVED, replaces L7 of the document)

Consider the honest prover of P_h after the PRG hop (uniform pads, masks and level-1 salts), and the
variant in which its challenge derivation is private: every transcript finalisation i returns a fresh
uniform digest g_i, every squeeze the first bytes of a fresh uniform stream attached to g_i, every work
hash value on (g_i, bits, nonce) is fresh; afterwards H is redefined to g_i at the finalisation input
p_i, X at g_i, and H at the work inputs. Let Hit be the event that a query made by D *before* it
receives the proof is one of these redefined points. The two experiments are identical unless Hit, and

    Pr[Hit]  <=  Q_B 2^-k0 + ( 17 Q_N + (1 + n_g) Q_T + n_fin Q_X ) / 2^256  =:  eps_fs^h,

with 2^-k0 <= 2^-256 (1 + 2^-760) (Lemma K of `t100-indep.md` 7.2), n_g the number of grinds of the whole
proof (18 in the opening) and n_fin the number of finalisations.

Proof. Identical unless Hit: the prover's own points are pairwise distinct strings (Lemma DI), so a
private random function and the lazily sampled H agree in law on them unless one of them was already
fixed by an earlier query of D; the prover's later evaluations and D's later queries see the same
values in both experiments. Bound, in the private variant:
(i) X at g_i: g_i is uniform and independent of everything D saw before the proof; each early X query
equals one of the n_fin digests with probability at most n_fin/2^256. The prover's own evaluation of X at
the mixer digest, which is not made private, is counted as one more early query: in eps_fs^h and eps_fs^s
below, Q_X stands for Q_X + 1.
(ii) Work inputs: each contains one digest g_i at a fixed offset after its label; each early H query
equals such an input for some of the n_g grinds with probability at most n_g/2^256.
(iii) Finalisation inputs: each p_i contains R_0 at an offset fixed by its label and the statement
(A3-read). Let v_17 (root), .., v_1, v_0 = leaf j_0 be the path to a fixed level-0 leaf. A_0: an early
H_B query equals tag(j_0) || row_{j_0}. A_k (k >= 1): an early H_N query equals the pair of child digests
of v_k. Outside A_{k-1} the digest of v_{k-1} is a hash value at an unqueried point, uniform given D's
early view, so Pr[A_k and not A_{k-1}] <= Q_N/2^256; outside A_17 the root R_0 is uniform given the
early view and each early H query has R_0 at the required offset with probability at most 2^-256.
Pr[A_0] <= Q_B 2^-k0: the row of j_0 is a function of the pads, the data and the mixer stream, the pads
are independent of the oracles and of the early queries, and
E[max_sigma Pr[row = sigma | mixer]] <= 2^-256 + 2^-1016 by Lemma K (every level-0 row, every pad
selection, all data; no rank hypothesis). QED

For the salted protocol the same proof gives eps_fs^s := Q_A 2^-256 + (17 Q_N + (1 + n_g) Q_T + n_fin Q_X)/2^256
(the leaf input contains a uniform salt).

The document's eps_fs is stated for a monolithic transcript oracle H_T, where (i) and (ii) do not arise;
its node term N Q_N is a looser form of 17 Q_N; its second charge (step (d) of its hop G_2 -> G_3) is not
needed in the proof below, because the collision check of the programming is part of the procedure that
both sides of every later hop run.

---------------------------------------------------------------------------------------------------
## 5. The absolute two-tier theorem

### 5.1 The procedure Pi_h and the simulator

Pi_h(z), z a clear view:
1. Level 1. Draw 28 uniform salts. Opened leaves: H_A(salt || row) for the rows in z. Every unopened
   leaf: a uniform digest. Build the tree, the root R_1 and the multiproof with H_N.
2. Level 0. Opened leaves: H_B(tag(p) || row_p). Every unopened leaf: a uniform digest. Build the tree,
   R_0 and the multiproof with H_N.
3. Recompute the transcript inputs p'_i from R_0, R_1, the level-1 salts and z. For each finalisation i
   draw a fresh digest g_i and define H(p'_i) := g_i, X(g_i) := a stream beginning with the answer
   recorded in z; for each grind define the work hash on (g_i, bits, n) as invalid for n below the
   recorded nonce and valid at it (uniform under these conditions). If one of these points is already
   defined, output the failure symbol.
4. Output the proof made of z, the digests and the salts.

Pi_h^real(z, X, s) is the same with the true leaves in steps 1 and 2: H_A(s_y || X_{1,y}) for all level-1
leaves (s the level-1 salts), H_B(tag(x) || X_{0,x}) for all level-0 leaves.

Simulator S_h(statement): z~ <- S_int(statement) (the simulator of A4), output Pi_h(z~). It programs H and
X only. It classifies no row and evaluates no rank.

### 5.2 Statement

**Theorem HYB (hybrid, single proof, honest prover, programmable random-oracle model (M_h);
PROVED-MOD (M_h), A2, A3-read, A4, and the inherited results behind Theorem L0+).**
Fix (statement, witness) and D with query counts Q_T, Q_X, Q_A, Q_B, Q_N.

(Tier 1) Pr_real[E_0] <= eps_bad0 + eps_coll, eps_bad0 <= 2^-114.13 (2,048 pads), <= 2^-114.27 (2,560 pads),
eps_coll <= 2^-217.

(Tier 2)

    | Pr_real[D = 1 and not E_0] - Pr_sim[D = 1 and not E_0] |
        <=  eps_int + eps_prg + eps_fs^h + eps_salt1 + eps_leaf0  =:  Delta_h,

    eps_prg   =  n_seed Q_X / 2^256
    eps_fs^h  =  Q_B 2^-256 (1 + 2^-760) + ( 17 Q_N + (1 + n_g) Q_T + n_fin Q_X ) / 2^256
    eps_salt1 =  ( (Q_A + 28) 65,508 + C(65,508, 2) ) / 2^256      =  (Q_A + 28) 2^-240.0006 + 2^-225.001
    eps_leaf0 =  (Q_B + 37) / 2^256
    eps_int   =  the error of A4 against the distinguisher "Pi_h, then E_0, then D".

(Unconditional) | Pr_real[D = 1] - Pr_sim[D = 1] | <= eps_bad0 + eps_coll + 2 Delta_h.

(Conditional) | Pr_real[D = 1 | not E_0] - Pr_sim[D = 1 | not E_0] | <= 2 Delta_h / (1 - eps_bad0 - eps_coll - Delta_h).

### 5.3 What A4 is

**(A4)** (document section 3, verbatim in content): there is an efficient S_int(statement), with oracle
access to the mixer oracle only, whose output is eps_int-indistinguishable from the z-marginal of
D_int(statement, witness), for every (statement, witness), against distinguishers that know the witness,
have oracle access, see raw challenge bytes and nonces, and may run the tree-building and programming
procedure (here Pi_h) on what they receive.

In words: the proof with all digests and salts deleted, i.e. the masked pre-BEEP messages, the binding,
DEEP, fold and pin values, the final 256 words and the 65 opened rows, together with honestly
distributed challenges, can be simulated without the witness. This is the zero-knowledge property of
the *interactive* masked protocol (pad budget against the 1,164 disclosed functionals, masking of the
pre-BEEP layers). It contains no hash and no salt. Since D_int is the same distribution for the salted
protocol and for P_h, **A4 for P_h is the same statement as A4 for the salted protocol**; only the class
of admissible post-processings differs (Pi_h instead of the salted tree builder), and both are efficient
oracle procedures. Status: OPEN, for every variant.

### 5.4 Proof

Tier 1 is Proposition T1.

Tier 2. Let D' replay the verifier on the proof it receives, compute omega, output 0 if E_0(omega) and
otherwise run D; Pr[D' = 1] = Pr[D = 1 and not E_0] in every experiment. (Inside the games below omega is
read off z; the replay costs D' no early query.)

**G_0**: the honest prover of P_h, D' with the oracles.

**G_0 -> G_1 (PRG).** Replace the n_seed keyed streams by uniform strings. The games differ only if D
queries a keyed stream at a secret seed: at most n_seed Q_X/2^256. From here the pads are uniform on
F^2048 and the level-1 salts are 2^16 independent uniform 32-byte strings, all independent of the data,
the mixer seed and each other (A2).

**G_1 -> G_2 (Fiat-Shamir).** G_2 := sample (z, X) from D_int, level-1 salts s uniform, run
Pi_h^real(z, X, s), give the result to D'. By Lemma F, G_1 and G_2 differ by at most eps_fs^h: the private
variant of Lemma F is G_2 except that Pi_h^real outputs the failure symbol where the private variant has
Hit. In G_2, (z, X, s) is independent of H_A, H_B, H_N, and the pads are uniform and independent of
(omega, data) (document 2.5; in (M_h): the finalisation inputs are distinct strings, so the digests g_i
and with them all answers are independent of the prover's messages).

**G_2 -> G_3 (salted hop, level 1).** G_3 := as G_2 with a uniform digest for every unopened level-1
leaf. Lemma S with Y := the level-1 rows, z' := (z, X, data, witness), O := the 28 opened positions,
and A := "compute the level-0 leaves with H_B from X, build both trees, do step 3 of Pi_h, evaluate E_0,
run D". The hidden salts are independent of (z', opened salts) and of H_A. A makes Q_A queries to H_A
besides the 28 opened leaves. Cost: eps_salt1. No property of the level-1 rows is used.

**G_3 -> G_4 (unsalted hop, level 0).** G_4 := sample z from D_int, give Pi_h(z) to D'. Condition on
(omega, data). If omega is in E_0, D' outputs 0 in both games. If not, apply Lemma B with
A := "given the data, the view values and one digest per unopened level-0 leaf: draw the level-1 salts
and the uniform level-1 digests, build both trees, do step 3 of Pi_h, run D". In G_3 everything A uses
besides its inputs is a function of (omega, data) or randomness independent of the pads and of H_B
(level-1 salts, the uniform level-1 digests, H_A, H_N, H, X, the coins of D): this is where G_3 is needed
instead of G_2 (4.4). A makes Q_B + 37 queries to H_B. Cost (Q_B + 37)/2^256 on every such (omega, data);
average. On omega not in E_0 the simulated run of Lemma B is exactly Pi_h(z).

**G_4 -> G_5 (clear view, A4).** G_5 := z~ <- S_int, give Pi_h(z~) to D'. Both games apply the same
efficient oracle procedure to their input. Cost eps_int. G_5 is the simulated experiment.

Sum: Delta_h. The unconditional and conditional forms follow as in Theorem 2T (`t100-indep.md` 7.3) from
the joint bound applied to D and to the constant 1: Pr_sim[E_0] <= Pr_real[E_0] + Delta_h. QED

### 5.5 Status of the terms

| term | value | status |
|---|---|---|
| Pr[E_0] | <= 2^-114.13 + eps_coll (2,048 pads); 2^-114.27 (2,560) | PROVED-MOD: Theorem L0+ INHERITED (one review); Proposition IND PROVED in (M_h), its pre-BEEP code fact INHERITED |
| eps_coll | <= 2^-217 with 2^20 pre-BEEP squeezes | INHERITED (`t100-indep.md` section 4) |
| eps_int | unknown | **conditional on A4 (OPEN)**; the same hypothesis as for the salted protocol |
| eps_prg | n_seed Q_X / 2^256 | PROVED in (M_h) |
| eps_fs^h | Q_B 2^-256 (1 + 2^-760) + (17 Q_N + (1 + n_g) Q_T + n_fin Q_X)/2^256 | PROVED in (M_h) (Lemma F); uses Lemma K (INHERITED, reviewed) |
| eps_salt1 | ((Q_A + 28) 65,508 + C(65,508, 2))/2^256 | PROVED; the hop is an instance of LEAN `leafHiding_abs`; the instantiation is on paper |
| eps_leaf0 | (Q_B + 37)/2^256 | LEAN for one public datum (`unsalted_leaf_hiding_position_bound`, d = 2); averaging and the reduction on paper; **requires the position-bound leaf (H1)** |
| not charged | E_GP°, alias floor 2^-65.7, (K_x), level-1 matching, pair ranks, class-S recomputation | not needed by the hybrid |

Comparison with the salted protocol's own leaf terms in the same model (both trees salted, 196,608
leaves): (Q_A + 65) 2^-238.42 + 2^-221.83. The hybrid's are (Q_A + 28) 2^-240.00 + 2^-225.00 + (Q_B + 37) 2^-256:
smaller in every coefficient. Sample totals of the hash terms (all query counts equal to Q, n_seed = 6,
n_g = 64, n_fin = 2^20; `hybnum.log`): Q = 2^64: 2^-171.9; Q = 2^100: 2^-135.9; Q = 2^128: 2^-107.9. The largest
single term there is n_fin Q_X/2^256 of Lemma F (an early query to the unkeyed expander at one of 2^20
transcript digests); it is a property of the Fiat-Shamir construction, is the same with salts, and
vanishes in the monolithic model.

---------------------------------------------------------------------------------------------------
## 6. The relative form (no A4)

### 6.1 The conversion

P_s := the salted protocol as coded. Conv(pi), pi a proof of P_s for the public statement, with oracle
access and fresh coins:
1. Replay the P_s verifier on pi. If it rejects, output the failure symbol. Otherwise let z be the
   clear view (all field messages, opened rows, and the challenge-derivation answers read from the
   oracles), g_i := H(p_i) the digest of the i-th finalisation of the replay, p_i its input.
2. Keep the 28 opened level-1 salts of pi. Discard R_0, R_1, all siblings and the 37 level-0 salts.
3. Build both trees as in steps 1, 2 of Pi_h (uniform digests for all unopened leaves of both trees;
   H_A on the opened level-1 rows with the kept salts; H_B with position tags on the opened level-0
   rows), giving R_0', R_1' and the multiproofs.
4. Form the transcript inputs p'_i of P_h (new roots, new frame byte, no level-0 salts) and define
   H(p'_i) := g_i for every i. If a p'_i is already defined (queried before, or equal to some p_j),
   output the failure symbol. Nothing else is programmed: X(g_i) and the work-hash points, which contain
   g_i and not the transcript string, are the same points in both protocols.
5. Output the P_h proof made of z, the new digests and the 28 salts.

P_s and P_h have the same sequence of finalisations (3.2), so step 4 is well defined. Conv is efficient
(two trees of 2^17 and 2^16 leaves) and uses the statement and the proof only. For a distinguisher, "the
oracle after Conv" is implemented by a wrapper that answers a query at p'_i with H(p_i).

### 6.2 Statement

**Theorem REL (PROVED-MOD (M_h), A2, A3-read, and the inherited results behind Theorem L0+; A4 is NOT
used).** Fix (statement, witness) and D.

(R1, real against real)

    | Pr[D(pi_h) = 1 and not E_0] - Pr[D(Conv(pi_s)) = 1 and not E_0] |  <=  Delta_rel,

    pi_h an honest proof of P_h, pi_s an honest proof of P_s, each with its oracles,

    Delta_rel := eps_prg + eps_fs^h + eps_salt1 + eps_leaf0            (hybrid side, as in Theorem HYB)
               + eps_prg^s + eps_fs^s + eps_conv                        (salted side),
    eps_prg^s := (n_seed + 1) Q_X / 2^256,
    eps_fs^s  := Q_A 2^-256 + ( 17 Q_N + (1 + n_g) Q_T + n_fin Q_X ) / 2^256,
    eps_conv  := ( 2^17 Q_A + (2^17 - 1) Q_N + Q_T + 2 ) / 2^256.

    The law of omega, and so Pr[E_0], is the same on both sides up to eps_coll (D_int is common).

(R2, simulators) Let S_s be any simulator for P_s in the programmable model (M_h), and for a
distinguisher D_s let eps_s(D_s) := | Pr[D_s(pi_s) = 1] - Pr[D_s(S_s) = 1] |. Then S_h := Conv o S_s satisfies

    | Pr[D(pi_h) = 1 and not E_0] - Pr[D(S_h) = 1 and not E_0] |  <=  eps_s(D_s) + Delta_rel,

    D_s := "Conv, then E_0, then D", with at most Q_T + 2 n_fin queries to H, Q_X + n_fin to X, Q_A + 65 to
    H_A, Q_N + 2^17.6 + 65 x 17 to H_N (H_B is not an oracle of P_s; D_s forwards to it or samples it lazily).

    Unconditionally: | Pr[D(pi_h) = 1] - Pr[D(S_h) = 1] | <= eps_bad0 + eps_coll + 2 (eps_s + Delta_rel).

In words: whatever a query-bounded distinguisher that knows the witness can do with a hybrid proof, it
can do with a salted proof of the same statement, up to Delta_rel and the bad event of probability
2^-114.13. **The hybrid is zero knowledge whenever the salted protocol is**, in the same model, for a
single honest proof, with these additive losses. The theorem does not say that either protocol is zero
knowledge; that is A4 in both cases.

### 6.3 Proof

(R1) Hybrid side. The games G_0..G_4 of 5.4 for D' give
| Pr[D'(pi_h) = 1] - Pr[D'(Pi_h(z)) = 1, z from D_int] | <= eps_prg + eps_fs^h + eps_salt1 + eps_leaf0. A4 is used only
in G_4 -> G_5, which is not taken.

Salted side. S_0 := D' on Conv(pi_s).
S_0 -> S_1 (PRG): uniform streams in place of the n_seed + 1 keyed streams of P_s (two salt seeds):
(n_seed + 1) Q_X/2^256, the queries being those of D (Conv queries no keyed stream).
S_1 -> S_2 (Fiat-Shamir for P_s): Lemma F for P_s: private answers, then redefinition at the points p_i.
Early queries are made by D alone (Conv acts after the proof). Cost eps_fs^s. In S_2: (z, X) from D_int;
pi_s is built from z, the true salted leaves and the digests g_i; H(p_i) = g_i.
S_2 against G_4. In S_2, Conv accepts (an honest proof verifies with probability 1), reads z and g_i
back, and outputs exactly the proof that Pi_h(z) builds, with the same law of the fresh digests, the
kept level-1 salts being uniform and independent of z. In Pi_h the programmed values are fresh g_i with
X(g_i) and the work values consistent with z; in S_2 they are the g_i of the salted run with the same
property. The failure conditions agree except for "p'_i equals some p_j", which needs R_0' = R_0, of
probability at most 2/2^256. So the proof and the oracle values at all points that Pi_h defines have the
same joint law in S_2 and G_4. The only remaining difference is that in S_2 the oracle H also has
H(p_i) = g_i at the *salted* inputs p_i, equal to H(p'_i), where G_4 has unrelated values. D can notice
this only by querying H at some p_i. Every p_i contains the salted root R_0 at a fixed offset. Nothing
in the output of Conv depends on the salted level-0 tree: its 2^17 leaf digests H_A(s_j, X_{0,j}) have
independent uniform salts that occur nowhere else. First-hit argument: until D queries H_A at some
(s_j, X_{0,j}) (at most 2^17/2^256 per query: the salt must be right for some j), or H_N at the child pair
of an inner node of that tree (at most 2^-256 per query and node, 2^17 - 1 nodes), all its digests
including R_0 are uniform given D's view, and each H query has R_0 at the required offset with
probability at most 2^-256. Cost eps_conv. Hence | Pr[S_2 = 1] - Pr[G_4 = 1] | <= eps_conv.
Adding the two sides gives (R1).

(R2) Pr[D'(Conv(S_s)) = 1] and Pr[D'(Conv(pi_s)) = 1] are the acceptance probabilities of the single
distinguisher D_s on a simulated and on a real proof of P_s: they differ by eps_s(D_s). Add (R1). The
query counts of D_s: the replay and the reading of H(p_i) cost at most 2 n_fin queries to H and n_fin to
X, 65 leaf hashes, at most 65 x 17 node hashes; the two new trees 2^17 + 2^16 - 2 node hashes. The
unconditional form: as in 5.4. QED

### 6.4 Remarks on the relative form

* It needs the position-bound level-0 leaf (through eps_leaf0) or section 7. It needs Theorem L0+ (through
  E_0 and through Lemma B). It needs nothing about level-1 ranks.
* The direction is one-way: P_h is at least as hiding as P_s. The converse (P_s from P_h) is not claimed
  and not needed.
* Document Corollary C is the same idea for the fully unsalted protocol, stated with the row condition
  as a hypothesis and "vacuous until salted zero knowledge is proved". Theorem REL (R1) is not vacuous:
  it is a statement about two real distributions and holds whether or not either protocol is zero
  knowledge.
* Equivalent reading: salted zero knowledge implies a programmable form of A4 (clear-view simulation
  by "run S_s, replay the verifier") with eps_int <= eps_s + eps_prg^s + eps_fs^s + eps_conv, and then
  Theorem HYB applies. So the hybrid adds **no hypothesis** to those of the salted protocol; it adds the
  inherited results behind Theorem L0+ and the terms of Delta_rel.

---------------------------------------------------------------------------------------------------
## 7. If the level-0 leaf hash were position-free

With H_B(row) (no tag) Lemma B is replaced by Lean `unsalted_leaf_hiding_weighted`:
(Q_B + 37) 131,035/2^256 + delta_0(omega), i.e. 2^-239.0004 per query, and delta_0(omega) is the probability
that two hidden level-0 rows are equal, at most C(131,035, 2)/2^256 = 2^-223.001 **if every pair has pair
rank pr_{x,y} >= 2**. The bad event must then contain

    E_0^pair(omega) := some pair x != y of unopened level-0 rows has pr_{x,y} <= 1.

`target100.md` records "no bound exists". A bound of the same size as Theorem L0+ follows from its proof:

**Proposition PAIR (PROVED-MOD exactly as Theorem L0+; derived here by re-reading its proof with the
16-dimensional space D_xy := span{lane_l(x) - lane_l(y)} in place of lanes(x); the parallel pair task
reached the same statement and the same numbers independently; NOT reviewed).**
Pr[E_0 or E_0^pair] <= 2^-114.131 (2,048 pads), <= 2^-114.276 (2,560 pads).

Proof (differences from `t100-lvl0.md` only).
* Lemma 5.2 for D_xy. On the words of A0 = [0,62) the functional sum_l lambda_l (lane_l(x) - lane_l(y)) is
  lambda (x) (ev_x - ev_y). The identity of its proof becomes eta(lambda) (x) (ev_x - ev_y) = sum_i eta(lam_i) (x) v_i
  on A0. (i) If (ev_x - ev_y) restricted to A0 is not in the span of the 61 vectors v_i (call the opposite
  event E_D(x,y)), then eta(lambda) = 0 and the kernel has dimension at most 1. (ii) In every case: write
  ev_x - ev_y = sum c_i v_i (unique by (A)); some challenge index has c_i != 0, because the 39 evaluation
  vectors at the 37 opened points and x, y are independent on a prefix of 62 words; so lambda lies in
  Lambda_i^T + F e0, of dimension at most 4. Hence rank((T + D_xy) on Sigma*) >= rank_U(T) + 15, resp. + 12.
* Theorem R+ is stated for any scale-free space; the count k <= 1,150 + 13 + 16 is unchanged.
  Proposition C's proof uses only that the added space does not depend on the 13 scalars; it gives
  rank((V + D_xy)G) >= rank((nc + D_xy + O)G) - delta_d. a <= rank_U(nc) + 13 as before. So
  pr_{x,y} >= 16 - dim Lam_xy - t - delta_s - delta_d.
* E_D(x,y): if the 13 untwisted challenge values are distinct from each other and from all row points
  (failure 2^-107.30, the same event as for rows), the 50 untwisted vectors and ev_x - ev_y are
  independent on the prefix (52 distinct points), and adding the 11 twisted vectors one at a time gives
  a nonzero determinant of degree at most 2,074. Union over C(131,035, 2) = 8,585,020,095 pairs:
  Pr[some E_D(x,y)] <= 2^-83.983. It enters only multiplied by p_11 = 2^-89.32 (2,048 pads).
* Union over pairs in the second-order terms: Q_j^pair = C(131,035, 2) C(1192, j) rho^j, Q_1^pair = 2^-84.78.
  The first-order terms (the challenge event c_P/(2^128 - 1) and the matching event t >= 14) do not
  depend on the row or the pair and are shared with E_0. Total (`hybnum.log`): second-order part
  2^-164.83 (pairs) + 2^-180.83 (rows) at 2,048 pads; the sum stays 2^-114.131. QED

MEASURED (existing log of the harness on the real prover, `formal/experiments/rank/logs/
r2_pairs_recovery_seed31.log`): level-0 pair rank 16 for all 29,881 sampled pairs in each of 2
transcripts (20,000 random, 5,321 of the form (x, x xor 2^b), all 4,560 pairs below row 96).

With Proposition PAIR the position-free variant of Theorems HYB and REL holds with E_0 or E_0^pair in
place of E_0 and eps_leaf0^pf = ((Q_B + 37) 131,035 + C(131,035, 2))/2^256 = (Q_B + 37) 2^-239.0004 + 2^-223.001 in
place of eps_leaf0; these are the figures of a 32-byte salt on 2^17 leaves. Because Proposition PAIR is
new and unreviewed, the recommended form is the position-bound leaf of (H1), which needs no pair
statement and whose hop is machine-checked as it stands.

---------------------------------------------------------------------------------------------------
## 8. The final bound, one table

Hybrid P_h with the leaf hash (H1). All probabilities for one honest proof, in (M_h), under A2, A3-read.

| statement | bound | status |
|---|---|---|
| Tier 1: Pr[E_0] | 2^-114.13 + 2^-217 (2,048 pads); 2^-114.27 + 2^-217 (2,560 pads) | PROVED-MOD inherited (Theorem L0+ and what it inherits; Proposition IND) |
| Tier 2, relative: hybrid against Conv(salted), outside E_0 | Delta_rel = (2 n_seed + 1) Q_X/2^256 + (Q_B (1 + 2^-760) + Q_A)/2^256 + 2 (17 Q_N + (1 + n_g) Q_T + n_fin Q_X)/2^256 + ((Q_A + 28) 65,508 + C(65,508,2))/2^256 + (Q_B + 37)/2^256 + (2^17 Q_A + (2^17 - 1) Q_N + Q_T + 2)/2^256 | PROVED-MOD inherited; **no A4** |
| Tier 2, absolute: hybrid against S_h, outside E_0 | Delta_h = eps_int + n_seed Q_X/2^256 + Q_B (1 + 2^-760)/2^256 + (17 Q_N + (1 + n_g) Q_T + n_fin Q_X)/2^256 + ((Q_A + 28) 65,508 + C(65,508,2))/2^256 + (Q_B + 37)/2^256 | **conditional on A4** (eps_int); the rest PROVED-MOD inherited |

Numerical reading (`hybnum.log`; all query counts equal to Q, n_seed = 6, n_g = 64, n_fin = 2^20):

| Q | hash part of Delta_h | Delta_rel | leaf terms of the fully salted protocol, for comparison |
|---|---|---|---|
| 2^64 | 2^-171.9 | 2^-170.8 | 2^-174.4 |
| 2^100 | 2^-135.9 | 2^-134.8 | 2^-138.4 |
| 2^128 | 2^-107.9 | 2^-106.8 | 2^-110.4 |

(The hash parts are dominated by the Fiat-Shamir term n_fin Q_X/2^256, which the salted protocol has too
and which the comparison column does not contain; the leaf terms alone are (Q + 28) 2^-240.0 + 2^-225.0 +
(Q + 37) 2^-256 for the hybrid.)

---------------------------------------------------------------------------------------------------
## 9. Gaps, in order of weight

1. **A4 (OPEN)** for the absolute theorem. The relative theorem does not need it. No variant of Hinoki,
   salted or not, has a proved clear-view simulation.
2. **Theorem L0+ is inherited.** One adversarial review; its own inherited inputs (`k0.md` row and lane
   tables and Proposition 4.3, Theorem F, the matching union bound summed in floating point, dim D1 <= 106,
   the E_D bound at 2,048 pads) were not re-derived here. Its row model was never compared with the
   executing prover. Tier 1 of the hybrid is exactly as strong as that theorem. Nothing of it is
   machine-checked.
3. **(M_h) is an idealisation** of BLAKE2s under personalisations and keys. The freshness lemma (Lemma F)
   and the conversion argument are on paper. The Lean statements used cover the two leaf hops for one
   fixed public datum (level 0) and for arbitrary rows (level 1); the instantiations, the averaging, the
   PRG and Fiat-Shamir hops, Conv and Lemma N are on paper.
4. **Position binding is required** for the stated eps_leaf0. With a position-free level-0 leaf the
   theorems hold only with Proposition PAIR, which is new and unreviewed.
5. **Not covered**: a prover that chooses its seeds; several proofs under one oracle, or several
   openings of one commitment; the device prover path (not read) and the low-memory path beyond the
   commitment (RUN for commit and opening only); the real Recovery `data_words` and N = 2^16; pad counts
   other than 2,048 and 2,560; soundness of P_h (remark of 2.2 only); quantum queries.
6. **The diff is not applied and not reviewed as code.** It compiles and passes the copied tests in the
   scratch harness; the full crate suite, the pinned key digests and the stored proof fixtures were not
   run or regenerated; other crates that embed Hinoki proofs were not built.
7. The abort convention (3.3), the count n_seed and the bound n_fin <= 2^20 are stated, not measured.
8. This note has had no review.

---------------------------------------------------------------------------------------------------
## 10. Files (`/tmp/claude-0/s/819529963963/scratchpad/hyb/thm/`)

| file | content |
|---|---|
| `mkpatch.py` | builds the patched copy `b/` from the verbatim copy `a/` by exact string replacement (every replacement asserted to match once) |
| `hybrid.diff`, `hybrid.clean.diff` | `diff -ru a b` (with and without timestamps); `git apply --check` passes at the repository root |
| `harness/` | cargo project compiling the copied sources (`HYB_SRC`), `src/exp.rs`: prove, verify, sizes, corruption checks for the stand-in |
| `run_a.log`, `run_b.log`, `run_b_lowmem.log` | salted and hybrid runs (6, 6, 2 proofs) |
| `test_b.log` | `cargo test` on the patched copy: 39 passed, 1 ignored |
| `hybnum.py`, `hybnum.log` | all arithmetic of this note in exact rationals (matching tails read as floats from `models/t100/lvl0/mbp_*.log`) |

---------------------------------------------------------------------------------------------------
## 11. The diff in full (NOT APPLIED)

```diff
diff -ru a/crates/hinoki/src/pcs/beep/mod.rs b/crates/hinoki/src/pcs/beep/mod.rs
--- a/crates/hinoki/src/pcs/beep/mod.rs
+++ b/crates/hinoki/src/pcs/beep/mod.rs
@@ -23,8 +23,9 @@
 const MIN_SLACK_LOG: u8 = 8;
 const MAX_SLACK_LOG: u8 = 14;
 const FIRST_FOLD_LOG: usize = 4;
-// The transcript frame binds both the masked and compact profile flags.
-const COMPACT_MASK_FLAGS: u8 = 0b1100_0000;
+// The transcript frame binds both the masked and compact profile flags, and
+// the flag for a first tree whose leaves bind positions and carry no salts.
+const COMPACT_MASK_FLAGS: u8 = 0b1110_0000;
 const BINDING_SAMPLES: usize = 2;
 const BINDING_BYTES: usize = BINDING_SAMPLES * size_of::<F>();
 pub(crate) struct Binding {
@@ -172,15 +173,18 @@
         let mut fixed = fields * size_of::<F>()
             + 2 * (folds + levels) * size_of::<u64>()
             + (levels - 1) * size_of::<Hash>();
-        // Each queried row carries a salt. Only the multiproof sibling
-        // count depends on the transcript and is checked exactly in verify.
+        // Each queried row after the first tree carries a salt. Only the
+        // multiproof sibling count depends on the transcript and is checked
+        // exactly in verify.
         let mut min = 0;
         let mut max = 0;
         let mut log = self.packed_log;
         for (level, geometry) in self.levels.iter().enumerate() {
             let security = self.security(&self.params(level, log), level);
             let (lo, hi) = commitment::sibling_bounds(security.queries, security.positions);
-            fixed += security.queries * size_of::<Seed>();
+            if level > 0 {
+                fixed += security.queries * size_of::<Seed>();
+            }
             min += lo;
             max += hi;
             log -= geometry.lanes_log;
@@ -429,8 +433,10 @@
     agreement + 1
 }
 
-pub(super) fn commit(params: Code, message: &[F]) -> Option<Oracle> {
-    Some(params.commit_salted(message, random_seed()?))
+/// Commit to `message`. Only a tree after the first salts its leaves.
+pub(super) fn commit(params: Code, message: &[F], salted: bool) -> Option<Oracle> {
+    let seed = if salted { Some(random_seed()?) } else { None };
+    Some(params.commit_salted(message, seed))
 }
 
 #[cfg(all(test, feature = "device-key"))]
@@ -907,7 +913,7 @@
             let new_params = policy.params(level + 1, log);
             let new_security = policy.security(&new_params, level + 1);
             let new_oracle = match &witness {
-                Some(state) => Some(commit(new_params, &state.message)?),
+                Some(state) => Some(commit(new_params, &state.message, true)?),
                 None => None,
             };
             let new_root =
@@ -950,14 +956,23 @@
         let siblings = transcript.framed_bytes(hash_count, || {
             witness.as_ref().unwrap().oracle().open(&indices)
         })?;
-        let salts = transcript.framed_bytes(indices.len(), || {
-            witness.as_ref().unwrap().oracle().salts(&indices)
-        })?;
-        let leaf_hashes: Vec<_> = opened
-            .chunks_exact(width)
-            .zip(&salts)
-            .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
-            .collect();
+        // The first tree's leaves bind their positions and carry no salts.
+        let leaf_hashes: Vec<_> = if level == 0 {
+            opened
+                .chunks_exact(width)
+                .zip(&indices)
+                .map(|(row, &position)| commitment::hash_bound_leaf(row, position))
+                .collect()
+        } else {
+            let salts = transcript.framed_bytes(indices.len(), || {
+                witness.as_ref().unwrap().oracle().salts(&indices)
+            })?;
+            opened
+                .chunks_exact(width)
+                .zip(&salts)
+                .map(|(row, salt)| commitment::hash_salted_leaf(row, salt))
+                .collect()
+        };
         if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
             return None;
         }
@@ -1162,8 +1177,8 @@
     fn smaller_compact_profile_counts_distinct_queries_and_mask_views() {
         let default = Policy::new(15, [6, 8], 18, 3, 30_000, None).unwrap();
         let smaller = Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10])).unwrap();
-        assert_eq!(default.frame(), [0xcf, 18, 4, 6, 3, 8]);
-        assert_eq!(smaller.frame(), [0xcf, 18, 4, 0x76, 3, 0x38]);
+        assert_eq!(default.frame(), [0xef, 18, 4, 6, 3, 8]);
+        assert_eq!(smaller.frame(), [0xef, 18, 4, 0x76, 3, 0x38]);
         assert_eq!(smaller.packed_words(), default.packed_words());
         assert_eq!(smaller.final_log(), default.final_log());
         assert_eq!(default.view_count(), 1182);
@@ -1173,8 +1188,9 @@
         let second = smaller.security(&smaller.params(1, 11), 1);
         assert_eq!((first.queries, second.queries), (37, 28));
         // The opening carries 1,134 fields, 18 nonces, one new root and
-        // 65 salts. The two trees need 15..=434 and 12..=312 siblings.
-        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 65 * 32;
+        // the 28 salts of the second tree. The two trees need 15..=434 and
+        // 12..=312 siblings.
+        let fixed = 1_134 * 16 + 18 * 8 + size_of::<Hash>() + 28 * 32;
         let min = fixed + (15 + 12) * size_of::<Hash>();
         let max = fixed + (434 + 312) * size_of::<Hash>();
         assert!(smaller.accepts_proof_len(min));
diff -ru a/crates/hinoki/src/pcs/commitment.rs b/crates/hinoki/src/pcs/commitment.rs
--- a/crates/hinoki/src/pcs/commitment.rs
+++ b/crates/hinoki/src/pcs/commitment.rs
@@ -117,8 +117,9 @@
     }
 
     /// Hash each coset as it is encoded. Keep the message and salt seed so
-    /// sampled rows can be regenerated after the root is bound.
-    pub(super) fn commit_salted(self, message: &[F], seed: Seed) -> Oracle {
+    /// sampled rows can be regenerated after the root is bound. Without a
+    /// seed each leaf binds its position in place of a salt.
+    pub(super) fn commit_salted(self, message: &[F], seed: Option<Seed>) -> Oracle {
         assert_eq!(message.len(), 1 << self.message_log);
         let log = self.message_log - self.lanes_log;
         if crate::lowmem::active() && log > 0 {
@@ -145,10 +146,8 @@
                 &twiddles,
             );
 
-            let mut stream = crate::suite::salts(&seed);
-            stream.set_position((first_row * size_of::<Seed>()) as u64);
-            stream.fill(salts.as_flattened_mut());
-            hash_salted_leaves(block, salts, self.lanes(), leaves);
+            fill_leaf_tags(&seed, first_row, salts);
+            hash_salted_leaves(block, salts, self.lanes(), seed.is_some(), leaves);
         };
         #[cfg(feature = "multicore")]
         leaves
@@ -175,7 +174,7 @@
 
     /// [`Self::commit_salted`] keeping only the tree above the coset roots.
     /// Queried cosets are encoded and hashed again when opened.
-    fn commit_salted_roots(self, message: &[F], seed: Seed) -> Oracle {
+    fn commit_salted_roots(self, message: &[F], seed: Option<Seed>) -> Oracle {
         let log = self.message_log - self.lanes_log;
         let cosets = self.positions() >> log;
         let source = RowSource::Salted {
@@ -450,19 +449,53 @@
 
 const NODE_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiN1";
 const SALTED_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiA1";
+// Leaves that bind their position carry no salt and use their own domain.
+const BOUND_LEAF_PERSONAL: &[u8; blake2s_simd::PERSONALBYTES] = b"HinokiB1";
 
 static NODE_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(NODE_PERSONAL));
 #[cfg(test)]
 static LEAF_HASHER: LazyLock<blake2s_simd::State> = LazyLock::new(|| tree_domain(b"HinokiL1"));
 static SALTED_LEAF_HASHER: LazyLock<blake2s_simd::State> =
     LazyLock::new(|| tree_domain(SALTED_LEAF_PERSONAL));
+static BOUND_LEAF_HASHER: LazyLock<blake2s_simd::State> =
+    LazyLock::new(|| tree_domain(BOUND_LEAF_PERSONAL));
+
+/// The 32 bytes hashed before the row at `position` of a tree without salts.
+fn position_tag(position: usize) -> Seed {
+    let mut tag = [0; size_of::<Seed>()];
+    tag[..size_of::<u64>()].copy_from_slice(&(position as u64).to_le_bytes());
+    tag
+}
+
+/// Fill the 32 bytes hashed before each row from `first_row` on: its secret
+/// salt, or without a seed its position.
+fn fill_leaf_tags(seed: &Option<Seed>, first_row: usize, tags: &mut [Seed]) {
+    match seed {
+        Some(seed) => {
+            let mut stream = crate::suite::salts(seed);
+            stream.set_position((first_row * size_of::<Seed>()) as u64);
+            stream.fill(tags.as_flattened_mut());
+        }
+        None => {
+            for (i, tag) in tags.iter_mut().enumerate() {
+                *tag = position_tag(first_row + i);
+            }
+        }
+    }
+}
 
 #[cfg(test)]
 fn hash_leaves(codeword: &[F], lanes: usize) -> Vec<Hash> {
     codeword.par_chunks_exact(lanes).map(hash_leaf).collect()
 }
 
-fn hash_salted_leaves(codeword: &[F], salts: &[Seed], lanes: usize, leaves: &mut [Hash]) {
+fn hash_salted_leaves(
+    codeword: &[F],
+    salts: &[Seed],
+    lanes: usize,
+    salted: bool,
+    leaves: &mut [Hash],
+) {
     #[cfg(any(
         all(
             target_arch = "aarch64",
@@ -475,12 +508,12 @@
         match lanes {
             8 => {
                 return hash_salted_leaves_batched::<8, { padded_leaf_bytes(8) }>(
-                    codeword, salts, leaves,
+                    codeword, salts, salted, leaves,
                 );
             }
             16 => {
                 return hash_salted_leaves_batched::<16, { padded_leaf_bytes(16) }>(
-                    codeword, salts, leaves,
+                    codeword, salts, salted, leaves,
                 );
             }
             _ => (),
@@ -490,7 +523,7 @@
         .par_chunks_exact(lanes)
         .zip(salts)
         .zip(leaves)
-        .for_each(|((row, salt), leaf)| *leaf = hash_salted_leaf(row, salt));
+        .for_each(|((row, salt), leaf)| *leaf = hash_tagged_leaf(row, salt, salted));
 }
 
 #[cfg(any(
@@ -516,8 +549,14 @@
 fn hash_salted_leaves_batched<const LANES: usize, const PADDED: usize>(
     codeword: &[F],
     salts: &[Seed],
+    salted: bool,
     leaves: &mut [Hash],
 ) {
+    let personal = if salted {
+        SALTED_LEAF_PERSONAL
+    } else {
+        BOUND_LEAF_PERSONAL
+    };
     let (rows, row_tail) = codeword
         .as_chunks::<LANES>()
         .0
@@ -543,12 +582,12 @@
             batch::hash_padded(
                 &input,
                 size_of::<Seed>() + LANES * size_of::<F>(),
-                SALTED_LEAF_PERSONAL,
+                personal,
                 out,
             );
         });
     for ((leaf, row), salt) in leaf_tail.iter_mut().zip(row_tail).zip(salt_tail) {
-        *leaf = hash_salted_leaf(row, salt);
+        *leaf = hash_tagged_leaf(row, salt, salted);
     }
 }
 
@@ -605,8 +644,21 @@
 }
 
 pub(super) fn hash_salted_leaf(row: &[F], salt: &Seed) -> Hash {
-    let mut hash = SALTED_LEAF_HASHER.clone();
-    hash.update(salt);
+    hash_tagged_leaf(row, salt, true)
+}
+
+/// The leaf of a tree without salts: the row's position, then the row.
+pub(super) fn hash_bound_leaf(row: &[F], position: usize) -> Hash {
+    hash_tagged_leaf(row, &position_tag(position), false)
+}
+
+fn hash_tagged_leaf(row: &[F], tag: &Seed, salted: bool) -> Hash {
+    let mut hash = if salted {
+        SALTED_LEAF_HASHER.clone()
+    } else {
+        BOUND_LEAF_HASHER.clone()
+    };
+    hash.update(tag);
     hash_row(hash, row)
 }
 
@@ -626,7 +678,7 @@
     Encoded(Vec<F>),
     Salted {
         message: Vec<F>,
-        seed: Seed,
+        seed: Option<Seed>,
     },
 }
 
@@ -661,11 +713,9 @@
         &twiddles,
     );
     let mut salts = vec![[0; size_of::<Seed>()]; rows_per_coset];
-    let mut stream = crate::suite::salts(seed);
-    stream.set_position((first_row * size_of::<Seed>()) as u64);
-    stream.fill(salts.as_flattened_mut());
+    fill_leaf_tags(seed, first_row, &mut salts);
     let mut leaves = vec![[0; size_of::<Hash>()]; rows_per_coset];
-    hash_salted_leaves(&block, &salts, code.lanes(), &mut leaves);
+    hash_salted_leaves(&block, &salts, code.lanes(), seed.is_some(), &mut leaves);
     let mut levels = vec![leaves];
     while levels.last().unwrap().len() > 1 {
         levels.push(hash_parents(levels.last().unwrap()));
@@ -758,9 +808,10 @@
 
     pub(super) fn salts(&self, positions: &[usize]) -> Vec<Seed> {
         let seed = match &self.source {
-            RowSource::Salted { seed, .. } => seed,
-            #[cfg(test)]
-            RowSource::Encoded(_) => unreachable!("salted commitment"),
+            RowSource::Salted {
+                seed: Some(seed), ..
+            } => seed,
+            _ => unreachable!("salted commitment"),
         };
         let mut stream = crate::suite::salts(seed);
         positions
@@ -939,8 +990,20 @@
                     .map(|(row, salt)| hash_salted_leaf(row, salt))
                     .collect();
                 let mut actual = vec![[0; size_of::<Hash>()]; count];
-                hash_salted_leaves(&codeword, &salts, lanes, &mut actual);
+                hash_salted_leaves(&codeword, &salts, lanes, true, &mut actual);
+                assert_eq!(actual, expected);
+                // Without salts the same batches hash position tags.
+                let tags: Vec<_> = (0..count).map(position_tag).collect();
+                let expected: Vec<_> = codeword
+                    .chunks_exact(lanes)
+                    .enumerate()
+                    .map(|(position, row)| hash_bound_leaf(row, position))
+                    .collect();
+                hash_salted_leaves(&codeword, &tags, lanes, false, &mut actual);
                 assert_eq!(actual, expected);
+                if count > 0 {
+                    assert_ne!(expected[0], hash_salted_leaf(&codeword[..lanes], &tags[0]));
+                }
             }
         }
     }
@@ -958,7 +1021,7 @@
                 salts.push(salt);
             }
             let mut actual = vec![[0; size_of::<Hash>()]; salts.len()];
-            hash_salted_leaves(&fields, &salts, lanes, &mut actual);
+            hash_salted_leaves(&fields, &salts, lanes, true, &mut actual);
             let mut expected: Vec<_> = fields.chunks_exact(lanes).zip(&salts)
                 .map(|(row, salt)| hash_salted_leaf(row, salt))
                 .collect();
@@ -1102,7 +1165,7 @@
                     .map(|(row, salt)| hash_salted_leaf(row, salt))
                     .collect();
 
-                let streamed = code.commit_salted(&message, seed);
+                let streamed = code.commit_salted(&message, Some(seed));
                 assert_eq!(streamed.levels[0], expected_leaves);
                 assert_eq!(streamed.rows(&positions), encoded);
                 let scattered = [1, 0, code.positions() - 1, 1, code.positions() / 2];
diff -ru a/crates/hinoki/src/pcs/mod.rs b/crates/hinoki/src/pcs/mod.rs
--- a/crates/hinoki/src/pcs/mod.rs
+++ b/crates/hinoki/src/pcs/mod.rs
@@ -264,7 +264,7 @@
         message.truncate(mask_layout.witness_words);
         message.extend_from_slice(&binary_masks);
         let (message, mixer_seed) = policy.prepare_message(&message)?;
-        let oracle = beep::commit(policy.initial_params(), &message)?;
+        let oracle = beep::commit(policy.initial_params(), &message, false)?;
         Some(Self {
             message,
             oracle,
```
