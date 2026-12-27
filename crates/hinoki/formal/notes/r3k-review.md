# r3k-review: adversarial review of the five 3,072-pad notes (tier 1 of the hybrid, real pinned circuits)

Reviewed: `r3k-rederive.md`, `r3k-circuits.md`, `r3k-cert.md`, `r3k-run.md`, `r3k-tier2.md` (all in
`/tmp/claude-0/s/819529963963/scratchpad/notes/`). My scripts, logs and dumps:
`/tmp/claude-0/s/819529963963/scratchpad/r3k/review/`. Nothing under `/home/user/common` was modified by me;
nothing committed; no Lean written. `PAD_WORDS = 3072` is hypothetical (the crate constant is 2,048); every
run at 3,072 pads uses a scratch build whose only source difference in `crates/hinoki/src/pcs` is that
constant (checked with `diff -rq`; the copy also has a debug print in `proof/keygen.rs`).

Status words: CORRECT (I re-derived the step and found no flaw), CORRECT WITH REPAIR, WRONG, NOT CHECKED.
"Re-derived" means: I redid the argument from the code facts on paper; it is still a paper proof.

---------------------------------------------------------------------------------------------------
## 0. Verdict

Not proved / not done, first:

1. **Every tier-1 number below is a bound in the product experiment of Proposition IND** (pad selection,
   scales, positions, field challenges mutually independent; challenges uniform given the positions). That
   the honest prover's public datum is within eps_coll of this experiment is a statement in the ideal-hash
   model. It is INHERITED (`t100-indep.md`); `r3k-tier2.md` section 4 restates it for the real schedule
   (Proposition IND', one author). I read that restatement and found no flaw, but I did not re-derive the
   distinct-inputs lemma against the transcript code. It is a hypothesis of everything below.
2. **Nothing of the rank theory is machine-checked.** Paper proofs. The Lean file added this round
   (`HinokiZK/HybridReal.lean`) is about tier 2 only and does not mention Hinoki's matrices.
3. **The matching tails are numerical.** I recomputed them with my own code (float64 for the seven large
   circuits, exact rationals for key-switch authorization). They enter at 2^-127 or below against a
   challenge term of 2^-112.6 to 2^-114.9, so 12 bits of error in them would not move any bound.
4. Data-word counts are measurements of the repository's key generation on a scratch copy (log of
   `r3k-circuits`, which I read; I did not re-run the orchard tests). OrchardRecovery and SaplingRecovery
   have no digest fixture. The bounds depend on the data size through `first_block` only.
5. My exact rank runs (section 6) are consistency checks on 12 transcripts. They prove nothing about
   probabilities.
6. Tier 2, A4, the implementation of the hybrid, multi-proof composition: out of scope here
   (`r3k-tier2.md` reviewed lightly, section 5.5).

Result of the review: **I could not break any claimed proof step.** No theorem of the five notes is WRONG.
Two claims need a repair of wording or scope (section 5), several inherited statements in older notes are
superseded (section 7). The independent re-derivation asked for in `hybrid.md` section 10 item 2 exists
for N = 2^16 (`r3k-rederive.md`); for N = 2^17 nobody had re-derived the transfer, so I did it here
(section 3); for N = 2^13 the new Theorem KS of `r3k-circuits.md` is re-derived here (section 4).

**Tier-1 bounds at 3,072 pads that I stand behind** (PROVED-MOD Proposition IND; paper; product experiment;
for every position set; E_0 = "some unopened level-0 row has d_x <= 1"; same number for d_x <= 2):

| circuit | data words | N | c_P | Pr[E_0] <= | matching part |
|---|---|---|---|---|---|
| IronwoodJoinSplit<2>, recovery key | 30,916 | 2^16 | 28,769 | 2^-113.188 | 2^-184.1 |
| OrchardRecovery | 34,525 | 2^16 | 27,089 | 2^-113.275 | 2^-182.4 |
| SaplingRecovery | 51,931 | 2^16 | 18,929 | 2^-113.792 | 2^-175.9 |
| payment, first key | 62,280 | 2^16 | 14,069 | 2^-114.220 | 2^-173.0 |
| IronwoodJoinSplit<5>, recovery key | 69,332 | 2^17 | 41,793 | 2^-112.649 | 2^-171.3 |
| payment, second key | 100,656 | 2^17 | 27,093 | 2^-113.274 | 2^-165.3 |
| key-switch validity | 114,581 | 2^17 | 20,553 | 2^-113.673 | 2^-163.3 |
| key-switch authorization (Theorem KS) | 3,692 | 2^13 | 8,487 | 2^-114.949 | 2^-127.2 |

Add eps_coll of Proposition IND for the real honest prover (2^-215 or below under its assumptions). All
eight are below the user's 2^-100 with 12.6 bits or more to spare. Hypotheses: section 2.

---------------------------------------------------------------------------------------------------
## 1. Geometry against the callers' code (my own reading)

* `crates/orchard/src/circuit/halo2/recovery/ironwood_join_split/proof/mod.rs` l.44-50: `PROFILE` ladder
  `beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, query_grinding 18, row_log Some(16).
  `.../recovery/key_switch/authorization.rs` l.55-59: ladder `4-7~12-11`, recursive_k 3, query_grinding 13.
  Other occurrences of the ladder string are tests and benches (`halo2_gadgets`, `testing.rs`). READ.
* `crates/hinoki/src/proof/keygen.rs` `opening_policy`: `Policy::new(shape.log_packed_len(), [a, b],
  query_grinding, recursive_k, active_words, slacks)`. READ.
* `beep/mod.rs` `Policy::new`: packed_log = max(arg, ceil_log2(data_words + PAD_WORDS)); FIRST_FOLD_LOG = 4;
  second lanes_log = recursive_k = 3; final_lanes = 2^7 = 128. READ.
* `prove_or_verify` (l.769-1005), read in full: header points come from a separate transcript
  (`binding_points(root, mixer_seed)`); per fold `points(fold_samples)`, 2 values per point, 2 coefficient
  values, grind, x (x = 0 rejected in the first fold only), grind, `points(samples + 1)` scalars; after the
  level: new root, level-1 pin points, grind, positions as a `BTreeSet` (distinct), then
  `points(1 + pins + queries)`. This is the schedule all five notes use. 2 + 3 + sum(2 f_i + 2 per fold) + 2 +
  (1 + 2 + q0) gives 138 / 142 / 152 challenges; my parser reads 138, 142, 152 challenge entries in real
  dumps of the three geometries.
* Layout arithmetic recomputed by hand and in `totals.py` (start = N - data, first_block = start - start mod
  128, mixed blocks = (N - first_block)/128): 242, 270, 406, 487 (N = 2^16); 542, 787, 896 (N = 2^17); 29
  (N = 2^13); first_block >= 3,072 for all (smallest 3,200, payment first key). Agrees with the three
  independent `Policy::new` logs of the notes. The mixer list of every dump I parsed has exactly
  N - first_block entries, pad mod 128 != position mod 128, injective per final lane, nonzero scales
  (0 violations on 12 dumps).
* View rows: 2 + 2(6+6+6+5) + 14 + 2 + 16*38 + 2(5+5+5) + 512 + 8*28 = 1,438; N = 2^17: 1,954; N = 2^13:
  1,344. My parser reads these row counts from the dumps.

No discrepancy with the notes. One path typo in `r3k-run.md` 1.6 (`crates/orchard/src/recovery/...`; the
files are under `crates/orchard/src/circuit/halo2/recovery/...`).

---------------------------------------------------------------------------------------------------
## 2. The theorem I stand behind (statement and hypotheses)

Setting. PAD_WORDS = 3072. A Policy of ladder 6-8~14-10 (recursive_k 3, query work 18) with N = 2^16 or
2^17, or the key-switch authorization Policy (ladder 4-7~12-11, query work 13, N = 2^13, 3,692 data
words). kb := first_block/128. rho := 1/(2^128 - 1).

Hypotheses, all of them:
(H1) Product experiment: (i) pi has the law of `Layout::visit` with ideal index draws up to the factor
     1 + 2^-34 and is independent of the rest; (ii) the scales are independent, uniform on F \ {0},
     independent of the rest; (iii) given both position sets, the field challenges are independent and
     uniform on F (x_0 uniform on F \ {0}). This is the conclusion of Proposition IND (ideal-hash model,
     honest prover, one proof, fresh independent seeds): INHERITED.
(H2) The row model of the BEEP opening (`r3k-rederive.md` 1.5 / section 3 table). I re-derived the table
     from the code (index arithmetic of `bind_low`, `basis.at`, `interleaved_evaluation_weights`); it is
     validated entrywise against the crate by the notes' models and by the replay of the executing prover
     (section 6.3).
(H3) Layout of the circuit as in the table of section 0 (data words measured, not pinned by a proof).

Statement (N = 2^16 and 2^17). For every position set of both trees,

    Pr[some unopened level-0 row has d_x <= 2]  <=  c_P rho + (1 + 2^-34) sum_{j=0..11} p_{11-j} Q_j,
    c_P = 13 + deg(A) + 60 (kb + kappa - 1) + 39 + 15 + 18 + 2,
    N = 2^16: deg(A) = 62 * 121 = 7,502, kappa = 84, Q_j = 262,106 C(1,466, j) rho^j;
    N = 2^17: deg(A) = 63 * 122 = 7,686, kappa = 86, Q_j = 524,250 C(1,982, j) rho^j;
    p_t = matching tail of section 3.3 (reserve 1,024 pads, 2,048 spendable, |K_mix| <= kappa).

(E_0 = {d_x <= 1} is contained in this event.) Statement (N = 2^13): Theorem KS, section 4.

Why these and not the numbers of `hyb-scope.md` / `r3k-circuits.md` section 3: same proof, but the simple
form (no E_D event, reserve 64 words, cap kappa = del - 24). Their form (E_D, reserve nu + 1 words, cap del,
(N) counted 14) is also valid and gives c_P larger by 1 and the same totals to three decimals.

---------------------------------------------------------------------------------------------------
## 3. Re-derivation for N = 2^16 and N = 2^17

### 3.1 `r3k-rederive.md` (N = 2^16), step by step

| step | verdict | what I checked |
|---|---|---|
| 1.3 law of pi, bias factor | CORRECT | partial Fisher-Yates per final lane; candidates 3,072 - 24 = 3,048; draws 128 per mixed block; (1 + rem/2^64) per draw |
| 1.5 / 3 row and lane tables | CORRECT | re-derived: pair index (16a + l) >> (f+1) = 2^(3-f) a + (l >> (f+1)), X_{u+v} = X_u X_v on disjoint bits; O_s lane vectors for L = 0..5. The tables do not depend on N or on the sample counts |
| Lemma P, Lemma T, Theorem R+ | CORRECT | induction on leading blocks; adaptivity of w_i; the auxiliary multiplier for a pad coordinate. Geometry-free |
| 5.1 a <= rank_U(nc) + 13 | CORRECT | claim recursion read at l.873-896, 981-987; <ext, G r> = 0 from `extend_weights` in characteristic 2 |
| (I0)-(I3), Proposition C | CORRECT | det K_L = (z + z')(1 + z z'); rest_L free of the chosen scalars of level >= L; g' multiplies the level-4 chosen scalars; (D3) is a nonzero polynomial: at x_5 = x_6 = 0 the three column functions are z rho, (1+z)^2 rho, z + z rho with rho = X_2(z), of degrees 3, 4, 3 and independent (my own argument, no sampling needed) |
| 6.2 (A): nonzero, degree 7,502 | CORRECT | 38 positional columns independent on a < 38 (distinct points, deg X_a = a); 25 challenge columns added by Lemma 4.4 (distinct degrees e 2^c a); 62 (2*16 + 6*8 + 6*4 + 6*2 + 5) |
| 7 (B7): nonzero for every position set, degree 21,180 | CORRECT | K' has 108 blocks, dim S' <= 35 + 66 = 101, span never exceeds 107 before the last row; 353 (2*16 + 2*8 + 3*4) |
| Lemma 5.1 (13 sources independent mod nc on U) | CORRECT | both stages; each of the 13 conditions of (C) is used once and is the right one (eps_{L+1} proportional to (1, z^2) resp. (1, X_2(z))) |
| Theorem F, Sigma*, |K_mix| <= 84 | CORRECT | the 28 x 24 matrix (X_k(beta_q)) has rank 24, so the 24 pad-block columns extend to a column basis of D1; no challenge condition needed |
| Lemma 5.2 (dim Lam_x <= 4; <= 1 outside E_D(x)) | CORRECT | eta kills e0 (x) g; one challenge index with c_i != 0 exists |
| 9.1-9.2 matching and union bound | CORRECT | Sigma is a partial transversal (reserve pads are their own clusters; matched coordinates in distinct clusters >= 1,024); union over (S, T) covers every K_mix with <= 84 blocks, so t(pi) is a function of pi alone |
| 9.3 numbers | CORRECT | my `match.py` reproduces all 14 values to the 4 printed decimals (p_11 = 2^-184.1242, p_14 = 2^-238.5676) |
| 10 composition, c_P = 28,769 | CORRECT | events of E_ch do not involve the 13 chosen scalars nor the scales; Vandermonde gives C(1,466, j) |

Things I tried in order to break it, without success: (a) a hidden use of independence between K_mix and
pi (there is none: the tail is for max over K_mix); (b) a positional exception in (A) or (B7) (both are
proved as polynomial identities over the field generated by the positions and the other points); (c) the
conditioning order in "delta_s given pi, positions, challenges" versus "delta_d given everything but 13
scalars" (T''_x is free of scales and of all batching scalars, so the product bound is legitimate);
(d) rows with d_x < 16 under forced positions: they exist (d_x = 15 when the level-1 row over x is opened,
since then e0 . R_x is in the view span and dim Lam_x = 1) and they meet the chain's prediction d_x >= 15
outside E_D with t = delta = 0 exactly.

### 3.2 N = 2^17 (not re-derived in any of the five notes; done here)

`r3k-circuits.md` section 3 evaluates the profile formula of `hyb-scope.md` and says so. I went through
`r3k-rederive.md` sections 3-10 for the N = 2^17 schedule (fold samples 6,6,6,6,6,5,5; 1,024 final words;
2^19 / 2^18 rows; 38 / 28 queries) and list every place where N or the sample counts enter:

* slice vectors: 2 + 6 + 6 + 6 + 6 = 26 challenge + 38 positional = 64; (A) on the words a < 64;
  deg(A) = 63 (2*16 + 6*8 + 6*4 + 6*2 + 6) = 63 * 122 = 7,686.
* block slices: 26 + 2 + (6 + 5 + 5) = 44 challenge + 66 positional = 110.
* chosen sources: unchanged (2 header pins; 2 points of each fold 0..3; 3 points of fold 4): 13. Lane
  tables, identities (I0)-(I3), Proposition C, (C) 39, (D2) 15, (D3) 18, G_5, g', (N) 13: unchanged
  (they concern lanes and the first points of each fold only).
* reserve: A0 = [0, 64) = pads [0, 1,024) suffices for the simple form (the 65th word is needed for E_D
  only); 128 pad words outside it; 2,048 spendable pads.
* K1: 28 level-1 points give rank 24 on the 24 pad blocks; |K_mix| <= 110 - 24 = 86.
* (B7): K' = [0,24) u [kb, kb + 86), 110 blocks, dim S' <= 110 - 7 = 103; degree 60 (kb + 85). Needs at
  least 86 mixed blocks (542 or more here) and 16 (kb + 85) < 2^14 (basis size of fold 2): holds.
* Q_j: k <= 1,940 + 13 + 16 = 1,969, so C(1,982, j); 524,250 unopened rows. Q_1 = 2^-98.05.
* dim Lam_x <= 4 unchanged; threshold t + delta >= 11 unchanged.

Nothing else changes. So the theorem of section 2 holds for N = 2^17 by the same proof: CORRECT (my
re-derivation; one reviewer). The values 41,794 / 27,094 / 20,554 of `r3k-circuits.md` and `hyb-scope.md`
are mine plus 1 (their (N) = 14).

### 3.3 Matching tails, recomputed (`review/match.py`, logs `match16.log`, `match17a.log`, `match17b.log`)

Own implementation written from the statement of `r3k-rederive.md` 9.2 (loose count, bound A only; log
factorials as float64 cumulative sums; not a certificate). log2 p_t:

| P, reserve, mixed blocks, cap | p_9 | p_10 | p_11 | notes' value for p_11 |
|---|---|---|---|---|
| 3,072, 1,024, 242, 84 | -148.4454 | -166.2157 | -184.1242 | rederive -184.1242; cert -184.12; circuits -184.12 |
| 3,072, 1,024, 270, 84 | -147.0192 | -164.6311 | -182.3809 | rederive -182.38; cert -182.39 |
| 3,072, 1,024, 406, 84 | -141.7057 | -158.7277 | -175.8873 | -175.89; -175.90 |
| 3,072, 1,024, 487, 84 | -139.3359 | -156.0951 | -172.9919 | -172.99; -173.01 |
| 3,072, 1,024, 488, 84 | -139.3091 | -156.0655 | -172.9592 | cert "any N = 2^16": -172.98 |
| 3,072, 1,024, 542, 86 | -137.9416 | -154.5465 | -171.2887 | (cert, reserve 1,040, cap 110: -167.34) |
| 3,072, 1,024, 787, 86 | -133.0796 | -149.1466 | -165.3507 | (cert: -161.42) |
| 3,072, 1,024, 896, 86 | -131.3873 | -147.2675 | -163.2847 | |
| 3,072, 1,040, 896, 110 | -128.1257 | -143.6464 | -159.3038 | circuits -159.30; cert -159.35 |

Every published value at 3,072 pads that I recomputed agrees to 0.05 bit or better; `r3k-cert`'s values are
slightly smaller than mine because it uses the exact count and min(A, B). `r3k-cert`'s exact-count
(Theorem U) and fixed-K values, and all its numbers at other pad counts, I did NOT recompute.

Key-switch authorization (`review/ksmatch.py`, Python Fractions, exact): log2 p_t = -11.7654, -24.9271,
-38.6345, -52.7442, -67.1725, -81.8646, -96.7820, -111.8961, **-127.1848**, -142.6308, -158.2199, -173.9404,
-189.7823, -205.7373 for t = 1..14: identical to `r3k-circuits.md` 5.4 in every printed digit.

Totals (`review/totals.py`, exact rationals, p_t rounded up by 0.01 bit): the table of section 0.

---------------------------------------------------------------------------------------------------
## 4. Theorem KS (key-switch authorization, N = 2^13): re-derived

| step of `r3k-circuits.md` 5.3 | verdict | remark |
|---|---|---|
| Step 1 monotonicity | CORRECT | quotient map is onto |
| Step 2 rank((V+B)G) <= rank_U(nc0 + B) + 8 | CORRECT | every row of fold index >= 4 (including coefficient rows of folds 4..6, with any weights) is e0 (x) (functional of m_4); the 8 are c0_f, c1_f, f = 0..3 |
| Step 3 Lemma KS-1 (6 sources) | CORRECT | stage 1 of Lemma 5.1 with an arbitrary e0 (x) g term; restriction to the words a < 80 (pad words) |
| Step 4 Theorem F' | CORRECT | needs only all lanes of A0 and one coordinate of every other word of U |
| Step 5 lane lemma | CORRECT | dim <= (2 + 1) header, (3 + 1) folds 0 and 1, 3 fold 2, 2 fold 3 |
| Step 6 one graph | CORRECT | 111 + 232 left vertices, 1,776 right; no block sets at all, so point (ii) of the review list does not arise for this circuit |
| Step 7, 8 | CORRECT | the identities E = z O, kappa = B O for levels 0..2 hold modulo nc0 (the rows used in (I0) are header rows and DEEP rows of folds 0, 1) |
| (c): c_K = 7 + 79 * 107 + 18 + 9 = 8,487 | CORRECT | 79 (2*16 + 5*8 + 5*4 + 5*2 + 5) = 8,453 |
| 5.4 tail formula and values | CORRECT | reserved candidates per lane 1,296 - 10 or - 11, so <= 1,286; values reproduced exactly |
| bound 2^-114.94 | CORRECT | 8,487 rho = 2^-114.949; matching part 2^-127.17 |

The row table for 5 samples per fold is the same table (it does not depend on sample counts); the
statement "inherited, not re-derived symbol by symbol" in the note's gap list can be dropped on my
reading. Remaining qualifier: PROVED-MOD Proposition IND, paper, two readers (author and me).

Scope of Theorem KS as I confirm it: P = 3,072 only. The note's values at other pad counts (2,816: 2^-108.92;
2,432 with E_D) are evaluations of the same formula that I did not recompute.

---------------------------------------------------------------------------------------------------
## 5. Verdict per note

### 5.1 `r3k-rederive.md`
Theorem (G16, 3,072 pads): **CORRECT.** By-product table 10.4 (other N = 2^16 data sizes): CORRECT
(recomputed: 27,089 / 18,929 / 14,069 and tails). Section 11 (model against prover): not re-run; my exact
rank code agrees with the harness on its 4 dumps (section 6).

### 5.2 `r3k-circuits.md`
* Sections 1, 2 (enumeration, layout): CORRECT as far as checked (profiles read in code; layout
  recomputed; data words from its log). "Proof-size delta 0 bytes" is argued there and measured in
  `r3k-run.md` 3.4 (no change beyond multiproof spread).
* Section 3 (seven circuits): the numbers are CORRECT; the note itself says the transfer is inherited. With
  section 3.2 above the transfer is now re-derived. **CORRECT WITH REPAIR**: replace "INHERITED, one author"
  by the simple-form theorem of section 2 (c_P one smaller; no E_D; reserve 1,024).
* Section 4 (smallest pad counts): NOT CHECKED beyond 3,072. One caution: the argument "|K_mix| <= del - 24"
  and K' use P/128 pad blocks; at other pad counts kappa and kmax change, and the rank-on-pad-blocks
  argument needs P/128 <= 28. The note uses the cap del, which is safe.
* Section 5 Theorem KS: **CORRECT** (section 4 above).
* Section 5.1 dimension count: labelled heuristic by the note; not a proof; not used.

### 5.3 `r3k-cert.md`
* Lemmas 1-4, Theorem U, Theorem X: CORRECT (read; the loose-count values recomputed, section 3.3).
* Corollary FIX: **CORRECT** given (H1). Conditioning on omega leaves the law of pi unchanged, and the law
  of def(pi, K) is the same for every K of one size. It does contradict the "(M2)" requirement of
  `hybrid.md` section 10 / `hyb-scope.md` 4.4; the requirement was stronger than needed. No number in my
  table uses it.
* Section 0 item 1, last line, and section 7 ("key-switch authorization: no level-0 bound follows"):
  true for Theorem L0+, **superseded** by Theorem KS, which uses another graph (reserve 1,296, all 232 mixed
  words, no block vertices). Repair: cross-reference.
* 2,048-pad statements (kappa = 92, p_14 <= 2^-107.09): NOT CHECKED. Remark: the cap del - 16 that the note
  calls inherited follows from the argument of `r3k-rederive.md` section 8 (28 points, 16 pad blocks).
  Nobody claims tier 1 at 2,048 pads, and neither do I.

### 5.4 `r3k-run.md`
Measurement only, and it says so. Point (v) of the review list: the replay is NOT a model compared with
itself. `experiment4.rs` / `experiment5.rs` re-run the crate's `commit_salted`, `bind`, `prove` on
iota(D) and G e_j + iota(D) with recorded sampled strings and compare the differences with the harness'
functional matrix; the mixer list comes from the crate's own `Layout::visit` (`mask_access.rs`). Limits,
all stated in the note: the harness functionals use the crate's `NovelBasis::at` and `bind_low`; the claim
is synthetic; `mx.c` descends from earlier models; "all committed rows against the harness encoder" is
crate against crate. Two open remarks of the note can be closed:
* "(K0) is 13 of 14 with gamma_0 := 0": that is the maximum, not one short. The claim recursion puts c0_6 in
  span(nc, the other 13 coefficient rows, ext_s(q)) for every challenge value (`r3k-rederive.md` 5.1); with
  gamma_0 = 0 the ext term is absent. No theorem of this round uses (K0).
* "O-rows modulo nc 12 of 13 on ks13 forced alias0 / fibre": Lemma 5.1 is not claimed for N = 2^13;
  Theorem KS uses only the 6 sources of levels 0..2 modulo nc0 + B. Not a counterexample to anything
  claimed. I did not identify the dependent source.

### 5.5 `r3k-tier2.md` (light review)
* Parameters (rows, queries, hidden leaves, view rows, challenge counts): agree with section 1.
* Lemma K / KP / Theorem PF at the real geometry: the arguments use pad words 0 and 1 only; delta_0
  arithmetic recomputed (C(2^18,2), C(2^19,2), C(2^13,2) times 2^-886.63 = 2^-851.6, 2^-849.6, 2^-861.6).
  CORRECT as read.
* One number recomputed by hand: fallback, N = 2^16, Q = 2^64, position-bound: Q (6 + 1 + 18 + 4,097 + 2^20 +
  131,044)/2^256 = 2^-171.83. Agrees.
* Path form eps_conv': read; no flaw found; one author plus this reading.
* Lean (point (vi)): `lake build` passes (6,705 jobs, exit 0; `review/lake.log`); no `sorry`, `admit`,
  `native_decide` or `axiom` in `HinokiZK/*.lean` (the only hits for "sorry" are comment lines saying there
  is none); 103 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`. I read the statements
  of `hit_count_pt`, `leafHiding_pt_abs`, `hybrid_point`, `hybrid_mixed`, `hybrid_mixed_position_bound`,
  `hybrid_mixed_position_free`, `hybrid_mixed_linear_position_bound`, `hybrid_mixed_linear_position_free`:
  they say what the note says (counting statements about an abstract oracle model; hypothesis on the
  unsalted leaves only; the linear versions assume excess >= d for EVERY hidden unsalted row). They do not
  say anything about Hinoki's matrices, Fiat-Shamir, PRG or tier 1; the file header says so.
  Precision of the claim: the 72 `stated_*` / `meas_*` theorems prove integer-exponent brackets
  (for example `< 1 / 2^171`, `< 1 / 2^107`), not the two-decimal values of the note's tables; those come
  from `nums.py`.
* Process remark: `HinokiZK.lean` is modified and `HinokiZK/HybridReal.lean` is untracked in the
  repository working tree (made by the tier-2 task, not by me).

---------------------------------------------------------------------------------------------------
## 6. My exact rank computations (`review/rk.c`)

Own GF(2^128) arithmetic (carry-less multiply, reduction by x^128 = x^7 + x^2 + x + 1, self-tested against a
bit-serial multiplier and by a * a^-1 = 1 on 2,000 random elements), own Gaussian elimination. Input: the
harness dump of a real transcript (matrix V G of the crate's functional path, probe rows R_x G). It
recomputes rank(V G) and, for every level-0 probe row, d_x = rank[V G; R_x G] - rank(V G) exactly, and
compares with the harness verdict (which uses 17 random kernel vectors).

### 6.1 Existing dumps of the other notes

| dump | N, pads | exact rank(V G) | harness | probes: exact d_x | disagreements |
|---|---|---|---|---|---|
| `circuits/dump/ks3072/..._s7301_t0.bin` | 2^13, 3,072 | 1,294 | 1,294 | 78 rows, all 16 | 0 |
| `rederive/dump/..._s7101_t0.bin` | 2^16, 3,072 | 1,158 | 1,158 | 56 rows, all 16 | 0 |
| `rederive/dump/..._s7102_t0.bin` | 2^16, 3,072 | 1,158 | 1,158 | 56 rows, all 16 | 0 |
| `rederive/dump/..._s7102_t1.bin` | 2^16, 3,072 | 1,158 | 1,158 | 56 rows, all 16 | 0 |

| `rederive/dump_replay/..._s7103_t0.bin` | 2^16, 3,072 | 1,158 | 1,158 | 52 rows, all 16 | 0 |
| `circuits/dump/ks2048/..._s7401_t0.bin` | 2^13, 2,048 (today's constant) | 1,274 | 1,274 | 85 rows, all 15 | 0 |

(log `review/rk_existing.log`.)

### 6.2 New transcripts of mine through the real prover at 3,072 pads

Harness binary `r3k/run/tgt-h3072` (crate sources with the one constant changed), mode `x5-run`, new seeds.
N = 2^17 had only one forced variant ("low") in `r3k-run.md`; I added seven. Harness verdict on ALL
unopened level-0 rows (logs `review/h_ksv17.log`, `review/h_pay16.log`):

| geometry, seed | variant | a | level-0 d_x histogram (all unopened rows) |
|---|---|---|---|
| key-switch validity (114,581; 2^17), 8811 | honest | 1,816 | 16: 524,250 |
| | alias0 | 1,816 | 15: 5; 16: rest |
| | alias1 | 1,750 | 15: 986; 16: rest |
| | fibre | 1,816 | 15: 5; 16: rest |
| | coset | 1,815 | 15: 7; 16: rest |
| | block | 1,812 | 16: all |
| | octet | 1,812 | 16: all |
| payment first key (62,280; 2^16), 8812 | honest | 1,403 | 16: 262,106 |
| | alias0 | 1,403 | 15: 5 |
| | octet, block, low0 | 1,399 | 16: all |
| | rnd7of8+l1 | 1,403 | 15: 133 |
| | lo15of16+l1 | 1,365 | 15: 90 |

Minimum 15, class S empty at level 0, in every run. (Level 1 shows class-S rows under forced sets, as
`r3k-run.md` reports; level 1 keeps its salts.)

Exact recomputation with `rk` on these dumps:

| dump | exact rank(V G) | harness | probes: exact d_x | disagreements |
|---|---|---|---|---|
| ksv17 honest | 1,816 | 1,816 | 80 rows, all 16 | 0 |
| ksv17 alias0 | 1,816 | 1,816 | 15: 5; 16: 43 | 0 |
| ksv17 alias1 | 1,750 | 1,750 | 15: 66; 16: 6 | 0 |
| ksv17 coset | 1,815 | 1,815 | 15: 7; 16: 63 | 0 |
| pay16 alias0 | 1,403 | 1,403 | 15: 5; 16: 43 | 0 |
| pay16 rnd7of8+l1 | 1,403 | 1,403 | 15: 65; 16: 16 | 0 |

(The harness chooses its probe rows among the low-rank rows, which is why the 15s are over-represented.)

### 6.3 What these runs are and are not
They are the real prover (crate code, scratch build), real `Layout::visit`, forced positions by a
programmed oracle. They confirm (a) the harness' rank verdicts by an independent exact elimination, (b) the
chain's prediction for the forced sets: d_x >= 15 outside E_D when t = delta = 0, with equality exactly on
rows whose folded value is in the view. They are not a model of mine built from the row table; the
table-level checks (nc rows from closed forms against the crate's matrix, Lemma 5.1 = 13, Theorem F
equality) are those of `r3k-rederive.md` section 11 (N = 2^16) and `r3k-circuits.md` section 6 (N = 2^13),
which I did not repeat. **For N = 2^17 no table-level model check exists in any note** (only `mx.c`
row-by-row agreement and the `l0plus` object ranks in `r3k-run.md` 3.3); my confirmation of N = 2^17 rests
on the paper re-derivation of section 3.2 plus the rank runs above.

### 6.4 Summary of the rank runs
12 dumps (3 geometries at 3,072 pads, one at 2,048), 11 of them at 3,072 pads: exact rank(V G) equals the
harness value on all 12; exact d_x equals the harness value on all 782 unopened level-0 probe rows; minimum
exact d_x at 3,072 pads: 15. The dumps I did not pass through `rk` (ksv17 fibre / block / octet, pay16
honest / block / octet / low0 / lo15of16+l1) were deleted to free disk space; their harness verdicts are in
the logs.

---------------------------------------------------------------------------------------------------
## 7. The six review questions

(i) Statements proved for the stand-in and silently reused. None found in `r3k-rederive.md` (every lemma
    is restated for G16). `r3k-circuits.md` section 3 reuses the profile form for N = 2^16 / 2^17 and says
    so; closed by section 3.2. Theorem KS reuses the lane table and the coefficient-row display; both are
    N-independent (section 4). Stale inherited statements: `hybrid.md` section 10 item 2 quotes a zero
    region of 32,512 words at 3,072 pads (correct: 31,488); `hybrid.md` section 6 and `hyb-scope.md` say
    "key-switch authorization: none" at 3,072 pads (superseded by Theorem KS); `hybrid.md` (M2)
    (superseded by Corollary FIX and, independently, by the union over all K_mix).
(ii) Reserve / admissible block set depending on positions. The reserve is the fixed prefix of 64 (65, 81)
    words. K_mix depends on positions and challenges; every published tail at 3,072 pads is for the
    maximum over all K_mix of at most kappa blocks, a function of pi alone. Covered. Theorem KS has no
    block set.
(iii) Degree counts that scale with N or the pad count. deg(A) = (nu - 1)(...) with nu = 63 / 64 / 80;
    deg(B7) = 60 (kb + kappa - 1), which grows with the zero region (largest: IronwoodJoinSplit<5>,
    34,020). Both are in c_P per circuit. Worst case over ALL data sizes of the ladder at N = 2^17 with at
    least 86 mixed blocks: c_P <= 7,773 + 60 * 1,023 = 69,153, i.e. 2^-111.92; N = 2^16: <= 7,589 + 60 * 511 =
    38,249, i.e. 2^-112.78. So the conclusion "below 2^-100" does not hinge on the measured data sizes,
    as long as N stays 2^16 or 2^17, the circuit has at least 84 / 86 mixed blocks, and the matching tail
    is as certified (`r3k-cert` covers up to 488 / 1,000 mixed blocks; I recomputed 488).
(iv) Constants on which the notes differ. (N): 13 (rederive) against 14 (circuits, hyb-scope): c_P differs
    by 1. Cap on K_mix: 84 / 86 (rederive, this note) against del = 108 / 110 (circuits, cert). Reserve at
    N = 2^17: 1,040 (circuits, cert) against 1,024 (simple form). Thresholds: p_11 alone (rederive) against
    p_14 + Pr[E_D] p_11 (circuits, cert). Bias factor: 1 + 2^-37.5, 1 + 2^-35, 1 + 2^-34. None changes a
    total in the third decimal.
(v) Model against itself: no (section 5.4).
(vi) Lean: section 5.5.

---------------------------------------------------------------------------------------------------
## 8. Smallest change, limits, and what to do with the result

* No obstruction remains at 3,072 pads for the eight pinned circuits; no reserve-rule or mixer-rule change
  is needed. (Smallest pad count for all eight according to `r3k-circuits` / `r3k-cert`: 2,944; not
  re-verified by me.)
* Limits to keep in view: payment first key is 184 words below the N = 2^17 threshold at 3,072 pads; a
  circuit that changes N or its data size needs its row of the table recomputed (cheap); N = 2^18 circuits
  and key-switch authorization above 4,480 pads have no bound; `PAD_WORDS` is not bound into the frame or
  the key digest (`r3k-run.md` 1.4), so a 2,048-pad proof and a 3,072-pad verifier are separated only by
  the opening equations.
* Open for the criterion as a whole: Proposition IND (inherited, ideal-hash model), machine checking, A4
  for the absolute tier-2 form, the implementation of the hybrid.

---------------------------------------------------------------------------------------------------
## 9. Files (`/tmp/claude-0/s/819529963963/scratchpad/r3k/review/`)

| file | content |
|---|---|
| `match.py`, `match16.log`, `match17a.log`, `match17b.log` | matching union bound, own code, seven circuits |
| `ksmatch.py` | exact rational tail for Theorem KS |
| `totals.py` | totals of section 0 in exact rationals |
| `rk.c`, `rk` | exact rank checker; `rk_existing.log`, `rk17_*.log`, `rk16_*.log` |
| `h_ksv17.log`, `h_pay16.log`, `dump17/`, `dump16/` | my real-prover runs at 3,072 pads and their dumps |
| `lake.log` | `lake build` output |
