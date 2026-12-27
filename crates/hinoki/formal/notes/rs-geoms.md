# rs-geoms: the rank statement (CV) for the other seven circuits, PAD_WORDS = 3,072

Line "geoms" of the round "Prove the rank statement". Scope: the eight pinned geometries at 3,072 pads
(the 30,916 case is re-done only as the reference instance of the same parametrised proof). Nothing under
`crates/hinoki/src` was modified; no Lean, no docs, no commits. All code and logs:
`/tmp/claude-0/s/819529963963/scratchpad/rs/geoms/`.

Status words: PROVED (complete argument here, or cited with the place), INHERITED (proved in
`formal/notes/r3k-rederive.md` or `cv-rank.md`, which I re-read; I say what I re-derived for the new
parameters), HYPOTHESIS (named, not proved), RUN (exact computation with my own code).

---------------------------------------------------------------------------------------------------
## 0. Verdict

The statement is, for each circuit, in the product experiment (section 2):

    eps_rank := Pr[ rank(V G) != rank_U(nc) + 13 ]      (equivalently (CV) fails; cv-rank.md section 1)

over the mixer selection pi, the scales and the field challenges, for FIXED position sets.

| circuit | N | data | (a) every position set, current rules | (b) current rules, positional hypothesis | (c) mixer never selects reserve pads (rule change), every position set |
|---|---|---|---|---|---|
| IronwoodJoinSplit<2> | 2^16 | 30,916 | 2^-17.12 | d_pos >= 7: 2^-110.48 | 2^-113.21 |
| OrchardRecovery | 2^16 | 34,525 | 2^-17.12 | d_pos >= 7: 2^-110.60 | 2^-113.30 |
| SaplingRecovery | 2^16 | 51,931 | 2^-17.12 | d_pos >= 7: 2^-111.28 | 2^-113.83 |
| payment, first key | 2^16 | 62,280 | 2^-17.12 | d_pos >= 7: 2^-111.79 | 2^-114.27 |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | 2^-16.87 | d_pos >= 7: 2^-109.49 | 2^-112.65 |
| payment, second key | 2^17 | 100,656 | 2^-16.87 | d_pos >= 7: 2^-107.86; d_pos >= 8: 2^-110.57 | 2^-113.28 |
| key-switch validity | 2^17 | 114,581 | 2^-16.87 | d_pos >= 7: 2^-106.72; d_pos >= 8: 2^-111.12 | 2^-113.68 |
| key-switch authorization | 2^13 | 3,692 | 2^-12.81, under H51(pos) | H51(pos) and HW_7(pos): 2^-103.21; HW_8: 2^-109.94 | 2^-110.90, under H51(pos) |

* Column (a) is new and is a theorem for every position set for the seven circuits of N = 2^16, 2^17
  (Theorem U, section 5). It is what the present proof technique gives without any positional
  hypothesis; the whole bound is one event of the mixer: "one of at most 8 * 84 (resp. 8 * 86) designated
  mixed words has all its 16 pads in the reserve".
* Column (b) is the analogue of the 30,916 theorem of `cv-rank.md` (Theorem C, section 6): same kind of
  positional hypothesis (d_pos of that geometry >= d), same kind of mixer tail. The 2^-100 target is met
  for all seven large circuits under d_pos >= 7. The hypothesis is NOT proved for all position sets
  (gap G1, unchanged); it is certified by exact computation for 20 random position sets per geometry
  (d_pos >= 8, section 9.4).
* Column (c) is a theorem for every position set if the public mixer rule is changed so that the pads of
  the reserve are never selected (Theorem R, section 7; e.g. the uniform rule "select only pads >= 1,280",
  which serves all eight circuits). This is a change of public rules and is stated as such.
* N = 2^13 is different (section 8): the block-level second stage is impossible (53 blocks, 130 block
  slices), all 232 mixed words must be covered, and Lemma 5.1 of r3k-rederive cannot be carried over
  (its condition (B7) is void). I could not prove the replacement for every position set. It is replaced
  by two decidable, challenge-free positional hypotheses H51(pos), HW_d(pos), each certifiable by one
  exact rank computation, plus a generic-rank (Schwartz-Zippel) argument with an explicit degree
  (132,780). So at 2^13 nothing is unconditional.
* All statements are in the product experiment; the reduction of the real protocol to it (Proposition
  IND) and the reductions from (CV)-rank to the zero-knowledge statement (Theorem RED, SZ', (O')) belong
  to other lines and are not touched. My bounds do not depend on q or on the target (q = 0 allowed).

---------------------------------------------------------------------------------------------------
## 1. Geometry, from the code

`Policy` values were obtained by RUNNING the crate's own `Policy::new` at 3,072 pads through the existing
harness (`cv/geoms/tgt/release/hinoki-rank-experiment mode=x4-policy`), and the layout by reading
`compact_mask.rs` `Layout::visit` (first_block = start - start % 128, start = N - data). Profiles:
N = 2^16: packed_log 16, rates 6,8, slacks 14,10, query work 18; N = 2^17: packed_log 17, same; N = 2^13:
packed_log 13, rates 4,7, slacks 12,11, query work (grinding) 13.

Index j = 128 k + 16 l' + l (block k, level-1 lane l' < 8, level-0 lane l < 16), word a = 8k + l'.
Pads [0, 3,072) = words [0,192) = blocks [0,24). kb := first_block/128. Zero region: blocks [24, kb)
(Z = kb - 24). Mixed blocks [kb, NB), B = NB - kb. U = pads u mixed coordinates, K_U = [0,24) u [kb, NB).

| circuit | N | data | start | first_block | kb | Z | B | NB | level-0 queries x lanes | level-1 queries x lanes | fold samples s_0..s_6 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| key-switch authorization | 2^13 | 3,692 | 4,500 | 4,480 | 35 | 11 | 29 | 64 | 58 x 16 (2^13 rows) | 33 x 8 (2^13 rows) | 5,5,5,5,5,5,5 |
| IronwoodJoinSplit<2> | 2^16 | 30,916 | 34,620 | 34,560 | 270 | 246 | 242 | 512 | 38 x 16 (2^18 rows) | 28 x 8 (2^17 rows) | 6,6,6,5,5,5,5 |
| OrchardRecovery | 2^16 | 34,525 | 31,011 | 30,976 | 242 | 218 | 270 | 512 | same | same | same |
| SaplingRecovery | 2^16 | 51,931 | 13,605 | 13,568 | 106 | 82 | 406 | 512 | same | same | same |
| payment, first key | 2^16 | 62,280 | 3,256 | 3,200 | 25 | 1 | 487 | 512 | same | same | same |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | 61,740 | 61,696 | 482 | 458 | 542 | 1,024 | 38 x 16 (2^19 rows) | 28 x 8 (2^18 rows) | 6,6,6,6,6,5,5 |
| payment, second key | 2^17 | 100,656 | 30,416 | 30,336 | 237 | 213 | 787 | 1,024 | same | same | same |
| key-switch validity | 2^17 | 114,581 | 16,491 | 16,384 | 128 | 104 | 896 | 1,024 | same | same | same |

View rows (same table as cv-rank.md section 1 with these counts; my model builds every row as
(lane vector in F^16) (x) (lane' vector in F^8) (x) (block slice) or as a final word, and agrees with the
executing prover entry by entry at all three N, section 9.1):
n = 2 (header) + sum_f (2 s_f + 2) (DEEP pairs and the two coefficients of each fold) + 2 (level-1 pins)
+ 16 Q0 + NB (final message) + 8 Q1.

Message-space kernel k* = Q1 + s_6 + Z + 1: the identities valid for every message are (L1) one per
opened level-1 row, (D6) one per fold-6 DEEP point, (Z) one per zero-region final word (cv-rank.md
section 1; they hold verbatim for every N), plus the claim relation lambda_claim. Pad-rank target:
rank(V G) = n - k* for generic positions, and in general rank(V G) = rank_U(nc) + 13.

| circuit | n rows | view_count (n - Q1) | k* | target n - k* | nu | nu7 | reserve | block slices (challenge + positional) | kappa |
|---|---|---|---|---|---|---|---|---|---|
| key-switch authorization | 1,344 | 1,311 | 50 | 1,294 | 80 | 75 | 1,245 | 39 + 91 = 130 | (all 29 blocks) |
| 30,916 | 1,438 | 1,410 | 280 | 1,158 | 63 | 58 | 973 | 42 + 66 = 108 | 84 |
| 34,525 | 1,438 | 1,410 | 252 | 1,186 | 63 | 58 | 973 | 108 | 84 |
| 51,931 | 1,438 | 1,410 | 116 | 1,322 | 63 | 58 | 973 | 108 | 84 |
| 62,280 | 1,438 | 1,410 | 35 | 1,403 | 63 | 58 | 973 | 108 | 84 |
| 69,332 | 1,954 | 1,926 | 492 | 1,462 | 64 | 58 | 982 | 44 + 66 = 110 | 86 |
| 100,656 | 1,954 | 1,926 | 247 | 1,707 | 64 | 58 | 982 | 110 | 86 |
| 114,581 | 1,954 | 1,926 | 138 | 1,816 | 64 | 58 | 982 | 110 | 86 |

nu := Q0 + 2 + s_0 + s_1 + s_2 + s_3 (stage-1 slice vectors: positional, header, folds 0..3),
nu7 := nu - s_3, reserve R0 := {16a + l : a < nu, l in {0, 8..15}} u {16a + l : a < nu7, 1 <= l <= 7},
|R0| = 9 nu + 7 nu7. Challenge block slices: 2 (header, c = 8), s_0 (c = 8), s_1 (c = 32), s_2 (c = 16),
s_3 (c = 8), 2 (level-1 pins, c = 8), s_4 (c = 4), s_5 (c = 2), s_6 (c = 1): b_i(k) = X_{c_i k}(zeta_i).
Positional block slices: V'_p(k) = X_{8k}(alpha_p) (Q0) and V_q(k) = X_k(beta_q) (Q1). nsl := their number,
kappa := nsl - 24. Sum of the c_i: 443 (2^16), 455 (2^17).

Pads outside R0: rho = 3,072 - |R0| = 2,099 / 2,090 / 1,827. Reserved candidates of a final lane:
at most s = 966 / 975 / 1,236 of its 3,048 candidates (computed exactly in `tails.c`, the maximum over
the 128 lanes).

---------------------------------------------------------------------------------------------------
## 2. Experiment, hypotheses, what is inherited

**Product experiment** (the conclusion of Proposition IND; INHERITED from the other line, not re-proved).
(i) pi has the law of `Layout::visit`: per final lane a partial Fisher-Yates draw; against the ideal law
(independent uniform injections of the B positions of each lane into its 3,048 candidates) the
likelihood ratio is at most exp(128 B * 3,048 / 2^64) =: 1 + beta, beta = 2^-40.6 (2^13), 2^-37.5 ..
2^-36.5 (2^16), 2^-36.3 .. 2^-35.6 (2^17) (same derivation as r3k-rederive 1.3 with 128 B draws). (ii) The
scales are independent uniform on F \ {0}. (iii) Given the position sets, the field challenges are
independent and uniform on F, x_0 uniform on F \ {0}. (i), (ii), (iii) independent. rho_F := 1/(2^128 - 1).

**T** := span(nc rows) + span(O_s, s in S*), S* the 13 chosen sources (2 header pins; first two DEEP points
of folds 0..3; first three of fold 4), exactly as in r3k-rederive section 2. This needs s_f >= 2 (f <= 3),
s_4 >= 3: true for all eight.

**The chain** (cv-rank.md section 2), valid verbatim for all N:

    rank(V G) <= rank_U(nc) + 13                         (INHERITED 5.1; all challenge values)
    rank(V G) >= rank(T G) - delta_d                     (INHERITED Proposition C; needs (D2), (D3), D_s != 0, G_5 != 0, g' != 0)
    rank(T G) >= rank(T restricted to Sigma) - delta_s   (INHERITED Theorem R+; Sigma a partial transversal, function of (pi, positions, challenges))
    rank(T restricted to Sigma) = rank_U(T)              (THIS NOTE: Theorem F + a matching design)
    rank_U(T) = rank_U(nc) + 13                          (INHERITED Lemma 5.1 for 2^16, 2^17; HYPOTHESIS H51 at 2^13)

What "inherited" means here. Lemma P, Lemma T, Theorem R+ do not depend on the geometry. Proposition C
and the identities 5.1 to 5.3 of r3k-rederive are statements about the fold recursion in
`prove_or_verify`, which is the same code path for every N; my model computes the coefficient rows from
the weight recursion and they agree with the executing prover at N = 2^13, 2^16, 2^17 (9.1), and
rank(V G) = rank(T G) in every run. Lemma 5.1 uses the geometry through (A) and (B7) only; I re-derived
both for the new parameters (section 3). I did not re-prove Proposition C; it is used as stated there.

---------------------------------------------------------------------------------------------------
## 3. Challenge conditions and their degrees, per geometry

All are nonzero polynomial conditions for every position set, by Lemma 4.4 of r3k-rederive (a vector of
polynomials of pairwise distinct degrees is not in a fixed proper subspace identically).

* (N): x_g not in {0,1}, g = 0..6: 13 rho_F.
* (A): the nu stage-1 slice vectors (Q0 positional X_a(alpha_p); 2 header X_a(z^16); s_0 of X_a(z^8); s_1 of
  X_{4a}(z); s_2 of X_{2a}(z); s_3 of X_a(z)) are independent on the words [0, nu). Proof as r3k 6.2: the Q0
  positional columns are independent on [0, Q0) (distinct points, deg X_a = a); the others are added one
  at a time (entries of distinct degrees, span so far of dimension < nu). In the variables z^16, z^8
  (bijections, r3k 6.3): degree <= (nu - 1)(2 + s_0 + 4 s_1 + 2 s_2 + s_3).
* (A7): the nu7 slice vectors other than the fold-3 ones are independent on [0, nu7):
  degree <= (nu7 - 1)(2 + s_0 + 4 s_1 + 2 s_2).
* (B7) (2^16, 2^17 only): on K' := [0,24) u [kb, kb + kappa) (nsl blocks, largest kb + kappa - 1) the 7
  block slices of the chosen fold-2, fold-3, fold-4 points are independent modulo the span S' of the
  other nsl - 7 block slices. Degree <= 60 (kb + kappa - 1) (60 = 2*16 + 2*8 + 3*4). Needs B >= kappa: true
  (B >= 242). At 2^13: |K_U| = 53 < 130, (B7) cannot hold; see section 8.
* (C) 13 conditions of degree 3: 39. (D2) 15. (D3) 18. G_5 != 0, g' != 0: 2. (Geometry-free, INHERITED.)

| | 2^13 | 2^16 | 2^17 |
|---|---|---|---|
| deg (A) | 79 * 42 = 3,318 | 62 * 49 = 3,038 | 63 * 50 = 3,150 |
| deg (A7) | 74 * 37 = 2,738 | 57 * 44 = 2,508 | 57 * 44 = 2,508 |
| deg (B7) | n/a | 60 (kb + 83): 21,180 / 19,500 / 11,340 / 6,480 | 60 (kb + 85): 34,020 / 19,320 / 12,780 |
| c_E = 13 + (A) + (B7) + 39 + 15 + 18 + 2 | n/a | 24,305 / 22,625 / 14,465 / 9,605 | 37,257 / 22,557 / 16,017 |
| Theorem R+ (rank <= n - 1) | 1,343 | 1,437 | 1,953 |
| Proposition C | 13 | 13 | 13 |
| c_U := c_E + (A7) + (n - 1) + 13 | n/a | 28,263 / 26,583 / 18,423 / 13,563 | 41,731 / 27,031 / 20,491 |

(c_E for 30,916 equals the 24,305 of cv-rank.md; for the other 2^16 sizes it is the 27,089 / 18,929 /
14,069 of r3k 10.4 with the substitution 6.3, i.e. minus 4,464.)

---------------------------------------------------------------------------------------------------
## 4. Stage 1 and Theorem F (all N)

**Lemma S1** (cv-rank.md section 3; PROVED there for nu = 63, nu7 = 58; the proof uses only that the
fold-3 lane vectors lie in eps_0 (x) eps_1 (x) eps_2 (x) F^2, (A) on [0,nu), (A7) on [0,nu7), and (N)).
Assume (N), (A), (A7). If f in T vanishes on R0, then f = e0 (x) g on U for a functional g of m_4, and
g(a) = 0 for the words a < nu.

**Structure of g** (cv-rank.md 5.1; the table of r3k section 3; geometry-free). For each lane l' and each
block k of K_U:

    g(8k + l') = sum_i tau_i[l'] b_i(k) + pos_{l'}(k) + e1[l'] h(k),

i over the challenge block slices, tau_i in F^8, pos_{l'} in P := span of the positional block slices,
h a function on K_U (final words). Hence for every functional psi on F^8 with psi(e1) = 0, the function
k -> sum_{l'} psi_{l'} g(8k + l') is an element of **D1 := span of all nsl block slices, as functions on K_U**.

"Covered": a word is covered by a coordinate set Sigma if one of its 16 coordinates is in Sigma.

**Theorem F** (PROVED). Assume (N), (A), (A7). Let K1 be a set of blocks of K_U such that restriction
D1 -> F^K1 is injective (K1 contains a column basis of the block-slice matrix). Let Sigma contain R0 and
be such that (1) every word of every block of K1 is covered, (2) every block of K_U has a covered word.
Then every f in T that vanishes on Sigma vanishes on U; i.e. rank(T restricted to Sigma) = rank_U(T).

Proof. Lemma S1: f = e0 (x) g; e0 has no zero entry ((N)), so g vanishes at every covered word. Let
psi(e1) = 0. u_psi := (psi (x) id) g is in D1 and vanishes on K1 by (1); by injectivity u_psi = 0 on K_U.
So for each block k of K_U, g(8k + .) is annihilated by every psi orthogonal to e1: it is a multiple of
e1. It vanishes at a covered word (2) and e1 has no zero entry: g(8k + .) = 0. QED

Remarks. (i) Compared with Theorem M of cv-rank.md, no independence of the challenge slices modulo P is
needed: K1 is allowed to depend on the challenges. This is what removes the positional hypothesis from
column (a). (ii) rank(P on the pad blocks [0,24)) = 24 for every position set when Q1 >= 24: the level-1
slices (X_k(beta_q))_{k<24} at Q1 >= 24 distinct points have rank 24 (deg X_k = k). So a column basis can
be taken as [0,24) u K_mix with K_mix a set of at most kappa = nsl - 24 mixed blocks.

---------------------------------------------------------------------------------------------------
## 5. Theorem U: every position set, current rules (N = 2^16, 2^17)

**Design.** Given (positions, challenges): K_mix := a set of at most kappa mixed blocks such that
[0,24) u K_mix contains a column basis of D1 (e.g. greedy in increasing block order). It does not depend
on pi. Bipartite graph H(pi, K_mix): left vertices = the pad words a in [nu, 192) (each joined to its own
16 pads, none in R0), the 8 |K_mix| words of K_mix (joined to the pads pi(16a + l) not in R0), one block
vertex for each mixed block outside K_mix (joined to the pads pi(j) not in R0, j in the block). Right:
the rho pads outside R0. If all left vertices can be matched: Sigma := R0 u {matched pad of each pad
word} u {the matched coordinate of each word and block vertex}. Sigma has one coordinate in each of
pairwise distinct clusters: a partial transversal. Covered: pad words < nu through lane 0 (in R0), pad
words >= nu through their matched pad, all words of K_mix, one word of every other mixed block. Theorem F
applies with K1 = [0,24) u K_mix.

**Matching tail** (PROVED, ideal law; the argument of cv-rank.md section 4 with block vertices). No
left-saturating matching iff some left set S has |N(S)| < |S|; an inclusion-minimal one has
|N(S)| = |S| - 1 and every vertex of N(S) has at least two neighbours in S. Let S have i pad words, j
words, h block vertices, T := N(S), tau = i + j + h - 1. Then T contains the 16 i own pads, all 16 j + 128 h
mixed coordinates of S are sent into R0 u T, and 2 tau - 16 i <= 16 j + 128 h. In one final lane the
coordinates of S are distinct positions of a uniform injection into 3,048 candidates, at most s + tau of
which are in R0 u T; lanes are independent; prod_{c<m} (x - c)/(y - c) <= (x/y)^m. Union bound:

    p_fix := sum over (i, j, h) != 0, 16 i <= tau <= rho, 2 tau - 16 i <= 16 j + 128 h of
             C(192 - nu, i) C(8 kappa, j) C(B, h) C(rho - 16 i, tau - 16 i) min(1, ((s + tau)/3,048)^(16 j + 128 h)).

The sum is monotone in the number of word vertices, so it bounds every K_mix with at most kappa blocks.
`tails.c` (long double log-sum, every term rounded up): log2 p_fix = **-17.1211** (2^16, all four B) and
**-16.8711** (2^17, all three B). Dominant term: one dead word, 8 kappa (s/3,048)^16 = 2^-17.1320 resp.
2^-16.8840 (exact rationals: `nums.py`).

**Theorem U** (PROVED-MOD the inherited items of section 2). N = 2^16 or 2^17, any of the seven data
sizes, 3,072 pads, current rules. For EVERY pair of position sets, in the product experiment,

    Pr[ rank(V G) != rank_U(nc) + 13 ] <= c_U rho_F + (1 + beta) p_fix
        = 2^-17.121 (2^16),  2^-16.871 (2^17).

Proof. Bad events: E_ch ((N), (A), (B7), (C), (D2), (D3), G_5, g'): c_E rho_F; not (A7); no saturating
matching for K_mix(positions, challenges): K_mix is independent of pi, so conditionally on it the
probability is at most (1 + beta) p_fix; delta_s >= 1: Theorem R+ with k = rank(T restricted to Sigma) <=
n - 1, conditionally on (pi, positions, challenges): (n - 1) rho_F; delta_d >= 1: Proposition C, 13/2^128.
Outside them: Theorem F gives line 4 of the chain, Lemma 5.1 line 5, and the chain closes with equality. QED

This is the sharpest every-position-set statement I can prove under the current rules. The obstruction
to going below 2^-17 is exact: the argument needs 8 kappa specific words to be covered, and a word whose
16 pads all fall into the 973 / 982 reserved pads (probability (s/3,048)^16 = 2^-26.5) is not coverable by
a transversal that contains R0. To tolerate d - 1 such words one must be able to move K_mix away from
them, and whether a column basis exists away from an adversarially placed set of blocks is exactly the
positional distance (section 6). A flexible reserve (cv-rank.md, remark 4 of section 7) would improve
2^-17 to roughly 2^-27; not done, it does not change the picture.

---------------------------------------------------------------------------------------------------
## 6. Theorem C: positional hypothesis d_pos >= d (N = 2^16, 2^17)

**d_pos** (cv-rank.md 5.1, for the kb of the geometry): the least number of mixed blocks that can carry the
support (within K_U) of a nonzero element of P. It depends on the 38 + 28 positions and on (N, kb) only.
d_pos >= 1 always.

**Word matroid.** Word graph W(pi): left = all 8B mixed words, right = pads outside R0, edges as above.
M(pi) := its transversal matroid on the words (independent = matchable). A circuit C has |N(C)| = |C| - 1
(C is not matchable, every proper subset is; Hall). Fix the threshold c0 := 24. L(pi) := the union of
the circuits of size <= c0, t0(pi) := nullity(L) = |L| - rank(L). Fix a basis I of L and let
**B_ex(pi)** := the blocks containing a word of L \ I. |B_ex| <= |L \ I| = t0.

**Lemma N1** (PROVED). In any matroid, if L is a union of circuits of size <= c0 and nullity(L) >= d, then
some set U of at most c0 d elements has nullity >= d.
Proof. If C is a circuit not contained in U, e in C \ U, then e is in the closure of C \ {e}, so
rank(U u C) <= rank(U) + |C \ U| - 1 and nullity(U u C) >= nullity(U) + 1. Start from U = empty set; while
nullity(U) < d some circuit of the family is not contained in U (otherwise U contains L and nullity is
monotone); add it. At most d steps. QED

**Tails** (PROVED, ideal law; same per-lane injection bound).
* Pr[t0 >= d] <= p_nul[d] := sum_{j = d}^{c0 d} C(8B, j) C(rho, j - d) ((s + j - d)/3,048)^(16 j).
  (nullity(U) >= d for a set of j words means rank(U) <= j - d, i.e. some subset S of U has
  |N(S)| <= |S| - d; take S, j := |S|, and T containing N(S) with |T| = j - d.)
* E_big := {some circuit has c0 < size <= 8 kappa}: p_big := sum_{c = c0+1}^{8 kappa} C(8B, c) C(rho, c - 1)
  ((s + c - 1)/3,048)^(16 c).
* E_IH := {for some set of at most 8 kappa words, some set of pad words and some set of blocks, not all
  three empty and with at least one pad word or block, the minimal-violator configuration of section 5
  occurs}: p_IH := the sum of section 5 restricted to i + h >= 1, with C(8B, j), j <= 8 kappa.

**Lemma N2** (PROVED). Outside E_big u E_IH: for every set K of at most kappa mixed blocks disjoint from
B_ex, the graph H(pi, K) of section 5 has a left-saturating matching.
Proof. Otherwise take an inclusion-minimal violator S. If S contains a pad word or a block vertex, its
configuration is in E_IH (words of S are at most 8 kappa). Otherwise S is a set of words of K that is
dependent in M; it contains a circuit C, |C| <= 8 kappa, so |C| <= c0 outside E_big, so C is in L. No
word of C is in a block of B_ex, so C is contained in I, which is independent. Contradiction. QED

**(B\*)(S')** (cv-rank.md 5.2): for a set S' of nsl blocks of K_U the challenge block slices are independent
modulo P on S'. Nonzero polynomial condition for every S' and every position set (Lemma 4.4, slices
added one at a time; span so far of dimension <= nsl - 1), degree <= (sum c_i) max(S').

**Theorem C** (PROVED-MOD the inherited items; HYPOTHESIS d_pos >= d). N = 2^16 or 2^17, any of the seven
data sizes. Fix the position sets and an integer d with 1 <= d <= d_pos. Then in the product experiment

    Pr[ rank(V G) != rank_U(nc) + 13 ]
        <= ( c_U + (sum c_i)(kb + kappa - 2 + d) ) rho_F + (1 + beta)( p_nul[d] + p_big + p_IH ).

Proof. Outside {t0 >= d}: |B_ex| < d <= d_pos. S' := [0,24) u the kappa smallest mixed blocks outside B_ex;
max(S') <= kb + kappa - 1 + (d - 1). S' is a function of (pi, positions), so (B*)(S') fails with
conditional probability <= (sum c_i)(kb + kappa - 2 + d)/2^128. Under (B*)(S'): if u = sum c_i b_i + e in D1
vanishes on K_U \ B_ex, then on S', so all c_i = 0, and e in P vanishes off fewer than d_pos mixed
blocks, so e = 0: restriction of D1 to K_U \ B_ex is injective. Choose K_mix in the mixed blocks outside
B_ex, |K_mix| <= kappa, such that [0,24) u K_mix contains a column basis of D1 restricted to K_U \ B_ex
(remark (ii) of section 4); restriction D1 -> F^([0,24) u K_mix) is then injective. Lemma N2 gives the
matching for this K_mix (whatever it is; K_mix depends on the challenges, the lemma is uniform in K).
Sigma as in section 5; Theorem F; the rest as in Theorem U. QED

Differences from cv-rank.md: the cap min(d_pos, 8) is not needed (an excluded block still has a covered
word through its block vertex or through its matched words, which is all Theorem F asks outside K1); the
proof covers B > 246, where "all mixed words on the left" is impossible (973 + 129 + 8B > 3,072), without
the fixed block set K_sel of cv-rank.md section 8 and its hypothesis d_sel. For 30,916 the numbers
coincide with cv-rank.md to all printed digits (p_nul = their p_t).

Numbers (`tails.c`, `nums.py`; log2). p_big <= 2^-221, p_IH <= 2^-200 for all seven.

| circuit | kb | B | constant at d = 7 | log2 | p_nul[1] | p_nul[6] | p_nul[7] | p_nul[8] | bound d = 1 | d = 6 | **d = 7** | d = 8 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 30,916 | 270 | 242 | 187,300 | -110.485 | -15.574 | -103.126 | -121.544 | -140.156 | -15.574 | -103.117 | **-110.484** | -110.482 |
| 34,525 | 242 | 270 | 173,216 | -110.598 | -15.413 | -102.176 | -120.436 | -138.889 | -15.413 | -102.172 | **-110.596** | -110.594 |
| 51,931 | 106 | 406 | 104,808 | -111.323 | -14.807 | -98.636 | -116.307 | -134.170 | -14.807 | -98.636 | **-111.278** | -111.317 |
| 62,280 | 25 | 487 | 64,065 | -112.033 | -14.534 | -97.057 | -114.465 | -132.066 | -14.534 | -97.057 | **-111.788** | -112.023 |
| 69,332 | 482 | 542 | 302,446 | -109.794 | -14.148 | -94.840 | -111.880 | -129.113 | -14.148 | -94.840 | **-109.489** | -109.792 |
| 100,656 | 237 | 787 | 176,271 | -110.573 | -13.574 | -91.599 | -108.102 | -124.796 | -13.574 | -91.599 | **-107.862** | -110.569 |
| 114,581 | 128 | 896 | 120,136 | -111.126 | -13.371 | -90.470 | -106.787 | -123.294 | -13.371 | -90.470 | **-106.717** | -111.120 |

Dominant term of p_nul[d]: d dead words, C(8B, d)(s/3,048)^(16 d) (exact: 2^-121.5528 for B = 242, d = 7;
2^-106.8235 for B = 896, d = 7). For d = 1 Theorem U is better than Theorem C.

**What is known about d_pos** (unchanged gap G1 of cv-rank.md, now per geometry). Proposition W of
cv-rank.md (one family alone) was proved for kb = 270; its window argument uses kb only through "the
window lies in the mixed region" and is not re-proved here for the other kb. The cross-family statement
(no combination of level-0 slices X_{8k}(alpha_p) and level-1 slices X_k(beta_q) supported on <= 6 mixed
blocks) is open for every geometry. It is decidable per position set; certificates in 9.4.

---------------------------------------------------------------------------------------------------
## 7. Theorem R: a mixer rule (change of public rules), every position set

**Rule.** The candidate set of each final lane excludes the reserve R0 of the geometry (in addition to the
pads of the lane's own residue class). Geometry-free variant: candidates are the pads in [1,280, 3,072)
(R0 is contained in [0, 16 nu), nu <= 80, for all eight circuits); then each lane has 1,778 candidates
(>= B = 896 positions), per-lane uniform injection as now.

Then no mixed coordinate is sent into R0. In H(pi, K_mix) a minimal violator S with j + h >= 1 has all
its 16 j + 128 h coordinates in T, |T| = tau = i + j + h - 1 >= 1, probability <= (tau/n')^(16 j + 128 h)
per configuration (n' := least number of candidates of a lane: 2,082 / 2,073 / 1,812 for the
geometry-specific rule, 1,778 for the uniform one). The union bound p_rule (same index set as p_fix) is
2^-323.9 (2^16), 2^-323.7 (2^17), 2^-320.8 (2^13); with the uniform rule 2^-316.6, 2^-316.6, 2^-319.9.

**Theorem R** (PROVED-MOD inherited items; a statement about the changed rule). With this rule, for
N = 2^16, 2^17 and EVERY position set: Pr[rank(V G) != rank_U(nc) + 13] <= c_U rho_F + p_rule(1 + beta'),
i.e. 2^-113.21 / 2^-113.30 / 2^-113.83 / 2^-114.27 (2^16), 2^-112.65 / 2^-113.28 / 2^-113.68 (2^17).
For N = 2^13: section 8, 2^-110.90 under H51(pos).

Proof: Theorem U with p_rule in place of p_fix. (beta' is the bias of the changed sampler against its
ideal law; with the same Fisher-Yates code it is below beta.) QED

Cost of the rule: none in proof size; the 1,280 (or 973 / 982 / 1,245) low pads then mask nothing but
themselves. Whether the other parts of the security analysis (tier-1 hiding of unopened rows, which
counts on pads being reused in many places) are indifferent to the rule is outside this line. I state
only the rank theorem.

---------------------------------------------------------------------------------------------------
## 8. N = 2^13 (key-switch authorization, 3,692 data words), from scratch

Layout: 64 blocks, pads [0,24), zero region [24,35) (11 blocks), mixed [35,64): B = 29 blocks, 232 mixed
words, 3,712 mixed coordinates (20 filler). |U| = 6,784, 424 words, K_U has 53 blocks. Rows: n = 1,344
(2 + 7*12 + 2 + 928 + 64 + 264); k* = 33 + 5 + 11 + 1 = 50; target 1,294. Both row domains have 2^13 points.

**What carries over.** Section 3 ((N), (A) with nu = 80, (A7) with nu7 = 75), Lemma S1 with the reserve of
1,245 pads, Theorem R+, Proposition C, the upper bound rank(V G) <= rank_U(nc) + 13, and the identities
(Z), (L1), (D6): rank_U(nc) <= 1,330 - 49 = 1,281 for all challenges and positions.

**What breaks.**
1. Stage 2 at block level. There are 39 challenge + 91 positional block slices on 53 blocks. D1 is all of
   F^53 (measured: rank 53), a column basis is all of K_U, so Theorem F needs ALL 232 mixed words covered.
   Left vertices: 112 pad words + 232 mixed words (344 <= 1,827 pads: no capacity problem). A dead word
   has probability (1,236/3,048)^16 each: Pr[deficiency >= 1] <= 2^-12.81.
2. Lemma 5.1. (B7) asks for 7 block slices independent modulo 123 others on 53 blocks: void. The
   statement "the 13 O_s are independent modulo span(nc) on U" is still true on every transcript I
   computed, but its proof must work at word level (functions on 424 words; by a generator count the positional and final
   generators span about 342 dimensions, leaving a quotient of dimension about 82 for 39 challenge
   vectors; measured: the whole space of g has dimension 381), and the vectors of one challenge point come in groups (two rows and an O_s sharing the point),
   so Lemma 4.4 does not apply one vector at a time. I tried: (a) annihilator counting (the annihilator of
   the positional and final generators is (e1-orthogonal) (x) P1-orthogonal intersected with 58 conditions,
   dimension >= 82 for every position set, and >= 22 of it survives any restriction to 4 lanes): enough
   for the pure word slices and for the nc rows of at most 21 vectors, not for the O_s of levels 4, 5 whose
   detection needs an eps_4-contraction that the count does not control; (b) projection to odd lanes
   (dimension 212 against 210 positional generators: 2 spare dimensions, 5 needed). Not proved.
3. d_pos is meaningless (P is everything on K_U).

**Repair: generic rank.** The rows spanning T have entries that are polynomials in the challenge
variables v (all points, x_0..x_6); opened rows are constants. Row degrees (total degree, from the table of
cv-rank.md section 1 with N = 2^13): header N - 1; fold 0: N/2 - 1; fold f = 1..6: N/2^(f+1) - 1 + f;
level-1 pins N/16 + 3; final words 7; opened level-1 lanes 4; O_s of level L: N/2^L - 2 + L. Sum over
all non-constant generators of T restricted to U:

    c_T = 100,259 + 32,521 = 132,780      (`nums.py`)

so every minor of a matrix of generators of T on any coordinate subset is a polynomial of degree <= c_T.

**Positional hypotheses** (challenge-free; "generic rank" = rank over the field of rational functions in v):
* **H51(pos)**: generic rank_U(T) = generic rank_U(nc) + 13.
* **HW_d(pos)**, d >= 1: for every set D of fewer than d mixed words, generic rank(T restricted to
  U minus the 16 |D| coordinates of D) = generic rank_U(T). HW_1 is empty. HW_d can hold only for d <= 8:
  the final word of a mixed block is an element of T supported on the 8 words of that block.

**Lemma G** (PROVED). (i) Under H51(pos) there is a nonzero polynomial Delta_51 of degree <= c_T such that
Delta_51(v) != 0 implies rank_U(T)(v) = rank_U(nc)(v) + 13. (ii) Under HW_d(pos), for every D with |D| < d
there is a nonzero Delta_D of degree <= c_T such that Delta_D(v) != 0 implies that an element of T(v)
vanishing on U minus D's coordinates vanishes on U.
Proof. (i) Let R* be the generic rank of T on U, Delta_51 a nonzero R* x R* minor. If Delta_51(v) != 0 then
rank_U(T)(v) >= R* = (generic rank_U(nc)) + 13 >= rank_U(nc)(v) + 13, and <= holds always (the 13 O_s).
(ii) Take a nonzero R* x R* minor on the coordinates outside D; at v it gives rank(T restricted) >= R* >=
rank_U(T)(v). QED

**Certificates** (PROVED implications). If at ONE challenge value v0 the exact ranks are rank_U(nc) = 1,281
and rank_U(T) = 1,294, then H51(pos) holds for these positions (1,281 is the proved maximum of
rank_U(nc), so generic rank_U(nc) = 1,281, and generic rank_U(T) >= 1,294 = 1,281 + 13 >= it). If moreover
at v0, with (N), (A), (A7), no nonzero g with e0 (x) g in T is supported on fewer than d mixed words, then
HW_d(pos) holds (by Lemma S1 at v0 an element of T(v0) vanishing off D's coordinates is e0 (x) g with g
supported on D; so the restricted rank at v0 is 1,294, the largest possible generic rank).

**Theorem 13** (PROVED-MOD inherited R+, Proposition C; HYPOTHESES H51(pos), HW_d(pos)). N = 2^13, 3,692
data words, 3,072 pads, current rules. Fix position sets satisfying H51 and HW_d, 1 <= d <= 8. Then

    Pr[ rank(V G) != rank_U(nc) + 13 ] <= ( 7,469 + c_T (1 + [d > 1]) ) rho_F + (1 + beta) p_def[d],

7,469 = 13 (N) + 3,318 (A) + 2,738 (A7) + 44 ((D2) 15, (D3) 18, D_s != 0 for the three level-5 sources 9,
G_5, g' 2) + 1,343 (R+) + 13 (Proposition C). p_def[d] := the deficiency tail of the graph with left
vertices the 112 pad words [80,192) and all 232 mixed words (formula of cv-rank.md section 4 with
192 - nu = 112, 8B = 232, rho = 1,827, s = 1,236):

    d            1        2        3        4        5        6        7         8
    log2 p_def  -12.813  -26.849  -41.450  -56.462  -71.797  -87.398  -103.226  -119.252
    log2 bound  -12.813  -26.849  -41.450  -56.462  -71.797  -87.398  -103.212  -109.939

With the mixer rule of section 7 (no dead words; all 344 left vertices matched except with probability
2^-320.8): bound (7,469 + c_T) rho_F = 140,249 rho_F = **2^-110.90**, under H51(pos) alone.

Proof. Take a maximum matching saturating the pad words; D := the unmatched (mixed) words,
|D| = deficiency, < d outside an event of probability (1 + beta) p_def[d]. Sigma := R0 u matched
coordinates: a partial transversal covering every word outside D. If f in T vanishes on Sigma, Lemma S1
gives f = e0 (x) g with g = 0 on the covered words, so f vanishes on U minus the coordinates of D, and
Lemma G (ii) for this D (a function of pi, independent of the challenges: one polynomial, no union over
D) gives f = 0 on U. Lemma G (i) gives line 5 of the chain. R+ and Proposition C as before. QED

The exact remaining obstruction at 2^13 is therefore: prove H51(pos) and HW_7(pos) (or HW_8) for every
position set, or change the rule (then only H51(pos)). Under the current rules and with no hypothesis on
the dead words the bound is 2^-12.8, and this is intrinsic to any proof through a transversal containing
a rigid reserve of 1,245 of the 3,072 pads: 232 words, each dead with probability 2^-20.8.

---------------------------------------------------------------------------------------------------
## 9. Exact computations (own code: `gf.h`, `geo.c`, `tails.c`, `nums.py`)

`geo.c` is my own model: GF(2^128) arithmetic with a bit-serial reference self-test at every start, novel
basis, all view rows as tensor rows, coefficient rows from the weight recursion, the 13 O_s, (A), (A7),
block slices, greedy column basis K_mix, Kuhn matching, Sigma, and exact ranks by Gaussian elimination:
rank(V G), rank(T restricted to Sigma), optionally rank(T G), rank_U(nc), rank_U(T). Synthetic mode: ideal
mixer law, uniform challenges, q = 0 unless `q=1`.

### 9.1 Against the executing prover (RUN)

Dumps of the real prover built with PAD_WORDS = 3072 (existing harness, `mode=x4-dump`): all n x 3,072
entries of V G compared with my rows.

| N | data | seed | entries | mismatches (nc / coefficient rows) | rank(V G) | target | rank(T restricted to Sigma) |
|---|---|---|---|---|---|---|---|
| 2^16 | 30,916 | 7101 (existing dump) | 1,438 x 3,072 | 0 / 0 | 1,158 | 1,158 | 1,158 |
| 2^13 | 3,692 | 8801 (my dump) | 1,344 x 3,072 | 0 / 0 | 1,294 | 1,294 | 1,294 |
| 2^17 | 69,332 | 8802 (my dump) | 1,954 x 3,072 | 0 / 0 | 1,462 | 1,462 | 1,462 |

### 9.2 Batteries (RUN)

"OK" = rank(V G) = n - k* (the target), rank(T restricted to Sigma) equal to it, all left vertices matched,
(A) and (A7) of full rank. Synthetic transcripts, ideal mixer law, q = 0, seeds 100..119 (100..123 at 2^13).

| circuit | random position sets: OK / run | mixer rule (reserve excluded): OK / run | forced dead words in K_mix (all 16 coordinates rerouted into R0): result |
|---|---|---|---|
| key-switch authorization (2^13) | 24 / 24 (with rank(T G) = 1,294) | 6 / 6 | 1, 2, 3, 5 dead words: 4 / 4 OK, with rank_U(nc) = 1,281, rank_U(T) = 1,294 computed on all 6,784 coordinates |
| 30,916 | 20 / 20 | 2 / 2 | 3 and 6 dead words: OK (3 resp. 6 blocks excluded, K_mix rebuilt) |
| 34,525 | 20 / 20 | 1 / 1 | 3: OK |
| 51,931 | 20 / 20 | 1 / 1 | 3: OK |
| 62,280 | 20 / 20 | 2 / 2 | 3 and 6: OK |
| 69,332 | 20 / 20 | 1 / 1 | 3: OK |
| 100,656 | 20 / 20 | 1 / 1 | 3: OK |
| 114,581 | 20 / 20 | 2 / 2 | 4: OK |

No run ended in CHECK (a mismatch of any of the ranks or an unmatched vertex). Among the 164 random
transcripts no dead word and no deficiency occurred (expected: at most 2^-13 per transcript).
In every run rank(D1 on the pad blocks) = 24, |K_mix| = 84 (2^16), 86 (2^17), 29 (2^13) for random positions.
At 2^13 with forced dead words the model drops the blocks of the dead words from the column basis
(rank D1 falls to 52, 51, 49) and the ranks still agree: on these transcripts the dead words carried no
element of T (consistent with HW_d).

Structured position sets (`pos=1` the lowest positions, `2` half lowest, `3` low, `4` one cluster, `5`
p = 8c against q = c): rank(V G) falls below n - k* (extra identities valid for every message), and (CV) is
then the statement rank(V G) = rank_U(nc) + 13, which needs rank_U(nc) on all of U (`uexact=1`):

| circuit | family | rank_U(nc) | rank_U(T) | rank(V G) | rank(T restricted to Sigma) | (CV) |
|---|---|---|---|---|---|---|
| 2^13 | 1 / 2 / 3 / 4 / 5 | 1,167 / 1,252 / 1,281 / 1,274 / 1,193 | +13 each | 1,180 / 1,265 / 1,294 / 1,287 / 1,206 | same | holds, 5 / 5 |
| 30,916 | 2 | 1,126 | 1,139 | 1,139 | 1,139 | holds |
| 34,525 | 5 | 1,107 | 1,120 | 1,120 | 1,120 | holds |
| 51,931 | 4 | 1,305 | 1,318 | 1,318 | 1,318 | holds |
| 62,280 | 1 | 1,352 | 1,365 | 1,365 | 1,365 | holds |

Without rank_U(nc) (too large to be worth it at 2^17): 30,916 families 1, 2, 3, 5 and 114,581 families
1, 3, 5: rank(V G) = rank(T restricted to Sigma) in 7 / 7 (1,092 / 1,139 / 1,092 / 1,092; 1,750 / 1,816 / 1,750).
One run with q != 0 (114,581, family 3, `q=1`): OK; the three real-prover dumps have q != 0.

Not done: forced dead words inside the support of a short positional codeword (the attack of cv-rank.md
10.4) for the new geometries.

### 9.3 Matching sums and constants (RUN)

`logs/tails.log`, `logs/tails_uniform_rule.log`, `logs/nums.log`. The 30,916 column reproduces cv-rank.md
(p_t to 4 decimals, constants 184,642 .. 187,743, bound 2^-110.484 at d = 7).

### 9.4 Positional certificates (RUN)

**d_pos** (certificate of cv-rank.md 5.5: the mixed blocks are split into 11 consecutive groups; if P keeps
its rank on K_U after removal of any tau groups, then d_pos >= tau + 1). `geo_new ... poscert=7 posonly=1`,
seeds 700..719: **d_pos >= 8 certified for 20 / 20 random position sets for each of the seven circuits**
(140 position sets, 330 exact rank computations each, rank(P on K_U) = 66 in all;
`logs/poscert16.log`, `logs/poscert17.log`). Structured families with tau = 6 (`logs/poscert_fam.log`):
certified d_pos >= 7 for 30,916 families 1..5 and 114,581 families 1, 2, 4, 5; **not certified** for
114,581 family 3 (level-1 positions below 256: these slices live on the mixed blocks [128,256) only, which
is one and a half of the 11 groups, so the group certificate is too coarse there; d_pos itself was not
determined for this family).

**H51(pos) at 2^13**: certified (rank_U(nc) = 1,281 and rank_U(T) >= 1,294 at one challenge value) for the
24 + 3 random position sets of 9.2 and of `logs/ks13_uex.log`, and for the dump of the real prover. For
the structured families the difference is 13 at the sampled challenge, which is evidence but not a
certificate (the generic rank of nc for those positions is not known to me).

**HW_d(pos) at 2^13** (`wcert`, `wmode=3`): at one challenge value, W := {g : e0 (x) g in T on U} is computed
exactly (dimension 381 in F^424, codimension 43; eta-part of T of rank 913; 913 + 381 = 1,294), then a
parity-check matrix H (43 x 424). A nonzero g supported on a word set D exists iff the columns of H
indexed by D are dependent. The 232 mixed words are partitioned into 40 groups of at most 6 words, group
(bg, r) = {(block k, lane (r + j) mod 8) : k the j-th block of block group bg} (5 block groups of 6 blocks);
every union of tau groups is tested by a depth-first search with incremental elimination. Every set of
at most tau words lies in tau groups.
* seed 601: all C(40,7) = 18,643,560 unions of 7 groups independent: **HW_8 certified** for this position set.
* seeds 611, 612: all C(40,6) = 3,838,380 unions of 6 groups independent: HW_7 certified.
* seed 611, second run with tau = 7: all 18,643,560 unions independent: HW_8 certified for this position set too.
Other partitions are inconclusive for a structural reason and say nothing about HW_d: groups made of one
lane across 6 blocks fail (elements of T supported on one lane of about 24 blocks exist: combinations of
the 33 opened level-1 lanes that vanish on the pad blocks), and so do partitions in which the 8 words of
one block fall into fewer than 8 groups (the final word of the block).
So for these position sets Theorem 13 gives 2^-109.94 (seeds 601, 611) resp. 2^-103.21 (seed 612) with no
remaining hypothesis, in the product experiment (H51 holds for them as well: rank(T restricted to Sigma) =
1,294 in the same runs).

---------------------------------------------------------------------------------------------------
## 10. Gaps

* G1 (all seven large circuits). d_pos >= 7 for every position set: open (cross-family independence of the
  two positional slice families). Column (b) is conditional on it; columns (a), (c) are not.
* G13a. H51(pos) for every position set at N = 2^13: open. Needed by all three columns at 2^13.
* G13b. HW_d(pos), 2 <= d <= 8, for every position set at 2^13: open. Needed by column (b) at 2^13.
* G2/G3 (inherited). Proposition IND (the product experiment) and Proposition C / Lemma 5.1 / Theorem R+
  are used as stated in r3k-rederive.md; I re-derived only their parameter-dependent inputs.
* Proposition W of cv-rank.md (single-family windows) was not redone for the other kb; it is not used by
  any theorem here.
* The design of Theorem C (B_ex from circuits) is not what `geo.c` executes: the model excludes the
  blocks of unmatched words iteratively. Both satisfy the hypotheses of Theorem F, which is what is
  checked (rank(T restricted to Sigma) = rank_U(T)).
* Theorem R is about a protocol that does not exist in the code; only my synthetic model samples it.

## 11. Files

All under `/tmp/claude-0/s/819529963963/scratchpad/rs/geoms/`:
* `gf.h` GF(2^128) arithmetic (PCLMUL + bit-serial reference).
* `geo.c` the model (binaries `geo`: batteries; `geo_new`: same plus `poscert`, `wcert`, `uexact`).
  Usage: `geo n=13|16|17 data=.. seed=.. trials=.. [rule=1] [pos=1..5] [dead=m] [q=1] [tg=0] [uexact=1]
  [poscert=tau posonly=1] [wcert=tau wg=6 wmode=3] [dump=FILE]`.
* `tails.c` matching sums (p_fix, p_big, p_nul[d], p_IH, p_def[d], p_rule); `nums.py` layouts, degrees, bounds.
* `q2.sh`, `q3.sh` battery launchers (`q.sh` was aborted and replaced; its partial logs are in `logs/aborted/`).
* `logs/`: `*_gen.log` (20 or 24 random transcripts per circuit), `*_rule.log`, `*_dead.log`, `*_pos.log`,
  `*_pos_uexact.log`, `ks13_uex.log`, `poscert16.log`, `poscert17.log`, `poscert_fam.log`,
  `ks13_wcert*_shifted*.log`, `*_inconclusive.log`, `tails.log`, `tails_uniform_rule.log`, `nums.log`,
  `dump_ks13.log`, `dump_k69.log`.
* `dump/x4_p13_d3692_pads3072_s8801_t0.bin`, `dump/x4_p17_d69332_pads3072_s8802_t0.bin`: matrices of the
  executing prover (made with the existing harness, unchanged).
