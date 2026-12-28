# rs-mixer: the mixer loss of the rank statement at 3,072 pads (dead words, Hall defect, private reserve)

Task: remove the mixer loss (the 2^-15.57 of Theorem CV-rank) for the full opening view at `PAD_WORDS = 3072`,
all pinned geometries. Nothing under `crates/*/src`, Lean or docs was changed; nothing committed. Everything of
mine: `/tmp/claude-0/s/819529963963/scratchpad/rs/mixer/` (section 10).

Status words. PROVED: complete argument in this note from the stated model. PROVED-MOD: complete except for
the named inherited statements. INHERITED: taken from `r3k-rederive.md` / `cv-rank.md` / `r3k-cert.md`, not
re-derived. TRANSFER: an inherited proof for N = 2^16 applied to another geometry by reading, not re-derived
line by line and not model-checked. CERTIFIED: number computed by my scripts (outward-rounded sums, leading
terms in exact rationals). RUN: exact computation on finitely many instances of my own model; evidence only.
OPEN: neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

### 0.1 Not achieved, negative results and gaps, first

1. **The target "mixer loss below 2^-105 for the stock mixer" is NOT reached.** For the mixer of
   `Layout::visit` as it is, the best bound I can prove is 2^-17.12 (N = 2^16, now for all four data sizes and
   every position set; section 3). The loss is the probability of a *dead word*: a mixed word that the
   proof needs, all 16 of whose pads lie in the rigid reserve of the proof.
2. **A dead word CAN cost rank and leak (new; PROVED + RUN, section 4).** At N = 2^13 (key-switch
   authorization, the hardware-wallet circuit) there are position sets (level-0 rows [0,32) and level-1 rows
   [32,64) opened) for which, with probability 2^-38.55 over the stock mixer seed, a combination of view rows
   cancels all pads and equals a nonzero functional of 16 committed data words: (CV) fails for every claim
   vector q. Reproduced on my exact model (leak dimension 1 with one such word, 7 with seven; 0 in all
   controls). Consequences:
   * the sentence "no model has ever shown a dead word costing rank" is true only for generic positions;
   * **no statement of the form "for every position set, Pr over the mixer <= 2^-100" can hold for the
     stock mixer at N = 2^13**: the supremum over position sets is at least 2^-38.55. A 2^-100 statement
     for the stock mixer must use the joint law of positions and mixer (the position event above has
     probability 2^-537 for an honest verifier, so this is not an attack on the deployed proof);
   * hence "choose the reserve as a proof device" (route (a) of the task) cannot by itself give 2^-105 for
     every position set: for these position sets 512 pads are *forced* into every full-rank transversal.
3. For generic positions the forced experiments show no loss from dead words, even when EVERY mixed word
   is dead (all mixed positions confined to the reserve pads; N = 2^13 and 2^16, section 7), while true
   cluster-level Hall violations do lose rank and leak with generic positions (8 blocks on 9 pads at 2^13:
   loss 5, leak 5; 2^17 confined to 1,024 pads: loss 37). So the rigid-reserve matching criterion is far
   from the truth, Lemma 1 (b) is the truth, and for dead words the truth is positional. What a proof for the stock mixer still needs is stated exactly in
   Proposition R (section 3.3): an *averaged* positional-distance statement for FIXED block sets over
   random positions (theta_1 <= 2^-90, .., theta_6 <= 2^-2.5), much weaker than the open hypothesis
   "d_pos >= 7 for all position sets", but still OPEN (nothing better than theta_j <= 1 is proved).
4. What IS reached needs **a change of a public rule** (allowed by the task, stated as such): the mixer
   never selects pads below a public bound ("private reserve", rule P, section 5). This is a different
   protocol from the scratch 3,072-pad build that every measurement of the earlier rounds used; the patch is
   written (`private_reserve_rule.diff`) but NOT applied, NOT compiled, NOT run through the prover.
5. Under rule P the composed rank statement is complete only for N = 2^16 (PROVED-MOD the inherited
   lemmas of `r3k-rederive.md` / `cv-rank.md`). For N = 2^17 it is a TRANSFER (the level-0 / stage-2
   lemmas were written for N = 2^16; constants recomputed by formula, not model-checked). For N = 2^13 only
   the mixer part is proved (generic rank of every scale-free T through the mixer = its rank on U, every
   position set); the "+13" of the fold-coefficient rows (Lemma 5.1 of `r3k-rederive.md`) has no proof at
   N = 2^13 because its stage 2 needs 108 blocks and K_U has 53. That gap is mixer-free.
6. All probabilities are in the product experiment of Proposition IND (INHERITED): pi, scales, positions,
   challenges independent. The real sampler of the modified mixer is assumed to be the present one
   (`u64 % remaining`), bias factor <= 1 + 2^-36.
7. Sums are outward-rounded float64 log-sums (margin 1e-6 bit per term), not exact rational sums; every
   leading term is recomputed as an exact rational. Nothing is machine-checked. One author, no review.
8. My model contains the nc rows (all view rows except the 14 fold coefficients) only; it was not compared
   entry by entry with the executing prover (its rank at N = 2^13, 2^16, 2^17 equals the ranks measured on
   the real prover minus 13: 1,281 / 1,390 / 1,803). The leak of item 2 was not reproduced on the executing
   prover (the harness cannot force the mixer).

### 0.2 Results

| # | statement | status | number |
|---|---|---|---|
| S | Stock mixer, N = 2^16, all four data sizes, every position set: Pr[rank(V G) != rank_U(nc) + 13] | PROVED-MOD inherited | <= 2^-17.12 (was 2^-15.57 at 30,916 only, nothing at the other three) |
| S' | the same technique cannot do better: Pr[a required word is dead] | CERTIFIED (exact) | 2^-17.13 (973-pad reserve), 2^-15.97 (1,024-pad reserve; exact lower bound 2^-15.9671) |
| NEG | stock mixer, N = 2^13: position sets with a real leak through a dead word | PROVED + RUN | Pr over pi = 2^-38.55 per such position set |
| R | stock mixer, 30,916 words: loss <= sum_j p_j theta_j + p_8 + challenge terms (averaged positional distance) | PROVED-MOD; theta_j OPEN | p_j = 2^-15.57, -32.19, -49.39, -67.00, -84.93, -103.13, -121.54 |
| P | **rule P (private reserve): universal Hall property**, all eight circuits: Pr[some admissible requirement system has no saturating matching] | PROVED, CERTIFIED | **<= 2^-310.05** (80 reserved words), 2^-316.02 (64) |
| P_g | weaker rule: only g of the 16 level-0 lanes avoid the reserve | PROVED, CERTIFIED | g = 5: 2^-109.1; g = 8: 2^-165.5; g = 4: 2^-90.3 (not enough) |
| P16 | rule P, N = 2^16, all four sizes, **every position set**: Pr[(CV) fails] for every q | PROVED-MOD inherited | **<= 2^-113.11 / 2^-113.19 / 2^-113.68 / 2^-114.07** (30,916 / 34,525 / 51,931 / 62,280) |
| P17 | rule P, N = 2^17, three sizes, every position set | TRANSFER | <= 2^-112.58 / 2^-113.17 / 2^-113.54 (69,332 / 100,656 / 114,581) |
| P13 | rule P, N = 2^13, every position set: rank of T G = rank_U(T) for T = nc, nc + O | PROVED (mixer part only; the degree constant of (A_80) is a TRANSFER) | <= 2^-114.7 (below 2^-108 for any degree up to 2^20); (CV) itself: OPEN at this N (item 5 above) |

In one line: **with the stock mixer the mixer loss cannot be removed by a proof device (2^-17 proved, and a
position-set-wise bound below 2^-38.5 is false at N = 2^13); with the one-line rule "mixed positions never
select the first 1,280 pads" the mixer loss is below 2^-310 for every pinned geometry and every admissible
proof design, and at N = 2^16 the whole rank statement follows for every position set with error 2^-113.**

---------------------------------------------------------------------------------------------------
## 1. Setting and the two directions of Rado's theorem

F = GF(2^128), rho := 1/(2^128 - 1). Pads P = [0, 3072) (words [0,192), blocks [0,24)); mixed coordinates
Mx = [first_block, N); U = P u Mx; kb = first_block/128; NMB = N/128 - kb mixed blocks; W = 8 NMB mixed
words. Index j = 128 k + 16 l' + l, word a = 8k + l'. Mixer: pi : Mx -> P, injective on every final lane
(j mod 128), pi(j) mod 128 != j mod 128; scales s(j) != 0. G(s) : F^P -> F^U, (G r)[rho] = r_rho,
(G r)[j] = s(j) r_{pi(j)}. Cluster cl(rho) := {rho} u pi^-1(rho); cl(C) := union. rep(j) := j for a pad,
pi(j) for a mixed coordinate. A *partial transversal* is a set of coordinates with pairwise distinct rep.

T: a finite-dimensional space of functionals on F^U that does not depend on the scales (it may depend on
positions and challenges). r_T(X) := dim of T restricted to the coordinate set X. For a matrix Phi whose
rows span T, column rho of Phi G(s) is Phi[:,rho] + sum_{j in pi^-1(rho)} s(j) Phi[:,j].

**Lemma 1 (PROVED; (a) is Theorem R+ of `r3k-rederive.md`, INHERITED).**
(a) If Sigma is a partial transversal chosen without looking at the scales and k := r_T(Sigma), then for
    scales independent and uniform on F \ {0}: Pr_s[rank(T G(s)) <= k - d] <= C(k,d) rho^d.
(b) For every set C of pads and EVERY value of the scales:
    rank(T G(s)) <= |C| + r_T(U \ cl(C)).
    So if kappa(C) := r_T(U) - r_T(U \ cl(C)) (the dimension of the space of f in T|U supported in cl(C))
    exceeds |C|, the rank through the mixer is at most r_T(U) - (kappa(C) - |C|) for all scales: a
    deterministic loss.
Proof of (b). The columns of Phi G(s) with index outside C are combinations of the columns Phi[:,j],
j in U \ cl(C); the columns in C number |C|. QED
(Rado's theorem / matroid intersection for the column matroid of T and the partition into clusters says
that (a) and (b) are exhaustive: max over partial transversals of r_T(Sigma) = min over C of
|C| + r_T(U \ cl(C)). Classical; used below only as interpretation, never in a proof.)

**Requirement systems.** A requirement system for T is a pair (R, Gr): R a set of pads (the *reserve*) and
Gr a family of pairwise disjoint *groups* of coordinates outside R, each group being
* a pad word outside the reserve words (its 16 coordinates = its own 16 pads), or
* a mixed word (its 16 coordinates, in 16 distinct final lanes), or
* a mixed block (its 128 coordinates, one per final lane),
such that for EVERY choice of one coordinate c(g) in each group g, the set
Sigma* := R u {c(g) : g in Gr} satisfies r_T(Sigma*) = r_T(U).
Graph H(pi; R, Gr): left side Gr, right side P \ R, g ~ rep(j) for j in g with rep(j) not in R.
def := |Gr| - (maximum matching).

**Lemma 2 (PROVED; = 9.1 of `r3k-rederive.md`).** There is a partial transversal Sigma, a function of
(pi, R, Gr), with r_T(Sigma) >= r_T(U) - def(H(pi; R, Gr)).
Proof. Take a maximum matching; Sigma := R u {the matched coordinate of each matched group}. The reps are
pairwise distinct (R consists of pads, the matched reps are distinct pads outside R). Adding one arbitrary
coordinate for each unmatched group gives a Sigma* of full rank; removing them again costs at most one
unit each. QED

A mixed coordinate with pi(j) in R is not an edge: the cluster of that pad is represented by the pad
itself. A group with no edge is a **dead word** (all 16 pads in R).

---------------------------------------------------------------------------------------------------
## 2. The requirement systems available (what the argument needs to match, and the slack)

T := span(nc) + span{O_s : s in S*} (the scale-free space of `r3k-rederive.md` section 2; nc = view rows
other than the 14 fold coefficients). Every generator of T is either "type 0" = (lane vector in F^16) (x)
(slice vector over the words a) with the slice vector among nu fixed ones, or e0 (x) (a functional of m_4).
nu = (level-0 queries) + 2 + (DEEP points of folds 0..3) = **80** (N = 2^13: 58 + 2 + 20), **63** (2^16:
38 + 2 + 23), **64** (2^17: 38 + 2 + 24).

| system | geometry | reserve R | groups | needs | status |
|---|---|---|---|---|---|
| (F) | 2^16 (2^17 by TRANSFER) | pads of words [0,64): 1,024 | 128 pad words; the 8 words of each block of K_mix (<= 84 blocks; 86 at 2^17), K_mix a column-basis completion of the block-slice space D1, a function of positions and challenges; one group per other mixed block | (N), (A) | INHERITED: Theorem F of `r3k-rederive.md`, every position set |
| (S1F) | 2^16 | the 973 pads R0 of Lemma S1 of `cv-rank.md` (lanes {0,8..15} of words < 63, lanes 1..7 of words < 58) | 129 pad words [63,192); K_mix words; other blocks | (N), (A), (A7) | PROVED here (below) from Lemma S1 and stage 2 of Theorem F |
| (W) | any; feasible when 192 - nu + W <= 3,072 - 16 nu, i.e. 2^13 (344 groups) and 30,916 words | pads of words [0, nu) | every pad word [nu,192) and EVERY mixed word | (N), (A_nu) | PROVED here (below) |

(S1F). Let f in T vanish on Sigma* (R0 and one coordinate of each group). Lemma S1: f = e0 (x) g on U and
g = 0 on the words < 63. (N): g vanishes on every covered word, i.e. on all words of K1 = [0,24) u K_mix
and on one word of every block. Stage 2 of the proof of Theorem F (from "g = g' + e1 (x) h") is unchanged:
D1 -> F^K1 injective gives g = e1 (x) t on K_U, and a covered word in every block gives t = 0. QED

(W) (the "all words" system). (A_nu): the nu slice vectors are independent on the words a < nu. It is a
nonzero polynomial condition for every position set by the argument of 6.2 of `r3k-rederive.md` (the
positional columns are a Vandermonde system on the prefix, deg X_a = a, distinct points; the challenge
columns are added with Lemma 4.4, entries of pairwise distinct degrees, span so far < nu). Degree at
N = 2^13: 79 (2 * 16 + 5 * 8 + 5 * 4 + 5 * 2 + 5) = 79 * 107 = **8,453**.
Let f in T vanish on Sigma*. First half of the proof of Theorem F with A0 = [0, nu): f = e0 (x) g. Every word
of U has a coordinate in Sigma*, so g = 0 on all words of U by (N), f = 0 on U. QED
No stage 2 at all: this is why (W) works at N = 2^13, where D1 (dimension up to 130) cannot be injective on
the 53 blocks of K_U and Theorem F does not apply.

**How much has to be matched, and the slack (route (c)).** rank on pads = n - k* (table of `clearview.md`
5.1). The argument never needs the whole rank on mixed coordinates:

| circuit | rank on pads | system | reserve | groups to match (pad words + words + blocks) | spendable pads (stock; rule P_80) | free |
|---|---|---|---|---|---|---|
| 3,692 (2^13) | 1,294 | (W) | 1,280 | 112 + 232 + 0 = 344 | 1,792; 1,792 | 1,448 |
| 30,916 (2^16) | 1,158 | (F) | 1,024 | 128 + 672 + 158 = 958 | 2,048; 1,792 | 1,090; 834 |
| 34,525 | 1,186 | (F) | 1,024 | 128 + 672 + 186 = 986 | 2,048; 1,792 | 1,062; 806 |
| 51,931 | 1,322 | (F) | 1,024 | 128 + 672 + 322 = 1,122 | 2,048; 1,792 | 926; 670 |
| 62,280 | 1,403 | (F) | 1,024 | 128 + 672 + 403 = 1,203 | 2,048; 1,792 | 845; 589 |
| 69,332 (2^17) | 1,462 | (F) | 1,024 | 128 + 688 + 456 = 1,272 | 2,048; 1,792 | 776; 520 |
| 100,656 | 1,707 | (F) | 1,024 | 128 + 688 + 701 = 1,517 | 2,048; 1,792 | 531; 275 |
| 114,581 | 1,816 | (F) | 1,024 | 128 + 688 + 810 = 1,626 | 2,048; 1,792 | 422; 166 |

(Under rule P_80 the 16 pad words [64,80) are covered by their own private pads; the count of groups is
then 112 + ...; "free" is computed with 128 for the stock column and 112 for the P_80 column.) K_mix: at
most 84 (86) blocks, i.e. **672 (688) mixed words are the only words the argument must match one by one**;
all other mixed blocks need one coordinate out of 128. Each word draws 16 pads from 3,048 candidates
(stock) or 1,778 (rule P_80), so without a reserve inside the candidate sets a Hall violator needs two
words with all 32 coordinates on one pad.

---------------------------------------------------------------------------------------------------
## 3. Stock mixer: what is proved, the floor, and the exact obstruction

### 3.1 Theorem S (PROVED-MOD inherited; N = 2^16, all four data sizes, every position set)

Geometry `Policy::new(15 or 16, [6,8], 18, 3, data, Some([14,10]))`, data in {30,916, 34,525, 51,931, 62,280},
`PAD_WORDS = 3072`, stock `Layout::visit`. Product experiment. For every pair of position sets:

    Pr[ rank(V G) != rank_U(nc) + 13 ]  <=  (c_P + 2,508 + 1,437 + 13) rho + (1 + 2^-37.5) p_1^fix,
    p_1^fix <= 2^-17.121   (CERTIFIED; the same for the four sizes to 3 decimals)
    c_P = 28,769 / 27,089 / 18,929 / 14,069          (INHERITED, `r3k-rederive.md` 10.4)

so the bound is **2^-17.12** in all four cases, and on the complement (CV) holds for every q (sufficient
direction of `clearview.md` 5.1; rank_M(nc) <= rank_U(nc)).

Proof. Bad events: E_ch of `r3k-rederive.md` ((N), (A), (B7), (C), (D2), (D3), G_5, g'; c_P rho), not (A7)
(2,508 rho, `cv-rank.md` section 3), def >= 1, delta_s >= 1, delta_d >= 1. Outside them:
    rank(V G) <= rank_U(nc) + 13                              (5.1 of `r3k-rederive.md`)
    rank(V G) >= rank(T G) - delta_d = rank(T G)              (Proposition C in the form of `cv-rank.md` section 2)
    rank(T G) >= r_T(Sigma) - delta_s = r_T(Sigma)            (Lemma 1 (a), k <= 1,437)
    r_T(Sigma) = r_T(U)                                       (system (S1F), Lemma 2, def = 0)
    r_T(U) = rank_U(nc) + 13                                  (Lemma 5.1 of `r3k-rederive.md`).
K_mix is chosen from (positions, challenges) by a fixed rule; pi is independent of them, so the deficiency
has the tail of ONE fixed K_mix (Corollary FIX of `r3k-cert.md`): the sum of section 6.2 with 129 pad
words, 672 word vertices, NMB - 84 block vertices, 2,099 right vertices, at most 966 reserved candidates
per lane. QED

New relative to `clearview.md`: the three larger sizes (section 8 of `cv-rank.md` was cut because its
fixed block set gave no distance hypothesis; a K_mix that is a column-basis completion needs none), and
1.5 bits (672 required words instead of 1,936). Not new: it is still a dead-word bound.

### 3.2 The floor of the technique (CERTIFIED, exact)

For a rigid reserve R inside the candidate sets, def >= 1 whenever a required word is dead. With the
reserve [0,1024) every lane has exactly 1,016 reserved candidates of 3,048, the 16 coordinates of a word
lie in 16 different lanes, so Pr[a given word is dead] = 3^-16 exactly, and by Bonferroni
Pr[some of the 672 required words is dead] >= 672 * 3^-16 - C(672,2) 3^-32 = **2^-15.9671**; for R0 (973
pads) the dead-word term is 672 (966/3048)^16 = 2^-17.132 of p_1^fix = 2^-17.121. A type-0 space of
dimension about 660 (38 x 16 positional lanes plus the challenge lanes) has to be pinned on pad words, so
no rigid reserve has fewer than about 650 pads: the floor of any fixed-reserve argument is about
672 (640/3048)^16 = 2^-26.6. Other geometries (same technique, for reference): N = 2^17 system (F):
p_1^fix = 2^-15.909; N = 2^13 system (W) with reserve [0,80): p_1^fix = 2^-12.105 (dead term 2^-12.351).

### 3.3 Proposition R: the exact remaining obstruction for the stock mixer (PROVED-MOD inherited)

Setting of Theorem M of `cv-rank.md` (30,916 data words; graph H(pi) with the 129 pad words and all 1,936
mixed words against the 2,099 pads outside R0; a maximum matching saturating the pad words, chosen by a
fixed rule from pi). Let Un(pi) be the unmatched mixed words, B(pi) the set of their blocks, t = |Un|.
P := span of the 66 positional block slices as functions on K_U (`cv-rank.md` 5.1). For a set B of mixed
blocks let

    (PD_B):  no nonzero element of P vanishes on K_U \ B.

**Proposition R.** Assume (N), (A), (A7), that no block has all 8 words unmatched, (B*)(S') for
S' := [0,24) u (the 84 smallest mixed blocks outside B(pi)), and (PD_{B(pi)}). Then
r_T(Sigma(pi)) = r_T(U).
Proof. Proof of Theorem M of `cv-rank.md` verbatim up to "e_psi = 0 on S = K_U \ B"; e_psi is in P, so
(PD_B) gives e_psi = 0 on K_U (Theorem M used |B| < d_pos for this step and nothing else). QED

**Corollary.** With theta_j := sup over sets B of at most j mixed blocks of Pr_positions[(PD_B) fails]
(positions uniform, B FIXED), in the product experiment

    Pr[ rank(V G) != rank_U(nc) + 13 ]  <=  (constant of Theorem CV-rank) rho + (1 + 2^-37.5) ( sum_{j=1..7} p_j theta_j + p_8 ),
    log2 p_j = -15.574, -32.190, -49.387, -66.998, -84.930, -103.126, -121.544 (j = 1..7), log2 p_8 = -140.156.

Proof. B(pi) is a function of pi, independent of the positions; |B(pi)| <= t; Pr[|B(pi)| >= j] <= p_j;
condition on pi. A block with 8 unmatched words needs t >= 8. QED

So the stock mixer reaches 2^-105 as soon as **theta_1 <= 2^-92, theta_2 <= 2^-76, theta_3 <= 2^-58,
theta_4 <= 2^-41, theta_5 <= 2^-23, theta_6 <= 2^-5** (each term <= 2^-108). This replaces the OPEN
hypothesis "d_pos >= 7 for every position set" (i.e. theta_1 = .. = theta_6 = 0) by an average over random
positions for fixed block sets: "a weight-one positional codeword sits on a GIVEN block with probability at
most 2^-92", and so on. Proved about theta_j: nothing beyond Proposition W (pure families). It is the same
cross-family question, in a form that a counting argument over positions could reach. OPEN.
(For the Theorem-F design of the other sizes the same reduction holds with B(pi) := the blocks containing a
dead word and K_mix chosen outside B(pi); the non-dead violators then need the union over K_mix of
`r3k-cert.md` Theorem U with the dead term removed, about 2^-30; not worked out.)

---------------------------------------------------------------------------------------------------
## 4. Proposition NEG: a dead word that leaks (N = 2^13; PROVED; RUN on the exact model)

Geometry: key-switch authorization, `4-7~12-11`, N = 2^13, 3,692 data words, 3,072 pads: 512 words, 64 blocks,
start = 4,500, first_block = 4,480, kb = 35; 58 level-0 queries among 2^13 rows, 33 level-1 queries among 2^13
rows. alpha_p = from_bits(p), beta_q = from_bits(q).

**Proposition NEG.** Let the level-0 position set contain [0,32) and the level-1 position set contain
[32,64), and let l' in {1,..,7}. If all 16 pads pi(c_l), c_l := 4,480 + 16 l' + l (l < 16), of the mixed
word (block 35, lane' l') are below 512, then for all challenge values with (N) and all scales there is a
combination of opened level-0 lanes and opened level-1 lanes (nc rows) that vanishes on im G and equals
D -> sum_{l : c_l >= 4500} e0[l] D[c_l - 4500], a nonzero functional of at most 16 data words among the
first 108. (CV) fails for every claim vector q with q_A = 1. Under the ideal law of the stock mixer the
probability of the hypothesis for some l' is 1 - (1 - (508/3048)^16)^7 = **2^-38.552**.

Proof. (1) For p < 32, alpha_p lies in span(1, x, .., x^4), so S_b(alpha_p) = 0 for b >= 5 and X_a(alpha_p) = 0
unless a < 32; the 32 vectors (X_a(alpha_p))_{a<32} are independent (deg X_a = a, distinct points). Lane l
of opened row p is the functional sum_a m[16a + l] X_a(alpha_p). So the span of the opened level-0 lanes
contains every coordinate functional m[j], j < 512: the pads r_0..r_511 are in the view.
(2) For q in [32,64): S_5(beta_q) = 1 (S_5 is F_2-linear with kernel span(1..x^4) and S_5(x^5) = 1) and
S_b(beta_q) = 0 for b >= 6. So X_{32+j}(beta_q) = X_j(beta_q) for j < 32, and the 32 vectors (X_j(beta_q))_{j<32}
are independent. Lane l' of opened level-1 row q is e0 (x) delta_{l'} (x) (X_k(beta_q))_{k<64}; their span
contains g := e0 (x) delta_{l'} (x) (delta_3 + delta_35), i.e. the functional
sum_l e0[l] (m[384 + 16 l' + l] + m[c_l]).
(3) 384 + 16 l' + l < 512: subtract the coordinate functionals of (1): f := sum_l e0[l] m[c_l] is in the
span of the view rows. If pi(c_l) < 512 for all l, f' := f - sum_l e0[l] s(c_l) m[pi(c_l)] is in the span
too, f'(G r) = 0 for all r, and f'(iota D) = sum_{c_l >= 4500} e0[l] D[c_l - 4500]. For l' >= 1 the word has
data coordinates (l' = 1: l >= 4), and e0[l] != 0 by (N). Its support is inside the first 108 data words, so
it is not a multiple of q (q_A = 1, A = 3,692).
(4) The 7 words are in pairwise different final lanes; in a lane the 512 pads below 512 contain 4 of the
lane's own residue, so 508 of the 3,048 candidates; lanes are independent. QED

Checks. `negcheck.c` (exhaustive, own arithmetic): S_b(alpha_p) = 0 iff p < 2^b and S_b = 1 on
[2^b, 2^(b+1)), all p < 2^19, b < 19: 0 violations; X_a(alpha_p) = 0 for p < 32 <= a < 512 and rank 32 on
a < 32; X_{32+j}(beta_q) = X_j(beta_q) for q in [32,64), rank 32. Model runs: section 7.1.

Remarks.
1. In Rado's terms (Lemma 1 (b)): C := the 16 pads of the pad word (3, l') and the pads of the mixed word;
   T contains the |C| coordinate functionals of C and f', so kappa(C) >= |C| + 1.
2. Probability of the position event for an honest verifier (uniform distinct positions): level-0 set
   contains [0,32): 2^-243.95; level-1 set contains [32,64): 2^-293.20; with the mixer event: about 2^-576.
   Not an attack. It is the same family as L4 of `clearview.md` (low positions make the two towers visible
   at the bottom), with a data-seeing consequence when the mixer cooperates.
3. A word with l' = 0 (16 filler coordinates) gives the rank deficit without a leak (RUN: seed 14).
4. At N = 2^16 / 2^17 I found no analogue: a level-1 shell [2^s, 2^(s+1)) gives delta_j + delta_{j+2^s};
   the partner block j + 2^s is mixed only if j + 2^s >= kb, and the pad word (j, l') must be revealed by
   low level-0 positions (j < 4 with [0,32) opened), so kb <= 2^s + 3 with 2^s <= 28 queries: kb <= 19,
   while kb >= 25 for every pinned size. N = 2^13 has kb = 35 = 32 + 3 and 33 >= 32 level-1 queries.
5. Under rule P (section 5) the hypothesis is impossible (no mixed position selects a pad below 1,280), and
   Corollary P13 shows that no nc-only leak exists for any position set.

---------------------------------------------------------------------------------------------------
## 5. Rule P: a private reserve

**Rule P_rw (a change of a public rule; not in the code).** In `Layout::visit` the candidate list of final
lane lam is {pad in [16 rw, 3072) : pad mod 128 != lam} instead of {pad in [0, 3072) : ..}. Everything else
(stream, partial Fisher-Yates per lane, scales, `mask`, `extend_weights`) is unchanged. Pads below 16 rw
then mask their own message word only. rw = 80 (1,280 pads) covers nu for every pinned profile; rw = 64
suffices for N = 2^16 and 2^17. `Policy::new` must check ceil(data/128) <= SP - SP/128 with
SP := 3072 - 16 rw (1,778 >= 896: holds for every pinned size). Patch: `private_reserve_rule.diff` (not
applied, not compiled). `extend_weights` keeps <ext(q), G r> = 0 for every pi, so nothing else in the
reduction of `clearview.md` section 3 changes.

Ideal law of pi under P_rw: for each final lane a uniform injection of its NMB positions into its
CAND := SP - SP/128 candidates, independent across lanes (2,032 for rw = 64; 1,778 for rw = 80).

### 5.1 Theorem P (universal Hall property; PROVED, CERTIFIED)

Fix kmax. Let **Adm** be the class of families Gr of pairwise disjoint groups consisting of: any pad words
outside [0, rw); the mixed words of at most kmax mixed blocks; any mixed blocks containing none of these
words. Under the ideal law of P_rw,

    Pr_pi[ some Gr in Adm has no saturating matching into the pads [16 rw, 3072) ]  <=  p_priv,

    p_priv := sum over 0 <= i <= 192 - rw, 0 <= j <= 8 kmax, 0 <= h <= NMB - ceil(j/8), (i,j,h) != 0,
              tau := i + j + h - 1, 16 i <= tau <= SP, 2 tau - 16 i <= E := 16 j + 128 h
              of  C(192 - rw, i) C(8 NMB, j) C(NMB - ceil(j/8), h) C(SP - 16 i, tau - 16 i) min(1, (tau/CAND)^E).

| circuit | NMB | kmax | log2 p_priv, rw = 64 | rw = 80 |
|---|---|---|---|---|
| 3,692 (2^13) | 29 | 29 (all) | -325.928 | -319.956 |
| 30,916 (2^16) | 242 | 128 | -319.801 | -313.828 |
| 34,525 | 270 | 128 | -319.485 | -313.512 |
| 51,931 | 406 | 128 | -318.308 | -312.335 |
| 62,280 | 487 | 128 | -317.783 | -311.810 |
| 69,332 (2^17) | 542 | 96 | -317.474 | -311.501 |
| 100,656 | 787 | 96 | -316.398 | -310.425 |
| 114,581 | 896 | 96 | -316.023 | **-310.051** |

(Column rw = 80: upper bounds, machine-checked as `PrivateReserve.table_*`; six entries were printed
rounded to nearest, one unit too low in the last digit, and were corrected in the round of `rulep.md`. No
downstream number used them at that precision. Column rw = 64: rounded to nearest, not re-certified.)

In every case the sum equals its largest term to 3 decimals: (i,j,h) = (0,2,0), "two words with all 32
coordinates on one pad", C(W,2) SP / CAND^32 (exact rationals in the log). With the real sampler: factor
<= exp(114,688 * 2,032 / 2^64) < 1 + 2^-36.

Proof. Under P_rw no mixed coordinate has its pad in the reserve, so every coordinate of every group is an
edge. If some Gr in Adm has no saturating matching, Hall's theorem gives S in Gr with |N(S)| < |S|; a
minimal one has |N(S)| = |S| - 1 and every pad of N(S) has two neighbours in S (Lemma 3 of `r3k-cert.md`;
re-derived: delete a vertex, resp. the unique neighbour of a pad). Let S consist of i pad words, a set J of
j mixed words and a set H of h blocks, T := N(S), tau = i + j + h - 1. T contains the 16 i own pads; J lies in
at most kmax blocks and H avoids them, so the E = 16 j + 128 h coordinates of J u H are distinct and all of
them are mapped into T; the pads of T not owned by the pad words need two edges, the others one:
2 tau - 16 i <= E. For fixed (J, H, T): in one final lane the m coordinates of J u H receive a uniform
injection into CAND candidates of which at most tau are in T: probability
prod_{c<m} (tau' - c)^+/(CAND - c) <= min(1, tau/CAND)^m; lanes are independent: min(1, (tau/CAND)^E).
Number of (I, J, H, T): C(192 - rw, i) for I; at most C(8 NMB, j) C(NMB - ceil(j/8), h) for (J, H) (J occupies
at least ceil(j/8) blocks); C(SP - 16 i, tau - 16 i) for T. Union bound. tau = 0 (a single mixed group and
nothing else) contributes 0: there is no dead word. QED

The class Adm contains the groups of (F) (kmax >= 84 resp. 86), of (W) at N = 2^13 (kmax = 29 = all), and
of any other design with at most kmax fully covered blocks. The statement is uniform over Adm, so **the
requirement system may depend on pi, positions and challenges in any way**; no independence between K_mix
and pi is used.

**Corollary P (the mixer loss).** Under rule P_rw, for every T and every requirement system (R, Gr) for T
with R inside [0, 16 rw) and Gr in Adm, chosen as any function of (pi, positions, challenges):
Pr[ generic rank of T G over the scales < r_T(U) ] <= (1 + 2^-36) p_priv, and for random scales
Pr[rank(T G(s)) <= r_T(U) - d] <= (1 + 2^-36) p_priv + C(r_T(U), d) rho^d. (Lemma 2, Lemma 1 (a).)
The pads of [0, 16 rw) outside R are singleton clusters; put them all into Sigma.

### 5.2 Corollary P16 (N = 2^16, all four sizes, every position set; PROVED-MOD inherited)

Rule P_80 (or P_64). For data in {30,916, 34,525, 51,931, 62,280}, every pair of position sets, every q, in
the product experiment:

    Pr[ rank(V G) != rank_U(nc) + 13 ]  <=  (c_P + 1,437 + 13) rho + (1 + 2^-36) 2^-311.8
                                         =  2^-113.117 / 2^-113.199 / 2^-113.685 / 2^-114.078,

and on the complement (CV)(omega, q) holds. Hence, under rule P, **eps_CV <= 2^-113.11** at N = 2^16.
Proof. Chain of Theorem S with system (F) (reserve [0,1024), inside the private region) in place of
(S1F): (A7) is not needed; def = 0 outside an event of probability p_priv by Theorem P. QED
Inherited and needed: Proposition IND; 5.1, Lemma 5.1, Proposition C, Theorem F, E_ch with the constants of
10.4 of `r3k-rederive.md` (for the three larger sizes "by-product of the same proof, not separately
model-checked" there); Theorem R+. None of them involves the law of pi, so they hold verbatim under P.
This is statement (O') of `clearview.md` 5.4 in a stronger form: for every position set (general or not),
with rank_U(nc) in place of rank_M(nc).

### 5.3 Corollary P17 (N = 2^17; TRANSFER)

Same chain with nu = 64 (A0 = [0,64) exactly; (A) is a 64 x 64 determinant of degree 63 * 122 = 7,686),
110 block slices (44 challenge + 66 positional), |K_mix| <= 86, K' = [0,24) u [kb, kb + 86), degree of (B7)
60 (kb + 85), k <= 1,953. Constants by these formulas: c_P = 41,793 / 27,093 / 20,553 (kb = 482 / 237 / 128);
bound (c_P + 1,953 + 13) rho + 2^-310 = **2^-112.58 / 2^-113.17 / 2^-113.54**. The proofs of
`r3k-rederive.md` sections 3-8 use the geometry only through the tensor structure (16 level-0 lanes, 4 + 3
folds, 8 level-1 lanes), which is the same at 2^17; but I did not re-derive them line by line for the sample
counts [6,6,6,6,6,5,5] and no model checked Lemma 5.1 or (B7) there. Mixer part: Theorem P (PROVED).

### 5.4 Corollary P13 (N = 2^13; mixer part PROVED, (CV) OPEN)

Rule P_80, system (W). For every pair of position sets and every scale-free T of the tensor type of
section 2 (in particular T = span(nc) and T = span(nc) + span(O_s)):

    Pr[ rank(T G) != r_T(U) ]  <=  (13 + D_A + 1,343) rho + (1 + 2^-36) 2^-319.9,

D_A := the degree of the (A_80) determinant in the challenges. By the degree formula of 6.2 of
`r3k-rederive.md` transcribed to this profile D_A = 8,453, giving 2^-114.7; I did not re-derive that
formula for the fold counts of N = 2^13 (TRANSFER for the constant only). The bound is below 2^-108 for
any D_A <= 2^20, and nonvanishing of the determinant for every position set is proved in section 2.

For T = span(nc): every pad-free combination of nc rows vanishes on U, for every position set; in
particular the leak of Proposition NEG is gone. What is missing for (CV) at N = 2^13 is
r_T(U) = rank_U(nc) + 13 for T = nc + O (and Proposition C on top): Lemma 5.1 of `r3k-rederive.md` needs
108 blocks for (B7). Mixer-free. OPEN (measured: the real prover has rank 1,294 = 1,281 + 13).

### 5.5 Weaker variants (CERTIFIED; `cert_var.py`)

Rule P_g: only in g of the 16 level-0 lanes (say l >= 16 - g) a mixed position avoids the reserve [0,1024);
the other lanes keep the stock rule. Every mixed word then has g pads outside the reserve. Universal
bound as in Theorem P with the factor (tau/2032)^(g(j + 8h)) min(1, (1016 + tau)/3048)^((16-g)(j + 8h)):

    g                      0        1        2        4        5         6         8         16
    3,692 (2^13)        -17.49   -43.77   -62.58  -100.21  -119.02   -137.83   -175.45   -325.93
    62,280 (2^16)       -13.30   -35.63   -54.44   -92.06  -110.87   -129.68   -167.30   -317.78
    114,581 (2^17)      -12.31   -33.87   -52.68   -90.30  -109.11   -127.92   -165.54   -316.02

So g >= 5 already gives 2^-109 (the leading event: two words whose 2g private coordinates share one pad
and whose other coordinates are reserved). g = 8 keeps every reserve pad in the pool of half the lanes.
(For N = 2^13 this table uses the 64-word reserve; the (W) system needs 80 words there, so use P_80.)

### 5.6 What rule P costs

* 1,280 of the 3,072 pads are used once; the reused pool is 1,792. Counting margin of the opening:
  Sigma has 1,280 + (groups) <= 2,906 coordinates and the rank on pads is at most 1,816; the matching
  uses at most 1,626 of 1,792 selectable pads (table of section 2).
* Every earlier statement about the stock mixer (tier-1 bounds, Proposition D, the Boolean-fold rationale
  of the two mixer rules, the 235 kernel tests) is about a different candidate list. The matching tails
  only improve (Theorem P is uniform), the per-lane injectivity and "pad mod 128 != lane" are kept, but
  nothing was re-run.
* It does not touch L1 of `clearview.md` (Boolean folds) or the non-general position sets (they are
  covered: Corollary P16 is for every position set).

---------------------------------------------------------------------------------------------------
## 6. Certificates

### 6.1 Method
`cert.py`, `cert_priv.py`, `cert_var.py`. log2 n! for n <= 9,000 from exact integer factorials
(`math.log2` of a Python integer); every binomial + 3e-9; log2 of a ratio + 1e-12; every term + 1e-6;
log-sum-exp relative to the largest term times (1 + 1e-9). All terms of the stated index sets are summed
(no truncation). Leading terms and all headline constants as `fractions.Fraction`.

### 6.2 Stock mixer, fixed K_mix (`logs/cert.log`): log2 Pr[def >= t]

    design / geometry                          t=1      2       3       4       5        6        7        8
    (W)  2^13, reserve [0,80), 232 words     -12.105 -25.540 -39.528 -53.922 -68.636  -83.614  -98.819 -114.220
    (F)  2^16, reserve 1,024, 672 words      -15.943 -32.920 -50.480 -68.456 -86.755 -105.319 -124.108 -143.090
    (S1F) 2^16, reserve 973, 672 words       -17.121 -35.259 -53.982 -73.121 -92.584 -112.313 -132.265 -152.413
    (F)  2^17, reserve 1,024, 688 words      -15.909 -32.852 -50.378 -68.320 -86.585 -105.115 -123.869 -142.817

(identical to 3 decimals for the four sizes of 2^16 and the three of 2^17: the block vertices do not
matter). Dead-word terms, exact: 2^-12.3506, 2^-15.9671, 2^-17.1320, 2^-15.9331. Formula: section 4 of
`cv-rank.md` / Theorem X of `r3k-cert.md` (min(1, ((RES + tau)/3048)^E), RES = 1,270 / 1,016 / 966 / 1,016).

### 6.3 Rule P: tables of 5.1 and 5.5 (`logs/cert_priv.log`, `logs/cert_var.log`).

### 6.4 Constants (`logs/cert.log`, exact)
NEG: 1 - (1 - (508/3048)^16)^7 = 2^-38.5520; position events 2^-243.95, 2^-293.20.
(c_P + 1,437 + 13) rho = 2^-113.1168 / -113.1994 / -113.6852 / -114.0783 (30,219 / 28,539 / 20,379 / 15,519).

---------------------------------------------------------------------------------------------------
## 7. Forced experiments (RUN; own model `mx.c`, `gfm.h`)

Model: the nc rows of the view from the closed forms of table 1.5 of `r3k-rederive.md`, generic in N
(2^13: 1,330 rows; 2^16: 1,424; 2^17: 1,940), own GF(2^128) arithmetic (self-test against a bit-serial
multiplier at every start), ideal-law mixer with forcing options, uniform challenges and scales.
Output: rank(nc G), and at N = 2^13 also rank_M(nc) := rank[nc G | nc iota] (all 3,692 data columns);
LEAK := rank_M(nc) - rank(nc G) = the dimension of the data functionals seen by pad-free combinations of
nc rows. "ident" = the structural identities (L1) + (D6) + (Z) among the nc rows (49 / 34..279 / 137).
The model's rank for honest instances is the real prover's rank minus 13 (1,281 = 1,294 - 13 at 2^13).

### 7.1 Proposition NEG and controls (`logs/neg13.log`; N = 2^13; level-0 set = the 58 lowest rows unless stated, level-1 set = [32,64) u {0}; "dead" = all 16 pads below 512)

| seed | forcing | rank(nc G) | rank_M(nc) | LEAK | predicted |
|---|---|---|---|---|---|
| 11 | none | 1,246 | 1,246 | 0 | 0 |
| 11 | word (35,3) dead | 1,245 | 1,246 | **1** | 1 |
| 11 | the same, data columns restricted to that word | 1,245 | 1,246 | **1** | 1 (the leak is a functional of that word) |
| 12 | words (35,1..7) dead | 1,239 | 1,246 | **7** | 7 |
| 13 | word (36,3) dead (control: block 36 is not the partner of a revealed pad block) | 1,246 | 1,246 | 0 | 0 |
| 14 | word (35,0) dead (16 filler coordinates) | 1,245 | 1,245 | 0 | 0: the functional is lost on im G and on the data alike |
| 15 | word (35,5) dead; level-0 set = [0,32) + 26 random rows | 1,247 | 1,248 | **1** | 1 |
| 16 | word (35,3) dead; level-0 set random | 1,273 | 1,273 | 0 | 0 |
| 17 | word (35,3) dead; level-1 set random | 1,274 | 1,274 | 0 | 0 |
| 18 | rule P_80 (the forcing is then impossible), same positions | 1,246 | 1,246 | 0 | 0 |

Every prediction of Proposition NEG and of its controls is met.

### 7.2 Forced dead words, confined mixers, collapsed blocks (`logs/forced.log`; random positions unless stated)

"confined to [0,M)": every mixed position selects its pad below M (uniform per-lane injection into the
candidates below M), so every mixed word is dead with respect to the reserve [0,M). "collapse n": the n
first mixed blocks (128 n coordinates) are mapped onto n + 1 pads. Expected rank without loss = rows - ident.

| N, data | seed | forcing | rows - ident | rank(nc G) | rank_M | LEAK |
|---|---|---|---|---|---|---|
| 2^13 | 21 | 20 words dead w.r.t. [0,1280) (19 after repair) | 1,281 | 1,281 | 1,281 | 0 |
| 2^13 | 22 | all 8 words of block 40 dead w.r.t. [0,1280) | 1,281 | 1,281 | 1,281 | 0 |
| 2^13 | 24 | confined to [0,1280): all 232 words dead | 1,281 | 1,281 | 1,281 | 0 |
| 2^13 | 25 | confined to [0,512) | 1,281 | 1,281 | 1,281 | 0 |
| 2^13 | 29 | confined to [0,256) | 1,281 | 1,281 | 1,281 | 0 |
| 2^13 | 26 | confined to [0,512), positions of NEG (lowest 58; [32,64) u {0}) | (1,245 = rank_M) | 1,099 | 1,245 | **146** |
| 2^13 | 23 | collapse 8 (1,024 coordinates on 9 pads) | 1,281 | 1,276 | 1,281 | **5** |
| 2^13 | 27 | rule P_80 + collapse 8 | 1,281 | 1,276 | 1,281 | **5** |
| 2^13 | 28 | rule P_80, lowest positions at both levels | (special) | 1,167 | 1,167 | 0 |
| 2^16, 62,280 | 31 | none | 1,390 | 1,390 | - | - |
| 2^16, 62,280 | 32 | confined to [0,1024): all 3,896 words dead | 1,390 | 1,390 | - | - |
| 2^16, 62,280 | 33 | collapse 64 | 1,390 | 1,390 | - | - |
| 2^16, 62,280 | 34 | rule P_64 | 1,390 | 1,390 | - | - |
| 2^16, 30,916 | 35 | confined to [0,1024): all 1,936 words dead | 1,145 | 1,145 | - | - |
| 2^16, 30,916 | 36 | confined to [0,512) | 1,145 | 1,145 | - | - |
| 2^17, 114,581 | 41 | none | 1,803 | 1,803 | - | - |
| 2^17, 114,581 | 42 | confined to [0,1024): all 7,168 words dead | 1,803 | **1,766** | - | - |
| 2^17, 114,581 | 43 | rule P_64 | 1,803 | 1,803 | - | - |

(At 2^16 / 2^17 the model does not compute rank_M: no data columns; rows - ident equals the rank measured on
the executing prover minus 13 in the three unforced cases: 1,403 / 1,158 / 1,816.)

Reading.
1. **Dead words with generic positions cost nothing** as long as no true (cluster-level) Hall violation is
   created: all mixed words dead at 2^13 (three reserves) and 2^16 (two sizes): no loss. The matching
   criterion with a rigid reserve is a proof artifact there.
2. **True Hall violations cost rank even with generic positions** (Lemma 1 (b) is sharp):
   * seed 23 / 27: 8 of the 29 mixed blocks on 9 pads: loss 5, and the 5 lost directions are data-seeing
     (LEAK 5). kappa(C) - |C| >= 5 for the 9 pads. Rule P does not make this impossible, it makes it
     improbable (it is among the events of Theorem P).
   * seed 42 (2^17): confining all mixed coordinates to 1,024 pads leaves 1,024 clusters + 2,048 singleton
     pads; Lemma 1 (b) with C = [0,1024): rank <= 1,024 + r_T(pads of words [64,192)); measured 1,766, so
     r_T on those 128 pad words is 742 and 37 units are lost. This is a capacity violation (too few
     clusters), not a dead-word effect: at 62,280 words the same confinement loses nothing (1,390 fits).
3. Adversarial positions and dead words together: seed 26, LEAK 146.
4. Rule P: no loss in the honest and in the adversarial-position runs (seeds 18, 28, 34, 43).
Each line is one instance; these runs are evidence for the reading, not proofs.

---------------------------------------------------------------------------------------------------
## 8. The three routes of the task

(a) "A dead word costs no rank": FALSE in general (Proposition NEG), true in every forced instance with
    generic positions that does not create a cluster-level violation (7.2). The reserve cannot be moved off the forced pads; where no pad is forced, the
    exact condition is positional (Proposition R). An exchange argument in the style of `t100-dead.md`
    (Theorem X, Lemma Y) repairs one dead word at a time and would bring the stock bound to about 2^-30
    to 2^-45; I did not pursue it, because it cannot reach 2^-105 without the theta_j of Proposition R and
    because rule P removes the event altogether.
    "The true Hall failure probability" with no reserve inside the candidate sets: Theorem P, 2^-310.
(b) A determinant argument in the scales needs one nonzero term = one partial transversal of full rank
    (Lemma 1 (a)); the combinatorial property of pi is exactly "max over partial transversals of r_T =
    r_T(U)", and by Lemma 1 (b) its failure is a pad set C carrying more than |C| independent elements of
    T. For the stock mixer this property depends on the positions (NEG); under rule P it holds with
    probability >= 1 - 2^-310 uniformly.
(c) Section 2: 672 (688) words and one coordinate per remaining block at 2^16 (2^17); all 232 words at
    2^13; slack 166 to 1,448 pads under P_80.

---------------------------------------------------------------------------------------------------
## 9. Gaps

1. Stock mixer: theta_1..theta_6 of Proposition R (OPEN). Without them: 2^-17.12 (2^16), 2^-15.9 (2^17,
   TRANSFER), mixer part 2^-12.1 at 2^13.
2. Rule P is not implemented. Patch not compiled; no prover run; `PAD_WORDS`, the reserve bound and the
   candidate rule would have to be bound in the frame / key digest (L5 of `clearview.md`).
3. Corollary P16 inherits Proposition IND, 5.1, Lemma 5.1, Proposition C, Theorem F, Theorem R+, and the
   constants c_P of the three larger sizes (not model-checked by their author). Corollary P17 is a TRANSFER.
4. N = 2^13: Lemma 5.1 analogue (the 13 coefficient directions on U) missing; mixer-free.
5. My model has no coefficient rows; NEG and the forced runs are statements about nc rows (enough for a
   (CV) violation, which needs one bad combination; not enough to certify (CV) in the no-loss runs).
6. Float sums with margins; one author; no Lean.
7. The exchange-repair bound for the stock mixer (2^-30 to 2^-45) is an estimate, not a theorem.

---------------------------------------------------------------------------------------------------
## 10. Files (`/tmp/claude-0/s/819529963963/scratchpad/rs/mixer/`)

| file | content |
|---|---|
| `gfm.h` | own GF(2^128) (carry-less multiply, bit-serial reference, PRNG) |
| `mx.c` (binary `mx2`; `mx` = the first build, without `maxpad=`) | nc-row model for N = 2^13 / 2^16 / 2^17 with forced mixers: `logn= data= seed= pos0= pos1= priv= maxpad= dset= ndead= deadword=k,l' deadallin=k deadblock=k collapse=n dataword=k,l' ranku=1` |
| `negcheck.c`, `logs/negcheck.log` | exhaustive checks of the field facts of Proposition NEG |
| `cert.py`, `logs/cert.log` | stock fixed-K tails, dead-word terms, exact constants |
| `cert_priv.py`, `logs/cert_priv.log` | Theorem P |
| `cert_var.py`, `logs/cert_var.log` | rule P_g |
| `runA.sh`, `logs/neg13.log` | NEG runs and controls |
| `runB.sh`, `logs/forced.log` | forced dead words, collapsed blocks, confined mixers, rule P |
| `private_reserve_rule.diff` | the rule as a patch (not applied, not compiled) |
