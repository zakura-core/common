# rankstmt: the rank statement (CV) of the BEEP opening at 3,072 pads: consolidated statement

Consolidation of the round "prove the rank statement" (final audit: section 11): attack notes `rs-geoms.md`, `rs-mixer.md`,
`rs-cross.md`, `rs-special.md`, `rs-force.md` and the adversarial review `rs-review.md` (same directory).
Where this note and one of those differ, this note is the corrected version; section 9 lists every repair
and every cut. It continues `clearview.md` (the reduction of clear-view zero knowledge to (CV)) and
replaces its sections 5.2, 5.4, 5.5 and 11 item 1 as the latest state of the rank statement.

Later round (the rule change of section 3.4 machine-checked in part, implemented on scratch copies and
run; N = 2^13 re-examined): `rulep.md` and `rp-*.md` in this directory. Where they differ from this note
on rule P_80 or on H51, `rulep.md` is the corrected version; the entries changed here for that reason
are the key-switch authorization row of the table in section 0, the N = 2^13 item of 3.4, the sentence on
H51 in 3.5 and the last row of the table in section 8.

Scope. Hinoki as the crate runs it (both Merkle trees salted), BEEP opening over F = GF(2^128), compact
mask, **`PAD_WORDS` = 3,072 only**. The crate constant is 2,048 (`pcs/beep/compact_mask.rs` l.18); every
run of this round used scratch models or the scratch 3,072-pad build of the earlier round; nothing under
`crates/*/src` was changed. Nothing here is about 2,048 pads. The eight pinned circuits (section 1).
Model: one proof, honest prover, honest verifier, ideal-transcript game G_int, as in `clearview.md`.

Status words. PROVED: complete argument on paper in the cited note, re-derived or read by the reviewer,
modulo the INHERITED items listed in 1.3; nothing is machine-checked. INHERITED: taken from an earlier
round (`r3k-rederive.md`, `cv-rank.md`, `t100-indep.md`), read, not re-derived in this round. TRANSFER: an
inherited proof written for N = 2^16 used at another geometry with only its parameter-dependent inputs
re-derived. CONDITIONAL: proved modulo a named hypothesis that is OPEN. RULE CHANGE: a statement about a
protocol with a changed public rule; the rule is not in the code, not compiled, not run through the
prover. MEASURED: exact computation on finitely many instances; evidence for those instances only. OPEN:
neither proved nor refuted.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The target, eps_CV <= 2^-100 for every pinned circuit under the current rules with a complete proof, is
NOT reached, for any circuit.** Five lines and a review failed to close it. No claimed theorem was found
wrong; three statements were repaired (section 9).

eps_CV := sup over claim vectors q of Pr[(CV) fails], probability over the mixer seed, the scales, the
field challenges of the opening and both position sets (honest verifier), in the product experiment of
Proposition IND (INHERITED).

| circuit | N | data words | eps_CV PROVED, current rules (stock `Layout::visit`), every position set | CONDITIONAL, current rules | RULE CHANGE "mixed positions never select pads below 1,280", every position set | cheapest (CV)-failure event known: honest probability (PROVED + MEASURED; a lower bound on eps_CV) | 2^-100 proved? |
|---|---|---|---|---|---|---|---|
| IronwoodJoinSplit<2> (pinned Recovery) | 2^16 | 30,916 | **2^-17.12** | 2^-110.48 if d_pos >= 7 | 2^-113.11 | 2^-476.00 | **no** |
| OrchardRecovery | 2^16 | 34,525 | **2^-17.12** | 2^-110.59 if d_pos >= 7 | 2^-113.19 | 2^-475.84 | **no** |
| SaplingRecovery | 2^16 | 51,931 | **2^-17.12** | 2^-111.27 if d_pos >= 7 | 2^-113.68 | 2^-475.25 | **no** |
| payment, first key | 2^16 | 62,280 | **2^-17.12** | 2^-111.78 if d_pos >= 7 | 2^-114.07 | 2^-474.99 | **no** |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | **2^-16.87** (TRANSFER) | 2^-109.48 if d_pos >= 7 | 2^-112.58 (TRANSFER) | 2^-478.84 | **no** |
| payment, second key | 2^17 | 100,656 | **2^-16.87** (TRANSFER) | 2^-107.86 if d_pos >= 7 | 2^-113.17 (TRANSFER) | 2^-478.30 | **no** |
| key-switch validity | 2^17 | 114,581 | **2^-16.87** (TRANSFER) | 2^-106.71 if d_pos >= 7 | 2^-113.54 (TRANSFER) | 2^-478.11 | **no** |
| key-switch authorization | 2^13 | 3,692 | **no bound** | 2^-12.81 under H51; 2^-103.21 under H51 and HW_7 | **no bound**; per position pair with W51(pos): 2^-113.96 (2^-110.90 by the older route); W51 (equivalent to H51) is false on explicit position sets, every family found has probability at most 2^-278.49; Pr_positions[not W51] unbounded (`rp-ks13.md`, `rulep.md`) | **2^-405.27**, generic challenges | **no** |

Reading of the table.
* The failure events of the seventh column use two Boolean last fold challenges at N = 2^16 and 2^17
  (generic challenges there: 2^-659 to 2^-675) and fully generic challenges at N = 2^13 (section 6).
* Column 4 is the result of the round. It is new for six circuits (they had no bound) and improves the
  pinned Recovery circuit from 2^-15.57 to 2^-17.12. It is still a dead-word bound and not a cryptographic
  error.
* 99% of 2^-17.12 (2^-16.87) is one event of the mixer seed (union bound 2^-17.132 / 2^-16.884): one of
  672 (688) designated mixed words has all 16 of its pads inside a rigid reserve of 973 (982) pads that the
  proof sets aside; the rest is the other Hall violators. It is a limit of the proof. In every forced instance of that event at N = 2^16 and 2^17 the rank was still correct.
* At N = 2^13 nothing is proved without hypotheses, with or without a rule change, and the technique has
  a real obstruction there: for the stock mixer, sup over position sets of Pr over the mixer of a (CV)
  failure is at least 2^-35.21 (section 6.1), so no statement of the form "for every position set, at most
  2^-100 over the mixer" is true. A 2^-100 statement at 2^13 must use the joint law of positions and mixer.
* Nothing found suggests that the true eps_CV is anywhere near 2^-100. The cheapest failures known have
  honest probability 2^-405 (2^13), 2^-476 (2^16), 2^-479 (2^17). What is missing is a proof.

**Is the prover-side rank check now the recommended route?** Yes, if an error of 2^-100 is required for
all eight circuits without waiting for new mathematics (section 8). Under the current rules no line
reaches it for any circuit; the public rule change reaches it on paper for seven circuits and for none
unconditionally at N = 2^13.

---------------------------------------------------------------------------------------------------
## 1. Setting, parameters, hypotheses

### 1.1 Policy parameters (READ; recomputed by the reviewer from `Layout::visit`)

Recovery ladder `beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, query work 18:
`Policy::new(15 or 16, [6,8], 18, 3, data, Some([14,10]))` (N = 2^16),
`Policy::new(17, [6,8], 18, 3, data, Some([14,10]))` (N = 2^17). Key-switch authorization `4-7~12-11`,
grinding 13 (N = 2^13). First fold 4 (16 level-0 lanes), second fold 3 (8 level-1 lanes), 128 final lanes.
Index j = 128 k + 16 l' + l (block k, level-1 lane l', level-0 lane l); word a = 8k + l'.
Pads = coordinates [0, 3,072) = words [0,192) = blocks [0,24). kb := first_block/128. Zero region =
blocks [24, kb). Mixed blocks [kb, NB), B = NB - kb. U := pads and mixed coordinates; K_U its blocks.

| circuit | N | data | kb | Z = kb - 24 | B | NB | level-0 queries (rows) | level-1 queries (rows) | DEEP points s_0..s_6 | view rows n | k* | n - k* |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| key-switch authorization | 2^13 | 3,692 | 35 | 11 | 29 | 64 | 58 (2^13) | 33 (2^13) | 5,5,5,5,5,5,5 | 1,344 | 50 | 1,294 |
| IronwoodJoinSplit<2> | 2^16 | 30,916 | 270 | 246 | 242 | 512 | 38 (2^18) | 28 (2^17) | 6,6,6,5,5,5,5 | 1,438 | 280 | 1,158 |
| OrchardRecovery | 2^16 | 34,525 | 242 | 218 | 270 | 512 | same | same | same | 1,438 | 252 | 1,186 |
| SaplingRecovery | 2^16 | 51,931 | 106 | 82 | 406 | 512 | same | same | same | 1,438 | 116 | 1,322 |
| payment, first key | 2^16 | 62,280 | 25 | 1 | 487 | 512 | same | same | same | 1,438 | 35 | 1,403 |
| IronwoodJoinSplit<5> | 2^17 | 69,332 | 482 | 458 | 542 | 1,024 | 38 (2^19) | 28 (2^18) | 6,6,6,6,6,5,5 | 1,954 | 492 | 1,462 |
| payment, second key | 2^17 | 100,656 | 237 | 213 | 787 | 1,024 | same | same | same | 1,954 | 247 | 1,707 |
| key-switch validity | 2^17 | 114,581 | 128 | 104 | 896 | 1,024 | same | same | same | 1,954 | 138 | 1,816 |

k* = (level-1 queries) + s_6 + Z + 1: the identities (L1), (D6), (Z) and the claim relation of
`clearview.md` 5.1. Row model: `rs-special.md` section 1 (tensor table), `rs-geoms.md` section 1.
MEASURED: two row models of this round agree with the executing prover's pad matrix entry
by entry (rs-force: 15 dumps at all eight data sizes, 0 mismatches; rs-geoms: 3 dumps, one per N, 0
mismatches; the final audit added 2 fresh dumps for rs-force's model, section 11). The models of rs-mixer
(nc rows only), rs-cross and rs-special were not compared entry by entry. The data side of the models was not compared with the prover (the harness dumps the pad
matrix only).

### 1.2 The experiment

**Product experiment** (conclusion of Proposition IND). The pad selection pi has the law of
`Layout::visit`; against the ideal law (per final lane an independent uniform injection of the B mixed
positions into the lane's 3,048 admissible pads) the likelihood ratio is at most 1 + beta,
beta <= 2^-35.6. The scales are independent uniform on F \ {0}. The field challenges are independent
uniform on F, x_0 on F \ {0}. Positions are distinct within each level. pi, scales, challenges, positions
are independent. rho_F := 1/(2^128 - 1).

### 1.3 Inherited statements (used by every bound of section 3; re-derived by nobody in this round)

I1. Proposition IND: the honest prover's public datum in G_int is within eps_coll of the product
    experiment.
I2. `r3k-rederive.md`: Lemma P, Lemma T, Theorem R+ (rank through the scales from a partial transversal),
    identities 5.1 to 5.3, Proposition C (the 13 coefficient directions; bad event delta_d), Lemma 5.1
    (the 13 functionals O_s independent modulo span(nc) on F^U; uses the geometry through (A), (B7)), and
    that (D3) is a nonzero polynomial with the degree counts 15, 18, 39 of (D2), (D3), (C). The reviewer
    READ these line by line without finding an error and did not redo them.
I3. Lemma S1 of `cv-rank.md` (re-derived by the reviewer for general (nu, nu7)).
I4. Real sampler against the ideal per-lane injection (the factor 1 + beta).
I5. For Theorem SZ'' only: the claim chain lam_claim and the degree bound D = 216,676 / 1,828,066 /
    3,678,448 (N = 2^13 / 2^16 / 2^17).
At N = 2^17 I2 is a TRANSFER: Lemma 5.1 and Proposition C were read for the fold-sample counts
[6,6,6,6,6,5,5] with their parameter-dependent inputs ((A), (B7), block-slice counts 44 + 66 = 110)
re-derived; nobody re-derived them line by line and the row table at 2^17 rests on the entrywise
agreement with the prover dumps.

---------------------------------------------------------------------------------------------------
## 2. The corrected rank statement

Notation. V = V_q: the n x N matrix of the opening view for claim vector q; nc: its n - 14 rows other
than the fold coefficients (independent of q and of the scales); G = G(pi, s): the pad map, N x 3,072;
iota: the data embedding. M := iota(F^A) + G(F^3072), the span of honest messages, inside F^U.
rank_M, rank_U: rank on M, on the coordinates of U. (CV)(q): every combination of view rows that
vanishes on im G has data part proportional to q.

**Lemma U (PROVED; `rs-special.md` 6.2, re-derived by the reviewer; needs I5's claim chain).** For all
(pi, s, challenges, positions, q):

    rank(V_q G) <= rank(nc G) + 13 <= rank_M(nc) + 13 <= rank_U(nc) + 13,

and if rank(V_q G) = rank_M(nc) + 13 then (CV)(q) holds.

**The rank statement (RS).** For every fixed q:

    Pr[ rank(V_q G) != rank_U(nc) + 13 ] <= eps_RS,          hence eps_CV <= eps_RS.

Four points of form, each of which an earlier formulation got wrong or left loose.

1. **Only the sufficient direction holds.** rank(V G) = rank_U(nc) + 13 implies
   rank(V G) = rank_M(nc) + 13, which implies (CV). Neither converse holds in general (M is a proper
   subspace of F^U when the data does not fill the first mixed block). "(RS) fails" is not "(CV) fails".
2. **Not "rank = n - k*".** rank_U(nc) is below its generic value n - k* - 13 on position sets that are
   not in general position (probability 2^-11.133 / 2^-20.945 / 2^-22.945 for the leading family at
   N = 2^13 / 2^16 / 2^17). The right-hand side is the actual rank_U(nc), which is explicit:

   **Theorem K (a) (PROVED for every position set, every geometry, all challenge values with no fold
   challenge in {0,1}; `rs-special.md` section 3; re-derived by the reviewer).**
   rank_U(nc) <= 4 + 2 (s_0 + .. + s_5) + s_6 + 15 Q0 + |K_U| + 7 r1(P) + rx(P; e1), where r1 is the rank
   of the opened level-1 block slices on K_U and rx the rank of the level-0 word slices modulo the level-1
   lanes and final words (two small matrices built from the positions and (x_4, x_5, x_6)).
   (b) Equality for generic challenges: PROVED at N = 2^16, 2^17 (reviewer: READ, not re-derived; not
   load-bearing for any bound); OPEN at N = 2^13 for general position sets, MEASURED on every set tried.
   The relations among view rows are (Z), (L1), (D6) and 7 (Q1 - r1) + (Q0 - rx) further ones, all of
   them identities on F^U that involve no data. The leading special family (Proposition F, PROVED): all
   2^(L-1) level-1 positions of length L opened together with a level-0 position whose class has length
   L; L = 0, 1 is the family "level-0 position below 8 with level-1 position 0, or 8..15 with 1".
   Special position sets are not excluded by any theorem of section 3: the theorems are stated with
   rank_U(nc), whatever it is, and their challenge conditions (A), (A7), (B7) are nonzero polynomials for
   every set of distinct positions (re-derived by the reviewer).
3. **Quantifier order.** Every bound is: for each fixed q and each fixed pair of position sets, a
   probability over (pi, scales, challenges). The bound is uniform in q, which is what eps_CV needs. The
   sentence "on the complement (CV) holds for every q" (in `cv-rank.md` and three notes of this round) is
   not what is proved: the bad event of Proposition C depends on q. For a fixed public datum (CV) is false
   for adversarial q (`clearview.md` L3).
4. **Necessarily probabilistic in the challenges.** With Boolean fold challenges (CV) fails
   (`clearview.md` L1); the theorems exclude x_g in {0,1} at a cost of 13 rho_F.

**Certificate form (PROVED given I5; `rs-special.md` 6.3-6.5; re-derived by the reviewer).**
(O'')(pi, P): the generic rank over F(s, challenges) of V_0 G equals the generic rank of the nc rows on M,
plus 13. **Theorem SZ''**: if (O'')(pi, P) holds then for every q,
Pr_{s, challenges}[(CV)(q) fails] <= D rho_F (2^-110.275 / 2^-107.198 / 2^-106.189 for N = 2^13 / 2^16 /
2^17), with no excluded position sets and no extra 2^-128 event. Hence
eps_CV <= eps_O'' + D rho_F with eps_O'' := Pr_{pi, P}[not (O'')(pi, P)]. (O'')(pi, P) is certified
one-sidedly by one exact rank computation at one point (Proposition C1) and two-sidedly with error
D rho_F (Proposition C2). eps_O'' itself is bounded only through section 3 (the theorems there bound
eps_CV directly and do not pass through SZ''); no note bounded it separately.

---------------------------------------------------------------------------------------------------
## 3. Theorems, per geometry

Common objects. T := span(nc) + span(O_s : s in S*), the scale-free space of `r3k-rederive.md` section 2
(13 chosen sources). nu := Q0 + 2 + s_0 + s_1 + s_2 + s_3 = 63 / 64 / 80 (N = 2^16 / 2^17 / 2^13),
nu7 := nu - s_3 = 58 / 58 / 75. Reserve R0 := lanes {0, 8..15} of the pad words below nu and lanes 1..7
of the pad words below nu7: |R0| = 973 / 982 / 1,245 pads; at most s = 966 / 975 / 1,236 of the 3,048
candidates of any final lane are reserved (recomputed by the reviewer). Block slices: 42 + 66 = 108
(2^16), 44 + 66 = 110 (2^17), 39 + 91 = 130 (2^13); kappa := (number of block slices) - 24 = 84 / 86.

The chain (all N):

    rank(V G) <= rank_U(nc) + 13                         Lemma U / 5.1 of r3k-rederive, all challenge values
    rank(V G) >= rank(T G) - delta_d                     Proposition C (I2)
    rank(T G) >= rank(T restricted to Sigma) - delta_s   Theorem R+ (I2), Sigma a partial transversal
    rank(T restricted to Sigma) = rank_U(T)              Theorem F + a matching (this round)
    rank_U(T) = rank_U(nc) + 13                          Lemma 5.1 (I2) at 2^16, 2^17; hypothesis H51 at 2^13

### 3.1 Theorem F (PROVED, all N; `rs-geoms.md` section 4; re-derived by the reviewer)

Assume no fold challenge in {0,1}, (A) and (A7) (the nu, resp. nu7, stage-1 slice vectors independent on
the first nu, resp. nu7, pad words; nonzero polynomial conditions of degree 3,038 / 3,150 / 3,318 and
2,508 / 2,508 / 2,738 for every set of distinct positions). Let D1 be the span of all block slices as
functions on K_U and K1 a set of blocks on which D1 restricts injectively. If Sigma contains R0, covers
every word of every block of K1 and one word of every block of K_U, then every element of T vanishing on
Sigma vanishes on U. K1 may depend on positions and challenges; no independence of the challenge slices
modulo the positional ones and no positional distance is needed. Since Q1 >= 24, K1 can be taken as
[0,24) u K_mix with K_mix at most kappa mixed blocks.

### 3.2 Theorem U: current rules, every position set, N = 2^16 and 2^17 (PROVED; TRANSFER at 2^17)

`rs-geoms.md` section 5; the same statement at 2^16 was obtained independently as Theorem S of
`rs-mixer.md` 3.1. Re-derived by the reviewer, tails recomputed.

**Theorem U.** N = 2^16 or 2^17, any of the seven data sizes, 3,072 pads, stock `Layout::visit`, Policy
parameters of 1.1. For every pair of position sets and every fixed q, in the product experiment,

    Pr[ rank(V G) != rank_U(nc) + 13 ] <= c_U rho_F + (1 + beta) p_fix,

    p_fix := sum over (i, j, h) != 0, tau := i + j + h - 1, 16 i <= tau <= rho, 2 tau - 16 i <= 16 j + 128 h of
             C(192 - nu, i) C(8 kappa, j) C(B, h) C(rho - 16 i, tau - 16 i) min(1, ((s + tau)/3,048)^(16 j + 128 h)),

rho := 3,072 - |R0| = 2,099 / 2,090; c_U = 28,263 / 26,583 / 18,423 / 13,563 (30,916 / 34,525 / 51,931 /
62,280) and 41,731 / 27,031 / 20,491 (69,332 / 100,656 / 114,581). Numerically
**log2 p_fix = -17.1211 (all four sizes of 2^16) and -16.8711 (all three of 2^17)**; the dominant term is
one dead word, 8 kappa (s/3,048)^16 = 2^-17.1320 / 2^-16.8840 (exact rationals). So

    eps_CV <= 2^-17.12 (N = 2^16),   eps_CV <= 2^-16.87 (N = 2^17).

Proof sketch (full proof in the note). K_mix := a column-basis completion of D1 chosen from (positions,
challenges) by a fixed rule; it is independent of pi. Bipartite graph: left = the pad words [nu, 192),
the 8 |K_mix| words of K_mix, one vertex per other mixed block; right = the pads outside R0; a mixed
coordinate is an edge to its pad if that pad is outside R0. A left-saturating matching gives a partial
transversal Sigma containing R0 that satisfies Theorem F. A minimal Hall violator has |N(S)| = |S| - 1,
all its mixed coordinates in R0 u N(S); per final lane the coordinates are a uniform injection: the sum.
Because K_mix is independent of pi, one fixed-K tail suffices; there is no hidden union (checked by the
reviewer). Remaining bad events: the challenge conditions (c_E rho_F), not (A7), delta_s >= 1
((n - 1) rho_F), delta_d >= 1 (13/2^128). QED

Hypotheses, named: I1 to I4; honest verifier; distinct positions; Policy parameters of 1.1;
`PAD_WORDS` = 3,072; stock mixer. At N = 2^17 additionally the TRANSFER of I2.

The tails are long-double / float log-sums with every term rounded up by the authors and recomputed by
the reviewer to the printed digits; they are not exact-rational certificates. The leading terms are exact.

**Why the technique stops here.** A transversal that contains a rigid reserve inside the candidate sets
cannot cover a word whose 16 pads all lie in the reserve. With the 1,024-pad reserve
Pr[some of the 672 required words is dead] >= 2^-15.9671 (exact Bonferroni bound, PROVED); with R0 the
dead-word term is 2^-17.132, which is essentially all of p_fix. A smaller rigid reserve would lower the
number but not remove the event (the author's estimate, not a theorem: a type-0 space of dimension about
660 must be pinned on pad words, so about 650 reserved pads and about 2^-26.6 at best).

### 3.3 Conditional statements under the current rules, N = 2^16 and 2^17 (hypotheses OPEN)

All three hypotheses are statements about fixed constants of the two novel-basis towers (level-0 block
slices X_{8k}(alpha_p), level-1 block slices X_k(beta_q)), across the two families.

* **Theorem C (CONDITIONAL on d_pos >= d; `rs-geoms.md` section 6; re-derived by the reviewer).** d_pos :=
  the least number of mixed blocks carrying the support, within K_U, of a nonzero combination of the 66
  positional block slices. For position sets with d_pos >= d:
  Pr[rank(V G) != rank_U(nc) + 13] <= (c_U + (sum c_i)(kb + kappa - 2 + d)) rho_F + (1 + beta)(p_nul[d] +
  p_big + p_IH), with sum c_i = 443 / 455, p_big <= 2^-221, p_IH <= 2^-200. At d = 7:
  2^-110.48 / -110.59 / -111.27 / -111.78 (2^16) and 2^-109.48 / -107.86 / -106.71 (2^17); at d = 8 the
  last two are 2^-110.56 / -111.12. "d_pos >= 7 for every position set" is OPEN. MEASURED: d_pos >= 8
  certified for 20 of 20 random position sets at each of the seven circuits; not certified for one
  structured family at 114,581 (level-1 positions below 256; the certificate is too coarse there, d_pos
  was not determined). Lemma LP (PROVED, `rs-special.md` 5.2): d_pos >= d_mix, the minimum weight on the
  mixed blocks of the code of the non-low positions; the special families of section 2 consist of low
  positions and create no new positional condition.
* **Theorem M' (CONDITIONAL on (XF) and m = 1; 30,916 data words only; `rs-cross.md` section 3;
  re-derived by the reviewer).** (XF): the level-0 block slices of the distinct high classes are
  independent modulo the high level-1 block slices on the full set of mixed blocks. m: the largest number
  of opened level-0 rows >= 2^11 in one class. Under (XF) and m = 1: 2^-110.48; under (XF) and m <= 2:
  2^-66.99. Honest positions have m >= 2 with probability 2^-5.7, so even with (XF) for every position
  set this proof gives only about 2^-72.7 at 30,916 words. (XF) is OPEN; MEASURED on 20,000 honest and
  10,000 structured position sets with 0 failures between distinct points. Proposition W, on which
  Step 3 rests, is proved for kb = 270 only.
* **Proposition R (CONDITIONAL on theta_j; 30,916 data words; `rs-mixer.md` 3.3).** With theta_j := sup
  over fixed sets B of at most j mixed blocks of Pr over honest positions that a nonzero positional
  combination vanishes off B: eps <= (constant) rho_F + (1 + beta)(sum_{j <= 7} p_j theta_j + p_8),
  log2 p_j = -15.574, -32.190, -49.387, -66.998, -84.930, -103.126, -121.544, log2 p_8 = -140.156. The
  target needs theta_1 <= 2^-92, .., theta_6 <= 2^-5. Nothing better than theta_j <= 1 is proved.

What is proved about the cross-family question: within one family alone (Proposition W, kb = 270); and
(EXHAUSTIVE, three geometries, recomputed by the reviewer with independent GF(2^128) code) the tails
(S_b(beta_q))_{b >= w} and (S_{b+3}(alpha_{8c}))_{b >= w} coincide iff q, c < 2^(w+1) and bit_w(q) =
bit_w(c), i.e. tensor-type coincidences exist only at the bottom of the towers. This does not prove any
of the three hypotheses. The only general tool, a degree count, gives about 2^-9 per position where
2^-85 is needed (`rs-cross.md` section 5).

### 3.4 Changed public rules (RULE CHANGE; not implemented, not compiled, not run through the prover)

**Rule P_rw (private reserve).** In `Layout::visit` the candidate list of a final lane is the pads in
[16 rw, 3,072) not congruent to the lane, instead of [0, 3,072). rw = 80 (1,280 pads) serves all eight
circuits. Patch: `experiments/models/rs/mixer/private_reserve_rule.diff` (not applied).

* **Theorem P (PROVED; `rs-mixer.md` 5.1; re-derived, all 16 table entries recomputed by the reviewer).**
  Under the ideal law of P_rw, the probability that some admissible requirement system (any pad words
  outside the reserve words, the words of at most kmax mixed blocks, any other mixed blocks) has no
  saturating matching is at most 2^-310.05 (rw = 80, worst circuit; 2^-316.02 for rw = 64). The statement
  is uniform over the class, so the system may depend on pi, positions and challenges.
* **Corollary P16 (PROVED modulo I1-I4).** Rule P_80, N = 2^16, every position set, every fixed q:
  Pr[rank(V G) != rank_U(nc) + 13] <= (c_P + 1,437 + 13) rho_F + 2^-311.8 =
  **2^-113.117 / -113.199 / -113.685 / -114.078** (30,916 / 34,525 / 51,931 / 62,280).
* **Corollary P17 (TRANSFER).** N = 2^17: **2^-112.58 / -113.17 / -113.54**.
  (Theorem R of `rs-geoms.md` gives the same with slightly better constants, 2^-113.21 .. 2^-114.27 and
  2^-112.65 .. 2^-113.68; the difference is fixed K_mix against the universal class, not a contradiction.)
* **N = 2^13: no unconditional (CV) bound under the rule.** Corollary P13 (PROVED, mixer part): for T =
  span(nc) and T = span(nc) + span(O_s), Pr[rank(T G) != rank_U(T)] <= 2^-114.7 for every position set;
  in particular no nc-only leak exists and the failures of section 6.1 are impossible. Missing: Lemma 5.1
  at this geometry (H51 below). Per position pair with H51(pos): 2^-110.90 (Theorem 13); 2^-113.96 by
  Theorem KS13 of `rp-ks13.md`. H51(pos) is false for explicit position sets, so neither is a bound on eps_CV.
* Not established: that the other parts of the security analysis (tier-1 statements that count on pad
  reuse, Proposition D, the 235 kernel tests) are indifferent to the rule; every earlier measurement is
  about the stock candidate list. The rule P_g table of `rs-mixer.md` 5.5 was not checked by the reviewer.

**Seed rule (RULE CHANGE; 30,916 data words only; Corollary S of `rs-cross.md`, PROVED modulo I1-I4).**
"The prover redraws the mixer seed until the graph H(seed) of `cv-rank.md` section 4 has a
left-saturating matching" (a predicate of the seed and the layout only; rejection probability at most
2^-15.57). Then for every position set and every fixed q: Pr[(CV) fails] <= 184,642 rho_F = 2^-110.50.
No corresponding graph was designed for the other seven circuits.

### 3.5 N = 2^13 (key-switch authorization, 3,692 data words): nothing unconditional

What carries over (PROVED): the conditions (A) (nu = 80), (A7) (nu7 = 75), Lemma S1 with the 1,245-pad
reserve, Theorem R+, Proposition C, the upper bound, rank_U(nc) <= 1,281.

What breaks. (i) There are 130 block slices on 53 blocks: D1 is everything, a column basis is all of K_U,
and all 232 mixed words must be covered. (ii) Lemma 5.1 has no proof: its block-level stage needs 108
blocks. At word level the positional generators already span 210 of the 212 dimensions of the odd lanes,
so the missing statement is again a cross-family rank statement about fixed constants.

Hypotheses (challenge-free, per position set, each decidable by one exact rank computation):
* **H51(pos)**: generic rank_U(T) = generic rank_U(nc) + 13.
* **HW_d(pos)**: for every set D of fewer than d mixed words, the generic rank of T on U without the
  coordinates of D equals generic rank_U(T). HW_1 is empty; HW_d can hold only for d <= 8.

**Theorem 13 (CONDITIONAL on H51(pos) and HW_d(pos); `rs-geoms.md` section 8; degree sum recomputed by
the reviewer).** Current rules, position sets satisfying both, every fixed q:

    Pr[ rank(V G) != rank_U(nc) + 13 ] <= (7,469 + 132,780 (1 + [d > 1])) rho_F + (1 + beta) p_def[d],

    d                1        2        3        4        5        6        7         8
    log2 bound    -12.813  -26.849  -41.450  -56.462  -71.797  -87.398  -103.212  -109.939

(2^-12.81 under H51 alone; 2^-103.21 with HW_7; 2^-109.93 with HW_8.)

**HW_2 is FALSE for some position sets** (section 6.1), so HW_d is a genuine restriction and the theorem
gives no bound for the honest distribution of positions without a bound on Pr_positions[not HW_d], which
nobody has. H51 is certified on every random position set tried and is FALSE on explicit special sets
(`rp-ks13.md` section 5: defect 1 on 20 position pairs, each family found of honest probability at most
2^-278.49; correction of the earlier wording "OPEN for every position set"); H51 failing would not by
itself be a (CV) failure, and on four failing sets rank_U(V_0) = rank_U(nc) + 13 still holds.
MEASURED: H51 certified for 27 random position sets and one real-prover dump; HW_8 certified for two
random position sets and HW_7 for a third (exhaustive search over unions of word groups).

---------------------------------------------------------------------------------------------------
## 4. Composed clear-view bound

Theorem RED (`clearview.md` 3.3, PAPER): eps_int <= eps_pre + eps_CV in G_int, with
eps_pre <= n_P * 2^-260.99 (Theorem L; n_P = 29 / 129 / 139 measured for key-switch authorization,
IronwoodJoinSplit<2>, key-switch validity: below 2^-253; n_P not measured for the other five). Not
re-derived in this round. With section 3:

| circuits | eps_pre + eps_CV, current rules, 3,072 pads | status |
|---|---|---|
| N = 2^16: 30,916 / 34,525 / 51,931 / 62,280 | <= n_P 2^-260.99 + 2^-17.12 | PROVED on paper modulo I1-I4, Theorem RED, Theorem L |
| N = 2^17: 69,332 / 100,656 / 114,581 | <= n_P 2^-260.99 + 2^-16.87 | the same, TRANSFER |
| N = 2^13: 3,692 | eps_pre only; eps_CV not bounded | OPEN |

The passage from G_int to the proof string adds the INHERITED terms of `clearview.md` 3.4. None of these
errors is cryptographically small. A (CV) failure is a leak of at least one F-linear functional of the
committed data, not a failed proof, and is charged in full (`clearview.md` Proposition 7.1).

---------------------------------------------------------------------------------------------------
## 5. Evidence of this round (MEASURED; evidence for the listed instances only)

* Honest-distribution run (rs-force; ideal-law pad selection, uniform positions and challenges, q = 0):
  3,200 samples at N = 2^13, 1,375 at 2^16 (325 / 350 / 350 / 350), 210 at 2^17 (70 each); every one
  certified rank(V_0 G) = n - k* except one non-general position set at 2^13 (one extra data-free
  identity, leak 0). No (CV) failure. This bounds nothing below about 1/samples.
* rs-geoms: 164 random synthetic transcripts over the eight circuits and 3 real-prover dumps, all with
  rank(V G) = rank(T restricted to Sigma) = target. rs-special: 213 exact instances over eight circuits
  and three full-space geometries, 107 of them non-generic, all with rank_U(nc) equal to the bound of
  Theorem K and rank(V_0 G) = rank_U(nc) + 13; 1,200,000 honest position sets at 2^13 classified (558 in
  the leading special family, 2 in the next, no other deficit).
* Forced events the proof charges (dead words, up to all mixed words dead; Hall-tight words; a few blocks
  on few pads; structured position sets; combinations), rs-force, 293 exact forced instances over eight
  geometries, and rs-mixer: no rank loss in any instance at N = 2^16 and 2^17 with fully generic
  challenges, and none at N = 2^13 except for the position sets of section 6.1. So at 2^16 / 2^17 the
  dead-word event is, on every instance run, an artefact of the fixed reserve. This is a statement about
  those instances; at 2^13 it is false in general.
* Experiments that do not realise the event they name (flagged by their authors and by the reviewer):
  rs-geoms' "forced dead words in K_mix" rebuilds K_mix and so tests the design of Theorem C, not the bad
  event of Theorem U; rs-cross' dead-word runs are on the positional core without challenge slices; some
  rs-force "tight words" forcings were partial (the lane rule makes the target unreachable).

---------------------------------------------------------------------------------------------------
## 6. Lower bounds and forced failures

Every failure below has a dead designated word for the proof's reserve (a captured block has 8), or is
impossible under rule P, or lies among the events of Theorem P. None contradicts a bound of section 3.

**Lemma R (Rado form; PROVED; `rs-force.md` section 2).** With the scales as indeterminates, the generic
rank of V_U G is min over pad sets X of (rank_U - T(X) + |X|), T(X) := the dimension of the row-space
vectors supported on the clusters of X. A rank loss through the mixer needs a pad set carrying more
independent view functionals than it has pads. Lemma 1 (b) of `rs-mixer.md` is the pointwise upper bound.

### 6.1 Family SH(b) at N = 2^13: failures with fully generic challenges (PROVED + MEASURED; reviewer)

If the level-1 position set contains the shell [32,64), the level-0 position set contains [0, 2^b)
(0 <= b <= 5), and a mixed word (k, l') with 56 <= k <= 63 has all 16 pads below 16 * 2^b, then for all
challenges with no fold challenge in {0,1} and all scales a combination of nc rows cancels the pads and
equals a nonzero functional of 16 data words. (CV) fails for every q not a multiple of it. (S_5 is
F_2-linear with kernel span(1..x^4) and S_5(x^5) = 1, so the level-1 slices of [32,64) are (v, v) on
blocks [0,32) u [32,64); blocks 24..31 are in the zero region; rows [0, 2^b) put the pads below 16 * 2^b
in the clear.) Proposition NEG of `rs-mixer.md` is the case of partner block 3, b = 5. Run on the exact
model with controls: 3 failing configurations and 6 controls, all as predicted.

Exact probabilities (ideal mixer law, uniform distinct positions): Pr[level-1 set contains [32,64)] =
2^-293.20;

    b                                      0         1         2         3         4         5
    Pr[level-0 set contains [0, 2^b)]   2^-7.14   2^-14.31  2^-28.72  2^-57.86  2^-117.54 2^-243.95
    Pr over pi [a qualifying word]      2^-115.30 2^-99.33  2^-83.35  2^-67.36  2^-51.36  2^-35.21
    joint, honest verifier              2^-415.65 2^-406.84 2^-405.27 2^-418.42 2^-462.11 2^-572.37

Consequences.
* **eps_CV >= 2^-405.27 at 3,692 data words, with generic challenges.** Minimality is not proved.
* **For the stock mixer at N = 2^13, sup over position sets of Pr over pi [(CV) fails] >= 2^-35.21.**
  No per-position-set theorem can go below that.
* No analogue exists at N = 2^16 / 2^17 (re-derived by the reviewer: a fully opened level-1 shell needs
  2^s <= 28, so the paired blocks are (j, j + 16) with j < 16, and a functional of a mixed word alone
  needs j in the zero region, j >= 24; the one pad-word / mixed-word pairing, at 62,280, is blocked by
  the lane rule and by pads 1,152 and above never being in the clear; run at 62,280: holds).

### 6.2 Family CAP(b) / BOOL(g, b), all eight circuits (PROVED + MEASURED; `rs-force.md`)

CAP(b): the level-0 positions contain [0, 2^b) and one data-carrying mixed block has all 128 pads below
16 * 2^b; then a pad-free combination has data part a nonzero functional of that block, for all
challenges with no fold challenge in {0,1}. BOOL(g, b): the last g fold challenges are Boolean and the
condition is needed on 128/2^g lanes only. Reproduced by the reviewer on fresh seeds (leak 1; with 127 of
128 lanes captured: holds).

| circuit | CAP, generic challenges (best b) | BOOL, two Boolean last folds, union over the four patterns of (x_5, x_6) | single pattern x_5 = x_6 = 0 |
|---|---|---|---|
| 3,692 (2^13) | 2^-569.97 | 2^-453.72 | 2^-455.72 |
| 30,916 (2^16) | 2^-660.33 | 2^-476.00 | 2^-478.41 |
| 34,525 | 2^-660.18 | 2^-475.84 | |
| 51,931 | 2^-659.59 | 2^-475.25 | |
| 62,280 | 2^-659.32 | 2^-474.99 | 2^-477.40 |
| 69,332 (2^17) | 2^-675.17 | 2^-478.84 | 2^-481.24 |
| 100,656 | 2^-674.63 | 2^-478.30 | |
| 114,581 | 2^-674.44 | 2^-478.11 | 2^-480.52 |

So eps_CV is at least these numbers up to a factor 1 - 2^-124 (the other fold challenges not Boolean),
for q with nonzero entries in two blocks: about 2^-476 (N = 2^16) and 2^-479 (N = 2^17). These
are the cheapest failures known there; minimality is not proved.

### 6.3 Family TB (pure pad selection, generic positions and challenges; MEASURED)

Many whole blocks on few pads: at 3,692 data words 7 blocks on 8 pads leak 4 dimensions and 6 on 7 hold
(reproduced by the reviewer); at 30,916 nothing below about 228 whole blocks fails. Largest union-bound
term at 3,692: 2^-7,148. The word-level count that explains the thresholds is a model, not a theorem.

### 6.4 Lower bounds on the proof technique (not on the protocol)

Fixed-reserve dead-word floor 2^-15.9671 for the 1,024-pad reserve (section 3.2). At N = 2^13 the per-position-set floor
2^-35.21 (6.1).

---------------------------------------------------------------------------------------------------
## 7. Remaining gaps, in order of leverage

1. **Cross-family independence of the two basis towers (N = 2^16, 2^17, current rules).** Any one of:
   d_pos >= 7 for every position set (Theorem C: 2^-106.71 .. 2^-111.78); (XF) together with a treatment of
   m = 2 (Theorem M'); theta_1 <= 2^-92, .., theta_6 <= 2^-5 (Proposition R). All OPEN, all statements
   about fixed field constants of two different subspace-polynomial towers; true on every instance
   computed; no structural counterexample above the tower bottom; no proof technique known.
2. **A reserve chosen after the mixer (N = 2^16, 2^17, current rules).** `rs-cross.md` section 7: per
   level-0 lane one of three aligned pad windows; the algebra needs single-family statements only, which
   are proved. The failure probability needs a union bound over families of Hall violators for several
   reserves at once; a first-moment argument gives nothing. Not a theorem; the probability was computed by
   nobody. This is the only route found that needs neither new field mathematics nor a rule change.
3. **N = 2^13, Lemma 5.1 (H51).** Needed with or without a rule change. A cross-family rank statement at
   word level (a Khatri-Rao matrix of level-0 lane vectors against the level-1 lanes), for all but 2^-100
   of the honest position sets.
4. **N = 2^13, dead words under the current rules.** A bound on Pr over honest positions of not HW_d, or
   a joint argument over positions and mixer; a per-position-set argument is impossible (6.1).
5. **The rule change, if chosen**: implementation, a prover run, re-examination of every earlier
   statement that counts on the stock candidate list, and binding of the rule and of `PAD_WORDS` into the
   frame or key digest.
6. **Inherited statements** (1.3): Proposition IND; Lemma 5.1 and Proposition C at N = 2^17 line by line;
   the degree bound D; Theorem RED and Theorem L (not revisited in this round).
7. **Limits of the review.** Exact runs of the reviewer use a scratch copy of rs-force's row model, not
   an independent one, and its validation against the prover was not repeated; the reviewer did not read
   `cv-review.md`, `cv-reduce.md`, `cv-geoms.md`, `cv-redteam.md`, `zk-unsalted.md` section 10 or
   `r3k-rederive.md` sections 10-13; the reviewer's tail sums are long-double checks, not outward-rounded
   certificates; Lemma R (ii) of `rs-cross.md` and Theorem K (b), (d) were read, not re-derived; the rule
   P_g table was not checked. Nothing is machine-checked. Nothing was done at 2,048 pads.

---------------------------------------------------------------------------------------------------
## 8. Verdict per circuit, and the fallback

| circuit | eps_CV <= 2^-100 proved? | proved number (current rules) | what is missing |
|---|---|---|---|
| IronwoodJoinSplit<2>, 30,916 | no | 2^-17.12 | gap 1 or gap 2; or a rule change (P_80: 2^-113.11; seed rule: 2^-110.50), not implemented |
| OrchardRecovery, 34,525 | no | 2^-17.12 | gap 1 or 2; or rule P_80 (2^-113.19) |
| SaplingRecovery, 51,931 | no | 2^-17.12 | gap 1 or 2; or rule P_80 (2^-113.68) |
| payment, first key, 62,280 | no | 2^-17.12 | gap 1 or 2; or rule P_80 (2^-114.07) |
| IronwoodJoinSplit<5>, 69,332 | no | 2^-16.87 (TRANSFER) | gap 1 or 2 and gap 6; or rule P_80 (2^-112.58, TRANSFER) |
| payment, second key, 100,656 | no | 2^-16.87 (TRANSFER) | the same; rule P_80: 2^-113.17 |
| key-switch validity, 114,581 | no | 2^-16.87 (TRANSFER) | the same; rule P_80: 2^-113.54 |
| key-switch authorization, 3,692 | no | none | gaps 3 and 4; under rule P_80 gap 3 alone, which cannot be closed in the form "for every position set" (`rp-ks13.md`): what is needed is a bound on Pr_positions[not W51] or a finer proof device |

**The prover-side rank check** (`clearview.md` section 9: the prover evaluates the public predicate (CV)
before releasing a proof and restarts on failure; eps_CV = 0 for an honest verifier, no change to the
verifier or the proof format) **is now the recommended route to a 2^-100 clear-view statement for all
eight circuits.** Reasons, each from this round: (i) under the current rules the proved numbers are
2^-17 and nothing, and the two ways forward are open mathematics (gap 1) or an uncomputed probability
(gap 2); (ii) the rule change gives 2^-112.58 or better on paper for seven circuits, is not implemented, and leaves
the hardware-wallet circuit unproved (gap 3), so it does not remove the need for the check there;
(iii) at N = 2^13 no per-position-set statement can be true below 2^-35.2 for the stock mixer. This note
does not design the check. Its restart probability is eps_CV itself: at most 2^-17.12 / 2^-16.87 (proved)
for seven circuits and, on the evidence, far smaller; no (CV) failure occurred in any honest-distribution
run. Cost, as far as a note measured it: about 20 seconds to 2 minutes per exact kernel in the
unoptimised harness on a shared machine, one elimination of about 1,438 x 3,076 field elements (1,954
rows at 2^17; 1,344 x 3,076, about 66 MB, at 2^13, which may not fit the hardware wallet;
`clearview.md` section 9). This round's models need 6 seconds (2^13) to about 100 seconds (2^17) per
exact instance including the rank on U (`rs-special.md` 8.2); nobody measured an optimised
implementation or a device. The rule change is complementary, not an alternative, for N = 2^13.

Not an alternative to either: leaving the statement as an assumption. Then the proved clear-view error
is 2^-17.12 / 2^-16.87 for seven circuits and unbounded for one.

---------------------------------------------------------------------------------------------------
## 9. Repairs applied and statements cut (relative to the five notes)

Repairs.
1. `rs-geoms.md` section 0, "equivalently (CV) fails": only "rank(V G) = rank_U(nc) + 13 implies (CV)"
   holds (section 2, point 1).
2. `rs-mixer.md`, `rs-geoms.md`, `rs-cross.md`, `cv-rank.md`, "on the complement (CV) holds for every q":
   the bound is per fixed q, uniform in q (section 2, point 3).
3. `rs-mixer.md` Proposition NEG, "the supremum over position sets is at least 2^-38.55", and its
   Remark 4: not sharp. With the zero-region blocks 24..31 as partners 64 more words qualify; the
   supremum is at least 2^-35.21 (section 6.1). The conclusion "no analogue at 2^16 / 2^17" stands.
4. `rs-force.md` section 4: the text defines the Boolean-fold event with the last g challenges equal to
   0; the published 2^-453.72 / 2^-476.0 .. figures are the union over {0,1}^g. Both are in 6.2.

Cut.
1. `rs-force.md` Verdict 1, "nothing the current proof charges ever costs rank", as a general sentence:
   true for the instances run; false at N = 2^13 for the position sets of 6.1.
2. `rs-force.md` "cheapest failure found" and "no proof can give eps_CV below 2^-453.7 at 3,692", and the
   reasoning "a level-0 opened lane is the only functional supported on few coordinates": superseded at
   N = 2^13 by SH(b), 2^-405.27 with generic challenges. The figures for 2^16 / 2^17 stand as lower
   bounds without minimality.
3. `rs-mixer.md` 3.2, the N = 2^17 fixed-reserve number 2^-15.909 for system (F): superseded by Theorem U
   (2^-16.87).
4. Estimates that are not theorems: the exchange-repair bound "2^-30 to 2^-45" (`rs-mixer.md` section 8),
   "a flexible reserve would give roughly 2^-27" (`rs-geoms.md` section 5), the heuristic sizes of
   `rs-cross.md` section 7 and section 5's counting heuristic. They motivate gap 2 and are not claims.
5. `rs-mixer.md` 5.5 (rule P_g): kept as the author's computation, not reviewed; not used.
6. `rs-special.md` "special sets need no new positional lemma": kept in the form of Lemma LP only; it
   rests on an audit of where positions enter the chain of `cv-rank.md`, not on a re-proof.

Unchanged and confirmed by the review: all eight layouts, k*, the degree constants, the reserve sizes;
every matching tail and exact constant quoted here; the field facts (S_b(x^i) = 0 for i < b, S_b(x^b) = 1
for b < 19, additivity, the zero / one pattern exhaustively for q < 2^13, b < 13); no adaptive-order or
hidden-union defect in Theorems U, S, C, P.

---------------------------------------------------------------------------------------------------
## 10. Reproducibility

Sources and logs: `formal/experiments/models/rs/` (README there; copied from the session scratch
directory `/tmp/claude-0/s/819529963963/scratchpad/rs/`, which the logs cite). No binaries, no dumps.

| directory | note | main files |
|---|---|---|
| `geoms/` | `rs-geoms.md` | `geo.c`, `gf.h` (row model, matching, exact ranks, positional and word certificates), `tails.c`, `nums.py`, `logs/` |
| `mixer/` | `rs-mixer.md` | `mx.c`, `gfm.h` (nc-row model with forced mixers), `negcheck.c`, `cert.py`, `cert_priv.py`, `cert_var.py`, `private_reserve_rule.diff`, `logs/` |
| `cross/` | `rs-cross.md` | `core.c`, `coin.c`, `gf.h`, `logs/` |
| `special/` | `rs-special.md` | `km.c`, `km2.c`, `gfs.h`, `probs.py`, `logs/` |
| `force/` | `rs-force.md` | `force.c`, `gf.h`, `prob.py`, run scripts, `logs/` (honest run in `logs/h/`) |
| `review/` | `rs-review.md` | `tails.c`, `tails2.c`, `exact.py`, `capprob.py`, `shellprob.py`, `gfchk.py`, `rforce.c`, `gf_force.h`, `logs/` |
| `audit/` | section 11 | `num.py`, `num2.py`, `num3.py`, `prover.sh`, `forced.sh`, `rforce_capoff.diff`, `Ax.lean`, `logs/` |

The consolidation re-ran nothing. Every number in this note is taken from the notes as confirmed or
corrected by `rs-review.md`; where an author's and the reviewer's figures differ in the last digit, the
reviewer's recomputation is quoted. `PAD_WORDS` = 3,072 and both rule changes exist only in scratch
models; the crate constant is 2,048.

---------------------------------------------------------------------------------------------------
## 11. Final audit (a reader who wrote none of sections 0 to 10)

Scripts and logs: `formal/experiments/models/rs/audit/` (session directory
`/tmp/claude-0/s/819529963963/scratchpad/rs/audit/`). Nothing under `crates/*/src` was changed; nothing
was committed. Status words as in the header; RUN = executed in this audit.

### 11.1 Verdict

The verdict of section 0 stands in every line. **The target eps_CV <= 2^-100 is not reached for any
circuit.** No theorem labelled PROVED was found wrong, no number differs from my recomputation in a
printed digit, and every forced run behaved as predicted. Corrections: three in this note and nine in
`docs/zk-unsalted.md` (11.5), all of wording or of status; none changes a bound.

Per circuit, 3,072 pads, honest verifier, one proof, G_int:

| circuit | rank statement (eps_CV), current rules | clear-view zero knowledge (eps_pre + eps_CV) |
|---|---|---|
| 30,916 / 34,525 / 51,931 / 62,280 (N = 2^16) | <= 2^-17.12 for every position set and every fixed q; PROVED on paper modulo I1-I4; 2^-100 NOT proved | <= n_P 2^-260.99 + 2^-17.12 on paper, modulo Theorem RED, Theorem L, I1-I4; not a cryptographic error |
| 69,332 / 100,656 / 114,581 (N = 2^17) | <= 2^-16.87, the same, TRANSFER (11.2 item 3) ; 2^-100 NOT proved | <= n_P 2^-260.99 + 2^-16.87, the same |
| 3,692 (N = 2^13) | no bound; OPEN | not proved with any error |

Conditional (hypothesis OPEN) and rule-change (not implemented) figures: as in section 0, recomputed.

### 11.2 Theorem U, re-derived for 30,916 data words and for 114,581 data words

1. Layout and reserve, from `compact_mask.rs` `Layout::visit` (READ) and my own script: per final lane the
   candidates are the 3,048 pads not congruent to the lane, a partial Fisher-Yates draw (an injection per
   lane), positions first_block + lane + 128 i. kb, Z, B, n, k*, nu, nu7, |R0|, s, rho, the slice counts
   and kappa of 1.1 and section 3: RECOMPUTED for all eight circuits, no difference (s as the exact
   maximum over the 128 lanes: 966 / 975 / 1,236).
2. RE-DERIVED: Lemma S1 for (nu, nu7) = (63, 58) and (64, 58) (the fold-3 lane vectors are E (x) F^2, so
   eta kills them on lanes 1..7; (A7) on [0, nu7) for those lanes, (A) on [0, nu) for lanes 8..15); the
   structure of g and Theorem F; that [0,24) extends to a column basis by at most kappa mixed blocks
   (28 distinct level-1 points, deg X_k = k); that Sigma is a partial transversal covering what Theorem F
   needs (left side at most 129 + 672 + 158 = 959, resp. 128 + 688 + 810 = 1,626 vertices against
   rho = 2,099 / 2,090); the minimal Hall violator (|N(S)| = |S| - 1, every pad of N(S) with two
   neighbours, hence 2 tau - 16 i <= 16 j + 128 h), the per-lane injection bound and the union bound; that
   K_mix is a function of (positions, challenges) and so independent of pi; Lemma U (rank(V G) =
   rank_M(nc) + 13 implies (CV)(q), by a dimension count of the left kernel); the constants
   c_E = 24,305 / 16,017 and c_U = 28,263 / 20,491 term by term.
3. READ line by line, with the parameters of both sizes, no error found, not redone: Lemma P, Lemma T,
   Theorem R+, 5.1 to 5.3, Proposition C, Lemma 4.4, 6.2, 6.3 and Lemma 5.1 of `r3k-rederive.md`. For
   N = 2^17 I checked each place where a parameter enters Lemma 5.1 and Proposition C: (A) on 64 words,
   K' of 24 + 86 = 110 blocks against dim S' <= 103 (103 + 6 < 110), the same 13 sources (s_4 = 6 gives
   three chosen fold-4 points as before), the same lane and lane' vectors; nothing else depends on the
   sample counts [6,6,6,6,6,5,5]. This is a reading, so the label TRANSFER stays.
4. Composition: Pr[rank(V G) != rank_U(nc) + 13] <= c_U rho_F + (1 + beta) p_fix
   = 28,263 * 2^-128 + 2^-17.1211 <= 2^-17.12 (30,916) and 20,491 * 2^-128 + 2^-16.8711 <= 2^-16.87
   (114,581). The worst circuit for which anything is proved is any of the three of N = 2^17 (the mixer
   term does not depend on B to four decimals); the worst circuit overall is 3,692, with no bound.

Not re-derived: Proposition IND (I1), the sampler bias (I4), Theorem RED, Theorem L, the degree bound D
(I5), Theorem K (b), Proposition W, Theorem C, Theorem M', Proposition R, Theorem 13, Theorem P and its
corollaries beyond their arithmetic (11.3).

### 11.3 Numbers RECOMPUTED (own script `num.py`, `num2.py`, `num3.py`; float64 log-sums over the full index set, leading terms as exact rationals)

* p_fix: -17.1211 (B = 242, 270, 406, 487), -16.8711 (B = 542, 787, 896); largest term (i, j, h) = (0, 1, 0),
  exact 8 kappa (s/3,048)^16 = 2^-17.1320 / 2^-16.8840, i.e. 99.2% / 99.1% of the sum. Theorem U bound
  -17.1211 / -16.8711 for all seven.
* c_U rho_F: -113.213 / -113.302 / -113.831 / -114.273 and -112.651 / -113.278 / -113.677.
* Theorem C at d = 7 (p_nul and constant; p_big, p_IH not recomputed, they are quoted below 2^-200):
  -110.484 / -110.596 / -111.278 / -111.788 / -109.489 / -107.862 / -106.717; at d = 8 the last two are
  -110.569 / -111.120. Leading terms C(8B, 7)(s/3,048)^112: -121.5528 (B = 242), -106.8235 (B = 896).
* Theorem P, rw = 80, full sum: -319.956 (29 blocks), -313.829 (242), -311.811 (487), -311.502 (542),
  -310.051 (896) (rounded to nearest; as upper bounds -313.828, -311.810, -311.501, see `rulep.md`);
  leading term C(8 NMB, 2) SP/CAND^32 exact: the same to four decimals; rw = 64 leading
  terms -325.9282, -319.8009, -316.0234. Corollaries P16 / P17 with c_P = c_E + 4,464 (2^16) and
  41,793 / 27,093 / 20,553 (2^17): -113.117 / -113.199 / -113.685 / -114.078 / -112.583 / -113.173 / -113.541.
* Theorem 13: p_def[1..8] and the bound row, all 16 entries as printed; 140,249 rho_F = 2^-110.902.
* D rho_F: -110.2748, -107.1981, -106.1893. 184,642 rho_F = 2^-110.5056; 187,300 rho_F = 2^-110.4850.
* Floor of the 1,024-pad reserve: 2^-15.96709 (Bonferroni, exact). Position event F_0 u F_1: -11.1329,
  -20.9454, -22.9451 (inclusion-exclusion, exact).
* SH(b): shell 2^-293.205; rows of 6.1 as printed; joint -415.65, -406.84, -405.27, -418.42, -462.11, -572.37.
* CAP / BOOL (6.2): generic -569.97, -660.33, -660.18, -659.59, -659.32, -675.17, -674.63, -674.44; single
  pattern -455.72, -478.41, -477.40, -481.24, -480.52; union over the four patterns, each with its own 32
  live lanes (the two patterns with x_6 = 1 use lanes 64..127, whose candidates below 64 number 64 and not
  63): -453.72, -476.00, -475.84, -475.25, -474.99, -478.84, -478.30, -478.11.
* eps_pre: n_P 2^-260.99 = 2^-256.13 / 2^-253.98 / 2^-253.87 for n_P = 29 / 129 / 139.

### 11.4 Runs (RUN; fresh seeds; logs in `audit/logs/`)

* Executing prover (scratch 3,072-pad build of the replay harness, `mode=x6-run`, q = 0, exact kernel):
  2 transcripts at 30,916, 1 at 62,280 (N = 2^16), 2 at 114,581 (N = 2^17): pad rank 1,158 / 1,403 / 1,816
  = n - k*, LEAK = 0, left kernel = structural identities + the claim relation, in all 5.
* Validation of rs-force's model (the one used for every forced run of the review and of this audit)
  against 2 fresh prover dumps (`mode=x5-run`; 30,916 at N = 2^16 and 114,581 at N = 2^17, q random):
  1,438 x 3,072 and 1,954 x 3,072 entries, 0 mismatches. This closes "its validation against the prover
  was not repeated" of section 7 item 7 for the pad side at these two sizes. The data side remains
  unvalidated against the prover.
* Forced, model built from the repository copy `review/rforce.c` (19 instances):
  - the event Theorem U charges: 8 random dead words (30,916; 114,581), all 8 words of one block dead
    (30,916 and 69,332, q random), 40 dead words (62,280): rank(V G) = n - k*, (CV) holds, in all 5;
  - CAP(2) at 30,916: leak 1; with 127 of 128 lanes: holds. CAP(4) at 69,332: leak 1;
  - BOOL(2, 2), x_5 = x_6 = 0, at 30,916 and 114,581: leak 1 with the 32 live lanes captured, holds with
    31; the patterns (1, 1) and (0, 1) at 30,916 with their own live lanes (option `capoff`,
    `rforce_capoff.diff`): leak 1; with 31 lanes or with the wrong lanes: holds;
  - SH(2) at 3,692: leak 1; with 15 of the 16 coordinates: holds; Proposition NEG (b = 5, block 35, q
    random): leak 1.
  Every reported failure that I tried was reproduced and every control held.
* `lake build`: 6,707 jobs, completed; no `sorry`, `admit`, `native_decide` or `axiom` in any `.lean` file
  under `formal/` outside `.lake` (the word occurs only in doc comments); the three theorems of
  `ClearView.lean` depend on propext, Classical.choice, Quot.sound only. No Lean file is about this round.
* Repository: `git status` shows changes only in `docs/zk-unsalted.md`, `formal/README.md`, the seven
  notes and `formal/experiments/models/rs/`; nothing under any `crates/*/src`; the new directory has no
  binary, no build directory, and no file above 33 KB.

### 11.5 Corrections made by the audit

In this note:
1. 1.1: "three independent row models ... agree with the executing prover entry by entry" was an
   overclaim: two were compared (rs-force, rs-geoms); `rs-mixer.md` says of its own model that it was not.
2. Section 0, reading of the table: "the whole of 2^-17.12 is one event" is 99% of it; the bound is the
   full Hall-violator sum.
3. Header and section 10: pointers to this section and to `audit/`.

In `docs/zk-unsalted.md`:
1. Section 1, "the whole bound is the probability that ...": 99% of it, a union bound.
2. 10.1, "No leak was found": the sentence "every pad-free combination was an identity or the claim, with
   honest and with adversarial position sets and pad selections" contradicted the forced failures listed
   just above it; the forced model configurations are now excepted.
3. 10.4, Theorem U: the numbers are union bounds of which the dead-word event is 99%, not "the
   probability" of that event.
4. 10.4, "rules out structural counterexamples": only counterexamples of the tensor-coincidence type.
5. 10.4, N = 2^13: "fails with probability 2^-35.21" is a lower bound ("at least").
6. 10.4, Theorem SZ'': "certified by one exact rank computation at one point" holds without error only
   when the rank found equals the proved upper bound (Proposition C1); otherwise the certificate is at a
   random point with error D rho_F (Proposition C2), which is how the one non-general sample was certified.
7. 10.5, Theorem K row: the upper bound needs no fold challenge in {0,1}; equality is for generic
   challenges, and was read, not re-derived, by the reviewer.
8. 10.6: "proved on paper" now carries "modulo Proposition IND and the inherited lemmas".
9. 10.9: "three of the models were compared with the prover" is two; a paragraph on this audit was added.

### 11.6 Not verified by the audit

* Proposition IND, the sampler bias beta, Theorem RED, Theorem L and n_P, the hops from G_int to the proof
  string, the degree bound D: taken as stated.
* The inherited lemmas of `r3k-rederive.md` were read, not redone; the exhaustive small-field checks of
  Lemma P / T were not re-run.
* Theorem C, Theorem M', Proposition R, Proposition W, Lemma LP, Theorem K, Proposition F, Theorem 13,
  Lemma G, Theorem P and Corollaries P13 / P16 / P17, Corollary S, Lemma R (Rado form): arithmetic only;
  their proofs were not re-derived here (the reviewer did, see `rs-review.md`). p_big, p_IH, the rule P_g
  table, the rw = 64 full sums and the 2^13 Theorem P constant D_A = 8,453: not recomputed.
* The open hypotheses (d_pos >= 7, (XF), theta_j, H51, HW_d) were not tested again; no positional
  certificate, no (XF) run, no tail-coincidence computation was repeated.
* My tail sums are float64 log-sums without outward rounding (agreement with the authors' and the
  reviewer's sums to the printed digits; the leading terms are exact).
* The forced runs use rs-force's row model (pad side validated, data side not); no independent row model
  was written. The honest-distribution run of 4,785 samples, the 293 forced instances of rs-force, the
  batteries of rs-geoms, rs-special, rs-mixer and rs-cross were not repeated beyond the 19 instances above.
* Nothing at N = 2^13 on the executing prover in this audit; no fresh real-prover test for 34,525,
  51,931, 69,332, 100,656 data words.
* The rule changes: not implemented, not compiled, not run; `private_reserve_rule.diff` was not applied.
* Nothing at 2,048 pads. Nothing is machine-checked about the rank statement.
