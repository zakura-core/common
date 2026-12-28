# rp-ks13: key-switch authorization (N = 2^13) under rule P_80: hypothesis H51

Line "ks13" of the round "formally prove the mixer rule change". Task: close H51 (Lemma 5.1 of
`r3k-rederive.md` at N = 2^13), the one missing piece of eps_CV for the hardware-wallet circuit under rule
P_80, or state the exact remaining gap. Everything of mine is in
`/tmp/claude-0/s/819529963963/scratchpad/rp/ks13/` (section 9). Nothing under `crates/*/src`, no Lean file
and no doc was touched; nothing committed. This line has no Lean file assigned and proves nothing in Lean.

Status words. PROVED: complete paper argument in this note from the stated model. INHERITED: taken from
the cited note, read, not re-derived. MEASURED: exact GF(2^128) computation on finitely many instances.
REFUTED-MOD-SZ: a generic statement contradicted by exact computations at random challenge points; the
only way the generic statement could still hold is an event of probability <= 12,045 / 2^128 per point.
OPEN: neither proved nor refuted. Nothing is machine-checked.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**H51 is NOT closed, and "H51 for every position set" is false.** The theorem asked for (eps_CV at
N = 2^13 under rule P_80 with a full bound and no hypothesis) is not delivered. What is delivered:

1. **A refutation (REFUTED-MOD-SZ, section 5).** There are explicit pairs of position sets for which the
   13 functionals O_s of `r3k-rederive.md` are NOT independent modulo span(nc) on F^U: rank_U(T) =
   rank_U(nc) + 12 (own full model on three such pairs: 1,279 and 1,291; word-level model: one fixed pair
   at 7 independent challenge points and 19 further pairs, all with defect exactly 1). All 9 sampled
   pairs with 56 or more of the 58 level-0 positions below 128 and the level-1 set containing [16,32)
   failed. So H51(pos) cannot be proved for every position set, with or without rule P, and Theorem 13
   of `rs-geoms.md` / the figure "2^-110.90 under H51" has a non-empty exceptional set of positions.
   Every failing pair found has at least 56 level-0 positions below 256, an event of honest probability
   2^-278.49 (exact; 2^-382.98 together with the level-1 condition that 18 of the 20 share, section 5.3).
   They were found by search; **there is no classification of the failing sets and no upper bound on
   Pr_positions[H51 fails]** (section 7).
2. **The failure is a failure of the proof device, not of the rank statement, on the instances
   computed (MEASURED).** On two failing position sets the true view has rank_U(V_0) = rank_U(nc) + 13
   (own full model with my own coefficient rows, which agree entry by entry with the executing rule-P
   prover on four dumps). The 13th direction comes from the "rest" terms of Proposition C (folded
   continuations of lower-level sources), which the device T = span(nc) + span(O_s) discards. All ten
   fresh sources of levels 5 and 6 together span only 2 dimensions modulo nc there (one pair, 7 challenge points), so no other choice of
   chosen sources S* among the fresh sources repairs the device.
3. **An exact reduction (PROVED, section 3).** H51(pos) is equivalent to a word-level statement W51(pos)
   about 381 x 424 matrices (instead of 1,343 x 6,784), and of its 13 sources **8 are proved independent
   for every position set** (levels 0, 1, 2 by stage 1 with (A_80); the
   two fold-2 sources by a new full-support argument that needs no (B7)). What remains is exactly: the 5
   functionals O_s of levels 4 and 5 are independent modulo the word space S_w. That is the statement
   which is true for random positions and false on the sets of item 1.
4. **A conditional theorem with a better constant (PROVED modulo INHERITED items, section 4).** Under
   rule P_80, for every pair of position sets satisfying W51(pos) and every fixed q:
   Pr[rank(V_q G) != rank_U(nc) + 13] <= 16,791 rho_F + (1 + 2^-36) 2^-319.956 = **2^-113.96**
   (was 140,249 rho_F = 2^-110.90 under H51(pos)). Hence
   eps_CV(N = 2^13, rule P_80) <= 2^-113.96 + Pr_positions[not W51(pos)], and the second term is OPEN.
5. **Why attack (a) of the task cannot work (PROVED, section 2).** H51 is a statement about functionals
   on F^U; it does not contain the mixer. Rule P changes pi, not U. The 1,280 private pads are 10 of the
   24 pad blocks that were already free coordinates of U; K_U keeps 53 blocks against 130 block slices.
6. **Evidence (MEASURED, section 6).** W51 certified for 6,000 of 6,000 uniform position pairs (word
   level), 920 of 924 structured pairs and 1,495 of 1,500 randomized structured pairs; rank(T G) = 1,294
   under the ideal law of rule P_80 in 80 of 80 uniform full-model instances; own model = executing
   rule-P prover on 4 dumps (0 mismatches in 4 x 1,344 x 3,072 entries). The task asked for 200 random
   instances on the model with the rule-P selection law: the full model with the mixer was run on 80
   (about 3 minutes each on the shared machine), the other 5,920 uniform instances are word-level
   certificates of the mixer-free statement, which is where the open question is.

**Exact remaining gap for the hardware-wallet circuit under rule P_80:** a bound below 2^-105 on
Pr_positions[the 14 fold-coefficient rows fail to add 13 to rank(nc G)], honest positions. The route
through T needs Pr_positions[not W51(pos)] <= 2^-105; W51 is false on explicit sets (all those found lie
in an event of probability 2^-278.49) and nothing bounds the probability of the sets where it fails. A
for-every-position-set statement would need a device that keeps the "rest" terms of Proposition C;
nobody has one. Until then the prover-side check stays necessary for this circuit; section 8 describes
a check about 23 times smaller that would be enough under rule P.

---------------------------------------------------------------------------------------------------
## 1. Geometry and objects (recomputed; `ks13.c` self-checks the row count 1,330 + 14 = 1,344)

`Policy::new(13, [4,7], 13, 3, 3692, Some([12,11]))`, `PAD_WORDS` = 3,072, rule P_80. N = 2^13 = 8,192
coordinates j = 128 k + 16 l' + l (block k < 64, level-1 lane l' < 8, level-0 lane l < 16); word
a = 8k + l' < 512. Pads [0, 3,072) = words [0,192) = blocks [0,24). start = 4,500, first_block = 4,480,
kb = 35; zero region blocks [24,35); mixed blocks [35,64): 29 blocks, 232 words, 3,712 coordinates.
U = pads + mixed, |U| = 6,784, A_U = 424 words, K_U = 53 blocks. Level-0: 58 of 2^13 rows, points
alpha_p = from_bits(p); level-1: 33 of 2^13 rows, beta_q = from_bits(q). 5 DEEP points per fold, 2 header
pins, 2 level-1 pins. Field GF(2)[t]/(t^128 + t^7 + t^2 + t + 1), basis elements t^i
(`binary_field.rs`, `commitment.rs` `NovelBasis`: READ). View: 1,344 rows = 1,330 nc + 14 coefficient rows.

**Private blocks under P_80 (the block structure asked for).** The private pads [0,1280) are words
[0,80) = blocks [0,10): ten blocks of 128 coordinates. The selectable pads are blocks [10,24): 1,792 pads;
each final lane has 1,778 candidates for its 29 positions. Nothing else changes.

T := span(nc) + span{O_s : s in S*}, S* the 13 chosen sources of `r3k-rederive.md` section 2: 2 header
pins (level 0), the first two DEEP points of folds 0, 1, 2, 3 (levels 1..4), the first three of fold 4
(level 5). H51(pos): generic rank_U(T) = generic rank_U(nc) + 13 (generic in the challenges).

Word-level notation. For a point z let S_b(z) be the normalised subspace polynomials, X_n = product of
S_b over the bits of n. A functional of m_4 restricted to A_U is a vector in F^8 (x) F^(K_U) (424
coordinates, index a = 8k + l').

| generators of **S_w** (constants and challenge rows) | number | vector at (l', k) |
|---|---|---|
| final words | 53 | e1[l'] [k = k0] |
| opened level-1 lanes | 33 x 8 | [l' = l'0] X_k(beta_q) |
| opened level-0 word slices ev_p | 58 | X_(8k+l')(alpha_p) |
| fold-3 word slices, level-1 pins | 5 + 2 | X_(8k+l')(z) |
| fold-4 / fold-5 / fold-6 DEEP rows | 10 + 10 + 10 | as in the table of `r3k-rederive.md` section 3 |

| **targets** | number | vector |
|---|---|---|
| word slices of the two chosen fold-2 points | 2 | X_(16k+2l')(z) |
| O_s of the two chosen fold-3 points (level 4) | 2 | [l' odd] X_(8k)(z) X_(l'-1)(z) |
| O_s of the three chosen fold-4 points (level 5) | 3 | eps_4[l' mod 2] [bit_1(l') = 1] X_(4k)(z) X_((l'>>1)-1)(z) |

**W51(pos)**: generic rank[S_w; 7 targets] = generic rank(S_w) + 7. **W5(pos)**: the five O_s targets are
generically independent modulo S_w.

---------------------------------------------------------------------------------------------------
## 2. Attack (a) is void: H51 does not see the mixer (PROVED)

r_T(U) and rank_U(nc) are ranks of functionals on the coordinate space F^U. The mixer enters the chain of
`rankstmt.md` section 3 only in the line rank(T G) >= r_T(Sigma) (a transversal) and that line is already
closed at N = 2^13 under rule P_80 by Corollary P13 of `rs-mixer.md` (system (W), Theorem P). On F^U every
coordinate is free; declaring 1,280 pads private does not add a coordinate, a block or a word.
Lemma 5.1 fails to transfer because its stage 2 reduces modulo F^8 (x) S' with S' the span of 123 block
slices (32 challenge + 58 + 33 positional) on the 53 blocks of K_U; that count is the same under any
selection rule. Restricting to a subset of blocks does not help either: 33 level-1 block slices
X_k(beta_q) with all 8 lanes open leave nothing on fewer than 34 blocks, and K_U has only 24 blocks in a
prefix. So the "+13" must be proved at word level, where it is a statement about fixed constants of the
two towers (level-0 slices X_(8k)(alpha_p) against level-1 slices X_k(beta_q)).

---------------------------------------------------------------------------------------------------
## 3. The reduction H51(pos) <=> W51(pos) <=> W5(pos), and 8 of the 13 sources for every position set

Conditions, all on the challenges only:
* (N) x_g not in {0,1}, g = 0..6 (13 rho_F in all).
* (A_80) the 80 slice vectors (58 positional X_a(alpha_p), 22 challenge: X_a(z^16) x 2, X_a(z^8) x 5,
  X_(4a)(z) x 5, X_(2a)(z) x 5, X_a(z) x 5) are independent on the words a < 80. RE-DERIVED for this
  profile: the positional columns are a Vandermonde system on a < 58 (deg X_a = a, distinct points); each
  challenge column has entries of pairwise distinct degrees on a < 80 and is added by Lemma 4.4 while the
  span has dimension <= 79. The determinant is a nonzero polynomial for every set of distinct positions,
  of degree <= 79 (2*16 + 5*8 + 5*4 + 5*2 + 5) = 8,453; after the bijective substitution z -> z^16, z^8
  of 6.3 of `r3k-rederive.md`: 79 (2 + 5 + 20 + 10 + 5) = **3,318**. (This removes the label TRANSFER that
  `rs-mixer.md` 5.4 put on D_A.)
* (C_lo) 15 one-value conditions: for the header points, x_1 != (1 + x_1) z^2; fold-0 points (5),
  x_2 != (1 + x_2) z^2; fold-1 points (5), x_3 != (1 + x_3) X_2(z); the 3 non-chosen fold-2 points,
  x_3 != (1 + x_3) z. Each excludes one value of a fold challenge given the point: 15 rho_F.

**Lemma S1' (stage 1 at N = 2^13; PROVED).** Assume (N), (A_80), (C_lo). Let sum_{s in S*} c_s O_s + nu = 0
on F^U with nu in span(nc). Then c_s = 0 for the 6 sources of levels 0, 1, 2, and there are scalars
t_p (p opened), t_i (i a fold-3 point or a chosen fold-2 point) with

    (3.1)   g = sum_p t_p ev_p + sum_i t_i v_i   on A_U,

g := (the type-1/2 part of nu, a combination of final words, opened level-1 lanes, pins, fold-4/5/6 rows)
+ sum_{lvl(s) >= 4} c_s O_s, and for a chosen fold-2 point i with source s: c_s = t_i (x_3 + (1 + x_3) z_i).
Conversely every solution of (3.1) with these t lifts to a relation on F^U.

Proof. Tensor form of the rows (table of `r3k-rederive.md` section 3, the same formulas at N = 2^13;
my implementation of them agrees with the executing prover entry by entry, 6.3). Group the relation by
slice vector: sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) g = 0 on [16] x A_U with lam_p in F^16,
tau_i = lam_i + c_s mu_s, lam_i in the lane space Lambda_i of the point. The 80 slice vectors are a basis
of F^[0,80) by (A_80), and [0,80) is inside A_U; expanding g there and comparing F^16-valued coefficients
gives lam_p = t_p e0, tau_i = t_i e0 and (3.1) on A_U.
Header point (chosen, level 0): tau = (lam (1,z) + c (0,1)) (x) (1,z^2) (x) (1,z^4) (x) (1,z^8); a nonzero
multiple of e0 = eps_0 (x) eps_1 (x) eps_2 (x) eps_3 forces eps_1 prop. (1, z^2), excluded; so t = 0 and
lam (1,z) + c (0,1) = 0 gives c = 0. Fold-0 points: the same with eps_2 (chosen: then
y (x) (1,z) = c eps_0 (x) (0,1) gives c = 0). Fold-1 points: eps_3 against (1, X_2(z)). Non-chosen fold-2
points: tau = eps_0 (x) eps_1 (x) y (x) (1, z) = t e0 forces eps_3 prop. (1, z) or t = 0. Chosen fold-2
point: eps_0 (x) eps_1 (x) (y (x) (1,z) + c eps_2 (x) (0,1)) = t e0, i.e. y (x) (1,z) = eps_2 (x) (t (1 + x_3),
t x_3 + c): rank one iff c = t (x_3 + (1 + x_3) z); for t = 0 it gives c = 0 with no condition. Fold-3
points: Lambda contains e0, t_i is free. Converse: put lam_p := t_p e0, and for a chosen fold-2 point
y := t (1 + x_3) eps_2, c := t (x_3 + (1 + x_3) z). QED

**Lemma F2 (the two fold-2 sources, every position set; PROVED; new).** For every pair of position sets
and every value of all other challenges, the word slice v_i(z) = (X_(2a)(z))_{a in A_U} of a chosen fold-2
point lies outside S_other := S_w + span(5 O_s targets) + F (the other chosen fold-2 slice), except for at
most 1,022 values of z.
Proof. S_other is spanned by 53 + 264 + 58 + 7 + 30 + 5 + 1 = 418 vectors with the 33 relations (L1)
(sum_l' e1[l'] (lane l' of row q) = sum_k X_k(beta_q) (final word k), valid on K_U), so dim S_other <= 385
< 424 for every position set and every challenge value. It does not depend on z (the point occurs in its
own rows only). The entries X_(2a)(z), a in A_U, have pairwise distinct degrees 2a <= 1,022. Lemma 4.4:
for a nonzero functional phi vanishing on S_other, phi(v_i(z)) is a nonzero polynomial of degree <= 1,022.
QED

**Proposition RED (PROVED).** For every pair of position sets: H51(pos) <=> W51(pos) <=> W5(pos).
Proof. W51 => W5 trivially. W5 => W51: by Lemma F2 the two fold-2 slices are generically independent
modulo S_w + the five O_s; with W5 all seven are. W51 => H51: at a challenge point with (N), (A_80), (C_lo)
and the seven targets independent modulo S_w, Lemma S1' gives t_i = 0 for the chosen fold-2 points and
c_s = 0 for all 13 sources, so rank_U(T) = rank_U(nc) + 13 at that point; these points are Zariski dense, so
the generic ranks satisfy it. not W51 => not H51: a generic dependency of the targets modulo S_w is a
solution of (3.1) with some c_s != 0 or some t_i != 0 for a chosen fold-2 point; the converse part of
S1' lifts it, with c_s = t_i (x_3 + (1 + x_3) z_i) != 0 generically. QED

So the 13 sources split as: **8 proved for every position set** (6 by S1', 2 by F2), **5 open** (two of
level 4, three of level 5), and the five are exactly where the statement is false on special sets.

**Degree of the word-level certificate.** Row degrees (total degree in the challenges): fold-3 slices and
pins 511 (7 rows), fold-4 rows 255 (10), fold-5 rows 128 (10), fold-6 rows 65 (10), final words 3 (53),
fold-2 targets 1,022 (2), level-4 targets 510 (2), level-5 targets 255 (3); positional rows are constants.
Every minor of [S_w; targets] has degree <= **c_W = 12,045** (c_T = 132,780 in Lemma G of `rs-geoms.md`).

**Why the five do not yield to the same argument (PROVED observations, not a result).** A level-4 pair at
z is ((1,z) (x) w(z), (0,1) (x) w(z)) with w(z)_j = X_(2j)(z): two vectors sharing one point, each of them
supported on half of the lanes. Write a functional F on F^(A_U) as a polynomial sum F_a X_a(z) and
F = F_0 + z F_1 (even and odd lanes). The pair is generically independent modulo a space S iff S-perp is
not contained in one set R * E, E := F[X_2] (all members with the same ratio F_1/F_0). A sufficient
condition is that S-perp contains members of even and of odd degree (**Proposition PAR**: then
deg(F F'_1) = d + d' - 1 > deg(F' F_1)). For S_pos := final words + opened level-1 lanes + opened level-0
slices, the degrees of S_pos-perp are the non-pivot columns of the lowest-column echelon form; the
level-1 and final generators leave {8k + l' : k among >= 20 free blocks, l' = 1..7} (3 even and 4 odd
lanes per block: >= 60 even, >= 80 odd), and 58 level-0 vectors remove at most 58: at least 2 even and 22
odd degrees survive, for every position set. So a single level-4 pair is independent modulo the
positional generators for every position set. The argument does not survive the other 37 challenge
rows: full-support rows remove the lowest remaining degree, fold-4/5/6 pairs remove a degree that the
degree pattern does not determine, and the count cannot exclude that only one parity is left. Section 5
shows that this is not a weakness of the method: the statement is false.

---------------------------------------------------------------------------------------------------
## 4. Theorem KS13 (conditional on W51(pos); rule P_80; PROVED modulo the INHERITED items)

**Theorem KS13.** N = 2^13, 3,692 data words, `PAD_WORDS` = 3,072, rule P_80 (candidate list of final lane
lam: {pad in [1280, 3072) : pad mod 128 != lam}), Policy of section 1. Product experiment: pi with the
ideal law of P_80 (per final lane a uniform injection of its 29 positions into 1,778 candidates,
independent across lanes) up to the sampler factor; scales independent uniform on F \ {0}; field
challenges independent uniform on F (x_0 on F \ {0}); all independent of the positions. For every pair of
position sets with W51(pos) (equivalently H51(pos)) and every fixed claim vector q:

    Pr[ rank(V_q G) != rank_U(nc) + 13 ]
        <=  (13 + 3,318 + 15 + 12,045 + 44 + 1,343 + 13) rho_F + (1 + 2^-36) 2^-319.956
        =   16,791 rho_F + 2^-319.9  =  2^-113.96,

and on the complement (CV)(q) holds (Lemma U of `rankstmt.md`).

Terms: 13 (N); 3,318 (A_80); 15 (C_lo); 12,045 the W51 minor (Schwartz-Zippel, nonzero by W51(pos));
44 the conditions of Proposition C ((D2) 15, (D3) 18, D_s 9, G_5 and g' 2); 1,343 Theorem R+
(k <= 1,343); 13 Proposition C; the last term Theorem P (29 mixed blocks, kmax = 29, rw = 80).

Proof. Outside the listed events:
    rank(V G) <= rank_U(nc) + 13                         5.1 of `r3k-rederive.md` (INHERITED; all challenges)
    rank(V G) >= rank(T G)                               Proposition C (INHERITED), delta_d = 0
    rank(T G) >= r_T(Sigma)                              Theorem R+ (INHERITED), delta_s = 0
    r_T(Sigma) = r_T(U)                                  system (W) + Theorem P (below)
    r_T(U) = rank_U(nc) + 13                             Lemma S1' + the W51 minor at the actual challenges.
System (W), re-derived: reserve R := the pads of words [0,80), inside the private region; groups: the pad
words [80,192) and all 232 mixed words. If f in T vanishes on R and on one coordinate of every group:
f = sum lam_p (x) ev_p + sum tau_i (x) v_i + e0 (x) g'; on the words a < 80 the 80 slice vectors are a basis
(A_80), so f = e0 (x) g on U; e0 has no zero entry (N), so g vanishes on every word that has a coordinate
in the set, i.e. on all of A_U. Under P_80 no mixed coordinate selects a pad of R, the groups form an
admissible family (kmax = 29 = all mixed blocks), and Theorem P of `rs-mixer.md` 5.1 (INHERITED: paper
proof there; other lines of this round are formalising it and I did not check their work; the value
2^-319.956 is the one recomputed by the audit of `rankstmt.md` 11.3, not recomputed by me) gives a
saturating matching, hence a partial transversal Sigma with r_T(Sigma) = r_T(U), a function of pi and
of the fixed design only. The last line of the chain is pointwise: no generic-rank polynomial of degree
132,780 is needed, only the degree-12,045 word minor. QED

Hypotheses, named: W51(pos); Proposition IND (the product experiment); Theorem R+, 5.1, Proposition C of
`r3k-rederive.md` (written for N = 2^16; they use no geometry beyond the tensor form and the 13 sources;
READ for this profile, not re-derived line by line: the constant 44 is taken from `rs-geoms.md`
section 8); Theorem P; the sampler factor (3,712 draws, at most 1,778 remaining: exp(3,712 * 1,778 / 2^64)
< 1 + 2^-41); honest verifier; distinct positions; rule P_80 as specified, which is not in the crate.

**Corollary J (joint law; the form (c) of the task; the second term is OPEN).** With honest (uniform,
distinct) positions,

    eps_CV(N = 2^13, rule P_80)  <=  2^-113.96 + Pr_positions[ not W51(pos) ].

About the second term: W51 fails (REFUTED-MOD-SZ) on the explicit sets of section 5, so it is not zero
unless those computations are the SZ accident; measured: 0 failures in 6,000 uniform pairs. No upper
bound is proved.
The bound is conservative on the failing sets computed: there rank_U(V_0) = rank_U(nc) + 13 still holds.

---------------------------------------------------------------------------------------------------
## 5. H51 fails on explicit position sets (REFUTED-MOD-SZ; own models)

### 5.1 The instances

| instance (seed) | level-0 set | level-1 set | rank_U(nc) | rank_U(T) | word level: dim S_w, targets add | rank_U(V_0) |
|---|---|---|---|---|---|---|
| 934 (positions listed in `logs/refute_934.log`) | 58 random points below 128 | [16,32) and 17 uniform | 1,279 | **1,291** (= +12) | 372, **6** of 7, at 7 independent challenge points | **1,292** (= +13) |
| 2080 | 58 random points below 64 | [16,32) and 17 uniform | 1,279 | **1,291** | 372, 6 | not run |
| 400012 | the multiples of 4 below 232 | 16 random points below 32 and 17 uniform | 1,279 | **1,291** | 372, 6 | **1,292** (= +13) |
| 989, 400261 | 58 random points below 256 | the even numbers below 32 and 17 more | not run | not run | 372, 6 | not run |
| 935, 2081, 3000..3002 (57 low) and 3000..3002 (56 low), 400943, 400151, 2121, 2130, 2131 (of the types above) | 56 or 57 or 58 points below 128 | [16,32) and 17 uniform | not run | not run | defect 1 in all | not run |
| 915 | 58 points below 64 | 33 points of a random 6-dimensional affine subspace | not run | not run | 371, 6 | not run |
| 401354 | 56 points below 64, 2 uniform | [32,61) and 4 uniform | not run | not run | 371, 6 | not run |

In every failing instance examined in detail (934 at 7 challenge points): each of the seven targets alone is independent of S_w; the two fold-2 slices
and the two level-4 O_s add 4; **the three level-5 O_s add only 2**; all five level-5 and all five level-6
O_s together add nothing beyond those 2 (`all56=1`). Controls with the same level-1 set: 54 or fewer
low level-0 positions, or 15 instead of 16 low level-1 positions, or 20: W51 certified.

### 5.2 What the family is, as far as understood

Common to all 20 failing instances: (i) at least 56 level-0 positions in a subspace [0, 2^d), d <= 8, so
their slices live on the first 2^(d-3) blocks. In 18 of them also (ii) exactly 16 level-1 positions below
32 (slices supported on blocks [0,32), i.e. on the 24 pad blocks), the other 17 generic; the two others
(915, 401354) have a different level-1 structure (an affine subspace; most of the shell [32,64)) that I
did not analyse. For the 18: a dimension count fits
the threshold: 58 + 24 (final words) + 16 * 8 - 16 = 194 >= 192 = all words of the pad blocks, which is
consistent with every folded pad word m_4[a], a < 192, being in the span of the view (not checked
directly); with 15 low level-1 positions the count is 187 < 192. What then remains is the problem on the 29 mixed blocks alone with 17 level-1 points, where
all block slices carry the common factor S_5; there, on this reading, the three level-5 O_s are dependent. I did not find
the closed-form relation. Not a theorem: the description is a fit to 18 failing and 56 neighbouring
certified instances (`logs/word_probe.log`), and it does not cover instances 915 and 401354.

### 5.3 Probabilities (exact rationals, uniform distinct positions; in `logs/` and section 9)

Pr[at least 56 of the 58 level-0 positions below 256] = 2^-278.49; Pr[at least 16 of the 33 level-1
positions below 32] = 2^-104.49; product **2^-382.98**. For the first instance family (56 of 58 below 128,
level-1 set containing [16,32)): 2^-345.67 * 2^-133.61 = 2^-479.28. These bound the families of type (i) + (ii), not the set where W51 fails; every failing instance found
has (i), whose probability alone is 2^-278.49.

### 5.4 Consequences

* "H51 for every position set" (gap 3 of `rankstmt.md` section 7, `rs-geoms.md` section 8,
  `rs-mixer.md` 5.4, and the premise of this task) cannot be proved. The sentence of `rankstmt.md` 3.5
  "H51 is OPEN for every position set" should read: certified for every random set tried, false on
  explicit special sets.
* On the failing sets the rank statement itself was still true in the two instances computed
  (rank_U(V_0) = rank_U(nc) + 13): no (CV) failure is claimed or suggested. The loss is in Proposition C,
  which treats the folded continuations of lower-level sources as a fixed offset.
* Any theorem for N = 2^13 must either be over the joint law of positions (Corollary J, with an OPEN
  term) or use a finer device than T.

---------------------------------------------------------------------------------------------------
## 6. Computations (own code `ks13.c`; exact GF(2^128); every run starts with a self-test of the
multiplier against a bit-serial reference and of S_b(t^b) = 1, S_c(t^b) = 0 for c > b)

### 6.1 Word level (mode `word`; 0.14 s per instance)

* Uniform distinct positions, uniform challenges: `logs/word_rand_a.log`, seeds 100000..105999: 6,000
  instances, 6,000 certified (the 7 targets add 7; dim S_w = 374 = 412 generators - 33 (L1) - 5 (D6) in
  the instances I looked at).
* Structured families (`fam.sh`, 22 level-0 x 21 level-1 families, 2 seeds each, 924 instances; lowest
  positions, ranges [2^b, 2^(b+1)), subsets of [0, 2^d), multiples of 2^j, top positions, random affine
  subspaces, full octets): 920 certified, 4 not (all of the family of section 5).
* Randomized structured search (`struct_search.py`, 1,500 instances with random family parameters):
  1,495 certified, 5 not (`logs/struct_search_a.log`).
* One fixed failing pair at 6 further independent challenge points (`cseed=`), with the breakdown by
  target group: `logs/refute_934.log` (7 of 7 points: the targets add 6; the three level-5 O_s add 2; the
  two fold-2 slices and two level-4 O_s add 4).
* A certificate at one point is one-sided: "7 targets add 7" at one challenge point proves W51(pos) for
  that position pair; "add 6" at one point proves nothing by itself (hence REFUTED-MOD-SZ, with 2 to 6
  independent points per failing family).

### 6.2 Full model on U and through the rule-P mixer (mode `full`)

1,330 nc rows + 13 O_s on the 6,784 coordinates of U; G with the ideal law of P_80 (own sampler), uniform
nonzero scales. For uniform positions: rank(T G) = 1,294 = 1,281 + 13 in 80 of 80 instances
(`logs/full_rand_*.log`, seeds 1000.., 1070.., 1140..; the runs were stopped at 80; this single number certifies rank_U(nc) = 1,281, H51(pos) and "no mixer loss" at
once, since rank(T G) <= r_T(U) <= rank_U(nc) + 13 <= 1,294). The least selected pad was >= 1,280 in every
instance. Word level against full model on the same position sets and challenge points (seed 1 uniform;
934, 2080, 400012 failing; lowest positions at both levels; one F_1 set; one near-failing control;
`logs/full_vs_word.log` and the first runs quoted in 5.1): the defect 13 - (rank_U(T) - rank_U(nc)) equals
7 - (targets add) in all 7 (0, 1, 1, 1, 0, 0, 0), with rank_U(nc) = 1,281, 1,279, 1,279, 1,279, 1,167,
1,273, 1,281. In the failing instance 934 also rank(nc G) = 1,279 and rank(T G) = 1,291 under P_80: no
mixer loss, the defect is on U.

### 6.3 Against the executing prover (mode `dump`)

The impl line's rule-P build of the replay harness (`rp/impl/tgt-hp/release/hinoki-rank-experiment`, a
scratch copy of the crate with `private_reserve_rule.diff` applied; I did not build it and did not
modify it) at this geometry, `mode=x5-run`, q = 0, three fresh seeds of mine (28120101..03) and one
existing dump of that line (seed 2712601); in all four: own nc rows composed with the prover's mixer against the prover's matrix, 1,330 x 3,072
entries: **0 mismatches**; own 14 coefficient rows (q = 0): **0 mismatches**; own rank of the prover's
matrix 1,294; rank(T G) with the prover's mixer and challenges 1,294; word level 374 + 7; least selected
pad 1,280 or 1,281; per-lane injective. (`logs/prover_validate.log`.)

### 6.4 V_0 on U (mode `vfull`)

Own weight recursion for the 14 coefficient rows with q = 0 (validated in 6.3), uniform batching
scalars. `logs/vfull_934.log` and `logs/vfull_400012.log`: rank_U(nc) = 1,279, rank_U(V_0) = 1,292 in both.
So on those sets rank_U(V_0) - rank_U(nc) = 13 while rank_U(T) - rank_U(nc) = 12. Two instances, q = 0, on U
(not through the mixer): evidence that the rank statement survives there, not a proof.

---------------------------------------------------------------------------------------------------
## 7. What I tried for a proof and where each attempt stops

1. Block level with the private blocks as free coordinates (attack (a)): void, section 2.
2. Lemma 4.4 one vector at a time at word level: works for every full-support vector (Lemma F2; also
   the fold-3 slices and pins); fails for vectors supported on half of the lanes, because a span of
   dimension up to 385 of 424 can contain a 212-dimensional coordinate subspace.
3. Pairs and triples sharing a point: reduced to "S-perp is not inside one R * E"; the parity criterion
   (Proposition PAR) proves it modulo the positional generators and not modulo the other challenge rows.
4. Annihilator counting on fewer lanes, as in `rs-geoms.md` section 8: 3 free lane polynomials of
   dimension 20 against 58 level-0 conditions leave 2.
5. Monotonicity (H51 for a superset of positions implies it for the subset) with a finite cover of the
   position sets: a superset of size m covers a fraction (m/8192)^58; no finite cover.
6. Schwartz-Zippel in the positions: degree about 2^9 to 2^10 against 2^13 points per position; nothing.
7. (c) with an exactly computed exceptional set: needs the classification of the sets where W51 fails.
   The family of section 5 was found by search and its closed form is not known; other families may
   exist. OPEN.

The honest reading: a for-every-position-set proof of the device T is impossible (it is false), and a
joint-law proof needs a classification that nobody has. The promising direction is a device that keeps
the continuation terms: the rows of fold L involve, for a source s of level L' < L, the functional
<odd m_L, even(folded u_s)>, with coefficients that are products of earlier batching scalars; these span
more than the fresh O_s. I did not work it out.

---------------------------------------------------------------------------------------------------
## 8. Impact on the rest of the system (this line's part)

* The table entry of `rankstmt.md` section 0 for key-switch authorization, "RULE CHANGE: no unconditional
  bound; 2^-110.90 under H51", becomes: **2^-113.96 for every position pair with W51(pos)**, a public,
  challenge-free predicate that is certified by one 381 x 424 elimination and is false on explicit sets;
  no bound on the probability of its failure. Rule P does not make the hardware-wallet circuit provable
  at 2^-100. For the other seven circuits nothing here changes.
* The prover-side rank check of `clearview.md` section 9 stays necessary for this circuit. Under rule P
  a much smaller check suffices for the part that is not proved (DESIGN OPTION, not implemented, not
  analysed beyond this paragraph): the prover evaluates the word-level predicate "the 7 targets are
  independent modulo S_w at the actual challenges" (424 x 424 field elements, 2.9 MB instead of about
  66 MB, a factor 23; 0.14 s unoptimised on x86) and restarts when it fails. By the chain of Theorem KS13 the
  remaining error is then (13 + 3,318 + 15 + 44 + 1,343 + 13) rho_F + 2^-319.9 = 2^-115.79, and the
  restart probability is at most 12,045 rho_F + Pr_positions[not W51]. Without rule P this small check is
  not enough (dead words, `rankstmt.md` 6.1).
* `private_reserve_rule.diff` needs no change for N = 2^13: `Policy::new` check 1,778 >= 29 holds; the
  matching uses 112 + 232 = 344 groups against 1,792 selectable pads.

---------------------------------------------------------------------------------------------------
## 9. Files (`/tmp/claude-0/s/819529963963/scratchpad/rp/ks13/`)

| file | content |
|---|---|
| `ks13.c` (binaries `ks13`, `ks13w*`, `ks13d` = the last build) | own model: modes `word`, `full`, `vfull`, `dump`; options `seed= trials= pos0= pos1= uexact= ncg= tg= priv= wbig= tsel= all4= all56= v= file=` |
| `fam.sh`, `struct_search.py` | structured families |
| `logs/word_rand_a.log` | uniform positions, word level |
| `logs/word_fam.log`, `logs/struct_search_a.log` | structured families |
| `logs/full_rand_{0,1,2}.log` | uniform positions, rank(T G) under the ideal law of P_80 |
| `logs/full_vs_word.log`, `logs/vfull_*.log` | failing and control sets on the full model |
| `logs/prover_validate.log`, `logs/prover_dump_*.log` | executing rule-P prover |

| `logs/refute_934.log` | the fixed failing pair at 7 challenge points |
| `logs/word_probe.log` | probes around the failing families (56 certified, 11 not) |
| `probs.py`, `logs/probs.log` | exact probabilities and constants |

## 10. Limits

* No theorem without hypothesis for N = 2^13. W51(pos) is certified per position pair by computation
  only; its failure probability over honest positions is not bounded.
* The refutation of "H51 for every position set" is by exact ranks at random challenge points (7 points
  for one pair, 1 or 2 for the others), not by a symbolic rank; it is wrong only if an event of
  probability at most 12,045 / 2^128 per point happened 7 times.
* "The rank statement still holds on the failing sets" rests on two instances with q = 0.
* Theorem KS13 inherits Proposition IND, Theorem R+, 5.1 and Proposition C of `r3k-rederive.md`, Lemma U,
  and Theorem P; I re-derived stage 1, (A_80) and its degree, system (W), Lemma F2, Proposition RED and
  the degree c_W, and nothing else. Proposition C and the constant 44 were not re-derived for the fold
  sample counts [5,5,5,5,5,5,5].
* The data side of my model does not exist (no data columns); nothing here measures a leak.
* The rule-P prover binary is the impl line's build; I ran it, I did not review how it was built.
* One author, no review, nothing machine-checked.
