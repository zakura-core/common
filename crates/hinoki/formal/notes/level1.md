# Level-1 rows: consolidated statement and proof after review

Scope: the class-B clause of the row condition for the unopened rows of the level-1 tree, Recovery
stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only (level-1 tree: 8 lanes, 2^16 rows, 28
opened; level-0 tree: 16 lanes, 2^17 rows, 37 opened). This note consolidates `l1-rank.md` (positional
lower bound for d_x^U), `l1-alt.md` (a second, independent positional theorem), `l1-match.md` (smaller
reserve, new matching tail), `l1-lab.md` (numeric lab) and the adversarial review `l1-review.md`, with the
reviewer's repairs applied. Where this note and one of those differ, this note is the corrected version.
Notation is that of `row-condition.md` sections 2-6 and `k0.md` section 1.

Code cited: `crates/hinoki/src/pcs/beep/mod.rs`, `pcs/beep/compact_mask.rs`, `pcs/commitment.rs`,
`binary_field.rs`. The Rust was read, not run. No Rust, Lean or model source was changed. Scripts and logs:
`formal/experiments/models/l1/` (`rank/`, `alt/`, `match/`, `lab/`, `review/`, `consolidate/`; copied from
the session scratch directory).

Status words: PROVED (complete argument here), PROVED+EXH (complete argument that uses a finite exact
computation over the full stated range; the computation is named), PROVED-MOD (complete except for named
hypotheses), INHERITED (taken from another note, not re-audited here), MEASURED (exact GF(2^128)
computation at finitely many sample points; evidence, used in no proof), ASSUMED, OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**Not proved, first.**

1. The bound below is not at a cryptographic level, and it is a proof artefact, not a measured effect.
   Its size is the product of two artefacts: one "dead word" of the coordinate set Sigma (2^-15.15) and a
   positional event E_GP' (2^-42.97) on which nothing is proved about the row. No transcript examined in any
   model has a level-1 row that loses pad rank.
2. General position of many twisted level-0 vectors against many level-1 vectors is OPEN: it is not proved
   that three or more octet vectors b(P) are independent of the opened level-1 vectors c(q) on K outside
   the low region (hypothesis GC-high of `hall-exceptional.md` in general). One and two octets are proved
   (Theorems C, C2). The open part is replaced by a weak counting bound over random positions (Lemma 7.2),
   which is what costs the factor 2^-42.97.
3. Three hypotheses are ASSUMED and derived nowhere: **D_int** (pad selection, scales and (positions,
   challenges) independent), **H-ind** (challenges uniform and independent given the positions), **H-pos**
   (the opened position sets are uniform and independent of each other). All three are the idealised
   Fiat-Shamir model. Without H-ind and H-pos there is no probability bound for level 1 better than
   2^-15.1 (section 10.2), and without H-ind none at all.
4. Inherited and not re-audited for this note: Theorem R, Lemma L, Lemma 4.2 and the second part of
   Theorem 5.2 of `row-condition.md`; Corollary 5.1 of `k0.md` ((K_x), one proof); condition (A) and Lemma
   4.4 of `k0.md`; the row table of `k0.md` section 1; dim D1 <= 108 (`hall-review-algebra.md`).
5. The composition of section 9 (the positional theorem with the new matching tail) was first written by
   the reviewer and marked unreviewed. It is re-derived here and its arithmetic recomputed with a separate
   script, but neither it nor this note has had an adversarial review of its own.
6. No model was compared with the executing Rust prover. One profile, one data size. Nothing is
   machine-checked.
7. The pair clause, other profiles, small data and A5 as a whole are not addressed.

**Proved.**

| statement | status | number |
|---|---|---|
| Theorem P: for every position set outside E_GP' u E_L1 and all challenges outside explicit events, every unopened level-1 row has d_x^U = 7 - k_pos(x), and k_pos(x) = 7 (class S) or k_pos(x) <= n(x) | PROVED+EXH (sections 3-6) | |
| Pr[E_GP' u E_L1] | PROVED+EXH, H-pos (section 7) | <= 2^-42.97 |
| challenge events of Theorem P over all 2^16 rows | PROVED-MOD H-ind | < 2^-90.5 |
| Theorem F': fold-through with 662 reserved pads; its hypothesis holds for every position set outside a challenge event | PROVED; PROVED-MOD H-ind (section 8) | Pr[E'_D] < 2^-113.7 |
| matching tail for the new reserve, Pr[t' >= r for some admissible K1], r = 1..7 | PROVED, numbers by script (section 8.3) | 2^-15.15, -31.29, -48.02, -65.17, -82.64, -100.37, -118.33 |
| **Theorem L1: Pr[some unopened level-1 row is class B]** | **PROVED-MOD D_int, H-ind, H-pos and the inherited results of item 4** | **<= 3.2e-18 < 2^-58.1** |
| same, with nothing assumed about the law of the positions | PROVED-MOD D_int, H-ind, inherited | <= 2.76e-5 = 2^-15.1 |
| class-B clause for both trees (with `k0.md` Corollary 7.1 for level 0) | PROVED-MOD, same hypotheses plus those of `k0.md` | <= 2^-58.1 |

History of the level-1 figure: no bound (`row-condition.md`); "about 2^-51" as a conditional estimate
(there, section 6); 2^-34.1 (`l1-alt`), 2^-48.6 (`l1-rank`) and 2^-15.1 with no positional input
(`l1-match`), each proved; 2^-58.1 from composing `l1-rank` with `l1-match` (`l1-review` section 5 and
this note). If "r = 0 outside an explicit low-region event" (item 2) were proved, the same composition
would give 2^-78.7; that is NOT proved.

---------------------------------------------------------------------------------------------------
## 1. Hypotheses and inherited results (all of them)

* **D_int** (`row-condition.md` section 2): the pad selection pi, the scales, and (positions, challenges,
  q) are mutually independent; pi has the law of `Layout::visit` up to the modulo-bias factor 1 + 2^-38.
  D_int says nothing about the law of the positions.
* **H-ind** (`k0.md` section 2): conditionally on (Q0, Q1) the 2 header binding points, the 37 DEEP points,
  the 2 level-1 pin points, the fold challenges (x_0 uniform on F \ {0}) and all batching scalars are
  independent and uniform in F.
* **H-pos** (named in `l1-alt.md`; repair R1 of the review: `l1-rank.md` filed it under D_int, where it does
  not belong): Q0 is a uniform 37-subset of [2^17], Q1 a uniform 28-subset of [2^16], and Q0, Q1 are
  independent. Code fact behind the marginals: `positions` (`mod.rs` l.715-721) inserts
  `field().bits() & (positions - 1)` into a `BTreeSet` until the count is reached, so for an ideal oracle
  each set is exactly a uniform subset (power-of-two mask, no modulo bias). The independence of the two
  sets, and of both from pi, is the idealised model; in the protocol Q0 is drawn before the level-1
  challenges and Q1 after them, from one transcript. H-pos is used in section 7 and in the hypergeometric
  table of section 9, nowhere else.
* (N): no fold challenge x_g, g = 0..6, is 0 or 1. Under H-ind Pr[not N] <= 14/(2^128 - 1).
* **Inherited, not re-audited here.** Theorem R (2^-99.4); Lemma L; Lemma 4.2 (a_gen(V) <= dim_U T_0 +
  kappa_0 if the batching scalars are nonzero); the second part of Theorem 5.2 ((K_x) and d_x^U = 0 imply
  class S), all of `row-condition.md`. Corollary 5.1 of `k0.md`: (K_x) for a fixed row outside a challenge
  event of probability < 2^-106.6, hence < 2^-90.6 over the 2^16 level-1 rows (one proof, one review).
  Condition (A) of `k0.md` 4.3 with Pr[(A) fails] <= 7,140/2^128 and Lemma 4.4 of `k0.md`. The row table
  of `k0.md` section 1. dim D1 <= 108 (`hall-review-algebra.md` section 1; 107 for a level-1 row: 66
  positional and 41 challenge block slices).

Not used: Theorem F of `row-condition.md` and its event E_D (replaced by Theorem F' and E'_D, which has no
union over rows; this also disposes of repair R2 of the review); the classification E2 of
`hall-exceptional.md` and its hypotheses GC, GC2, GC-high, GR; any measured rank.

---------------------------------------------------------------------------------------------------
## 2. Rows, from the code

`commitment.rs` l.204-219 (`evaluate_rows`): row `position` of a tree with `log` message variables is
`basis.at(log, F::from_bits(position))`, the same code for both trees (log = 11 at level 0, 8 at level 1).
`commitment.rs` l.266-304 (`NovelBasis`): X_n = product over the set bits b of n of W_b, W_b the
normalised subspace polynomial of V_b = {p < 2^b}: F_2-linear, kernel V_b, W_b(2^b) = 1, degree 2^b.
`compact_mask.rs` l.47-50: mixing starts at block 20, so U consists of the blocks
K := K_U = [0,16) u [20,256) (252 blocks). Index j = 128k + 16l' + l, word a = 8k + l'.

With e0 in F^16, e1 in F^8 the equality tables of the level-0 and level-1 fold challenges, the positional
nc rows are (table of `k0.md` section 1):

* opened level-0 row p, lane l0: weight [l = l0] X_{8k+l'}(alpha_p). Since X_{8k+l'} = X_{l'} X_{8k} and
  W_b(p) = W_b(8(p >> 3)) for b >= 3 (V_3 is in the kernel), the e0-combination of the 16 lanes is
  e0 (x) a(p) (x) b(p >> 3), a(p) := (X_{l'}(p))_{l'<8}, b(P) := (X_{8k}(8P))_{k<256}. P = p >> 3 < 2^14 is
  the *octet* of p.
* opened level-1 row q, lane lam: e0 (x) e_lam (x) c(q), c(y) := (X_k(y))_{k<256}.
* final word k0 in K: e0 (x) e1 (x) delta_k0.

The lanes of an unopened level-1 row x are e0 (x) e_lam (x) c(x), lam < 8.

Facts (PROVED, elementary; (F4) also recomputed exhaustively for all y < 2^17, b <= 10 in `review/exh.log`):

(F1) c(y), y in any set of <= 256 distinct points, are linearly independent (deg X_k = k).
(F2) a(p), p in any set of <= 8 distinct points, are independent (same reason).
(F3) b(P), P in any set of <= 256 distinct octets, are independent: W_{3+i} = g_i o W_3 with g_i
     linearised of degree 2^i, so X_{8k}(z) is a polynomial of degree exactly k in zeta = W_3(z), and the
     values W_3(8P) are distinct for distinct P < 2^14.
(F4) W_b(y) depends only on y >> b, is 0 iff y >> b = 0 and 1 iff y >> b = 1. Hence c(y) is supported on
     k < 2^(s+1) when y < 2^(s+1), and likewise b(P) when P < 2^(s+1) (W_{3+i}(8P) depends only on P >> i).
     In particular c(0) = b(0) = delta_0 and c(1) = b(1) (the aliases).

Shells: shell(0) = {0}, shell(1) = {1}, shell(x) = [2^s, 2^(s+1)) for 2^s <= x < 2^(s+1).

---------------------------------------------------------------------------------------------------
## 3. Theorem A: d_x^U is a positional quantity

V := F^8 / F e1 (dimension 7). Vectors c, b are restricted to K below; abar := a mod e1. For an unopened
level-1 row x let

    k_pos(x) := dim { vbar in V : there are wbar_q in V (q in Q1) and t_p in F (p in Q0) with
                      vbar (x) c(x) + sum_q wbar_q (x) c(q) = sum_p t_p abar(p) (x) b(p>>3)   in V (x) F^K }.

k_pos depends on (Q0, Q1) and e1 only (it is n_Spec of `l1-lab.md`).

Challenge conditions. (A): the 61 stage-1 slice vectors (24 challenge, 37 positional) are independent on
the words a < 61 (`k0.md` 4.3; Delta_A != 0, degree <= 7,140). (B_x): on K, the 41 challenge block slices of
`k0.md` 4.3 are independent modulo P_x := span of the 66 positional block slices b(p >> 3) (37), c(q) (28),
c(x) (1).

**Theorem A (PROVED).** Let d_x^nc := rank_U(nc + lanes x) - rank_U(nc).
(i) For all positions and challenges, d_x^nc <= 7 - k_pos(x).
(ii) Under (A) and (B_x), d_x^nc = 7 - k_pos(x).
(iii) Under (K_x), d_x^U = d_x^nc.

Proof. Theta_x := {theta in F^8 : e0 (x) theta (x) c(x) in span_U(nc)}. The 8 lanes are independent on U
(c(x)_0 = 1), so d_x^nc = 8 - dim Theta_x. e1 is in Theta_x (final words).

(i) Let (vbar, wbar, t) be a solution and lift it: v (x) c(x) + sum_q w_q (x) c(q) + sum_p t_p a(p) (x) b(P_p)
= e1 (x) h on [8] x K for some h. Tensor with e0: e0 (x) w_q (x) c(q) is a combination of the lanes of the
opened row q; e0 (x) a(p) (x) b(P_p) is the e0-combination of the lanes of the opened row p; e0 (x) e1 (x) h
is a combination of final words. So v is in Theta_x and dim Theta_x >= 1 + k_pos(x).

(ii) Let e0 (x) theta (x) c(x) = nu in span_U(nc). Run stage 1 of `k0.md` Proposition 4.3 with all c_s = 0
and with theta (x) c(x), which has the form e0 (x) (functional of m_4), added to G: restricting to the
words of A_U and grouping by slice vector, (A) gives that the coefficients of the 61 slice vectors are
multiples t_p e0, t_i e0, and (4.1) there reads G + theta (x) c(x) = sum_p t_p ev_p + sum_i t_i v_i, an
identity of functionals of m_4 on [8] x K, where G collects the nc rows of the form e0 (x) (functional of
m_4): opened level-1 lanes w_q (x) c(q), final words e1 (x) h, and rows with challenge block slices; and
ev_p = a(p) (x) b(P_p), v_i = (lane' vector) (x) (challenge block slice). Grouping by block slice,

    theta (x) c(x) + sum_q w_q (x) c(q) + sum_p t_p a(p) (x) b(P_p) + sum_j tau'_j (x) b_j + e1 (x) h = 0

with b_j the 41 challenge block slices. Modulo F^8 (x) P_x only sum_j tau'_j (x) b_j + e1 (x) h remains. By
(B_x) the b_j are independent modulo P_x; expanding h in a basis that extends them gives tau'_j in F e1 for
every j. So the challenge terms join e1 (x) h, and reducing modulo e1 gives a solution with
vbar = theta mod e1. Hence dim (Theta_x / F e1) <= k_pos(x).

(iii) (K_x) gives rank_U(T_0 + lanes x) = rank_U(nc + lanes x) + 13, and dim_U T_0 = rank_U(nc) + 13 because
13 >= rank(coef mod nc) >= rank(coef mod nc + lanes x) = 13 (`k0.md` Theorem K0 (a)). QED

(B_x) is a nonzero polynomial condition for every (Q0, Q1, x): add the 41 challenge block slices one at a
time to a basis of P_x with Lemma 4.4 of `k0.md` (the span so far has dimension <= 66 + 40 = 106 < 252; the
entries X_{2^c k}(z^e), k in K, have pairwise distinct degrees). P_x is constant in the challenges, so the
minor argument is in the safe direction. Degree <= 255 * 1,003 = 255,765. Under H-ind, for fixed (Q0, Q1, x):
Pr[(B_x) fails] <= 255,765/2^128; over the 2^16 rows < 2^-94.0.

MEASURED (full model on all 32,256 coordinates of U; `rank/krxbat.log`, `review/bat_full.log`,
`consolidate/krv_rerun.log`): d_nc = d_U = 7 - k_pos(x) in 32 + 30 + 3 probe rows, with the values 7, 6, 5,
4, 3, 2, 1, 0 all occurring; (K_x) rank 13 in every probe.

---------------------------------------------------------------------------------------------------
## 4. Theorem B: the tensor lemma

O := set of occupied octets, n_P := #{p in Q0 : p >> 3 = P}, S_P := span{abar(p) : p >> 3 = P} in V.
C_1 := span{c(q) : q in Q1} in F^K, bbar and cbar the classes modulo C_1.
r := |O| - dim span{bbar(P) : P in O}.
N_m := sum of the m largest n_P; N'_m := sum of the m largest n_P after one largest has been removed.
E_2low := at least two occupied octets are < 32.
Al(x) := {P in O : b(P) in (C_1 + F c(x)) \ C_1}.

E_e1 (challenge event): for some 7 distinct positions of Q0 the vectors a(p_1), .., a(p_7), e1 are
dependent. Each determinant is a nonzero polynomial of degree <= 3 in (x_4, x_5, x_6) (the a(p_i) are
independent by (F2), and the vectors e1 span F^8). Under H-ind Pr[E_e1] <= C(37,7) * 3/2^128 < 2^-103.1.
Outside E_e1 the abar(p) of any <= 7 distinct opened positions are independent in V.

**Theorem B (PROVED+EXH; the EXH part is Theorem C2 only).** Outside E_e1, for every position set and
every unopened x: if c(x) is in C_1 then k_pos(x) = 7; otherwise

    k_pos(x) <= sum_{P in Al(x)} n_P     unless   N'_{r+2} >= 8   or   (N_{r+2} >= 8 and E_2low).

Proof. A solution gives A_P := sum_{p in P} t_p abar(p) in S_P with vbar (x) cbar(x) = sum_P A_P (x) bbar(P).
If cbar(x) = 0, every vbar is a solution (t = 0). Let cbar(x) != 0 and
Lambda := {mu in F^O : sum_P mu_P bbar(P) in F cbar(x)}; dim Lambda <= r + 1. For every functional psi on V,
(psi(A_P))_P is in Lambda. So the column space E of (A_P)_P is a subspace of Lambda, rho := dim E <= r + 1,
and T := supp E = {P : A_P != 0}.

*Good case, E = F^T.* Every P in T has bbar(P) = kappa_P cbar(x), and vbar = sum_{P in T} kappa_P A_P, where
only the P with kappa_P != 0, which are in Al(x), contribute. So vbar is in sum_{P in Al(x)} S_P. If every
solution is of this kind, k_pos(x) <= sum_{Al(x)} n_P.

*Bad case, |T| > rho.* Take a reduced echelon basis mu^1, .., mu^rho of E with pivots P_1, .., P_rho; then
A_P = sum_i mu^i_P v_i with v_i = A_{P_i} independent. For a non-pivot P' in T, 0 != A_{P'} = sum_{i in I}
mu^i_{P'} v_i, I = {i : mu^i_{P'} != 0}: a nonzero element of S_{P'} n sum_{i in I} S_{P_i}. Outside E_e1
this forces n_{P'} + sum_{i in I} n_{P_i} >= 8, with at most rho + 1 <= r + 2 octets: N_{r+2} >= 8.

*Refinement.* Let T_1 := {P : delta_P in E} and E' := E n F^{T \ T_1}; then E = F^{T_1} (+) E', E' has no
vector of weight 1, and rho' := dim E' >= 1 in the bad case. If E' has a vector of weight 2, then, as E'
is in Lambda, mu_1 b(P_1) + mu_2 b(P_2) is in span c(Q1 u {x}) on K with mu_1 mu_2 != 0, and Theorem C2 gives
P_1, P_2 < 32: E_2low holds, and N_{r+2} >= 8 by the bad case. Otherwise E' has minimum distance >= 3, so
|T \ T_1| >= rho' + 2. Let P* be an octet of largest occupancy. The column space of (A_P)_{P in T \ T_1} is
E'. Puncture at P* (if P* is in T \ T_1): the dimension stays rho' (no weight-1 vector), the length is still
>= rho' + 1, every remaining A_P is nonzero. The bad-case argument applied to the punctured tensor gives at
most rho' + 1 <= r + 2 octets, none equal to P*, of total occupancy >= 8: N'_{r+2} >= 8. QED

The exception is real: with Q0 containing 16..19 and 24..27 (octets 2 and 3, four positions each) and
neither of the rows 2, 3 opened, b(2), b(3) lie in span(c(2), c(3)) and k_pos(2) = k_pos(3) = 1 with
Al empty (MEASURED, `rank/kpos.log`, `review/bat_full.log`; the relation itself: `consolidate/basics.log`).

---------------------------------------------------------------------------------------------------
## 5. Theorems C, C2: mixed relations with one or two octets, for all position sets

Split k = j + 32 kappa (j < 32, kappa < 8). Every k with kappa >= 1 is in K. c(y)_k = u(y)_j w(y)_kappa with
u(y) = (X_j(y))_{j<32}, w(y) = ML(W_5, W_6, W_7)(y); b(P)_k = u'(P)_j w'(P)_kappa with
u'(P) = ML(W_3..W_7)(8P), w'(P) = ML(W_8, W_9, W_10)(8P). w_+, w'_+ := the 7 coordinates kappa >= 1.
u(y) for <= 32 distinct y are independent; u'(P) for distinct P are independent (as (F3)). By (F4):
w_+(y) = 0 iff y < 32; w_+(y) = delta_1 iff y in [32,64); the same for w'_+(P).

**Flattening (PROVED).** If sum_{P in T} mu_P b(P) = sum_{y in Y} gamma_y c(y) on K with |Y| <= 32, then on
the coordinates kappa >= 1: sum_P mu_P u'(P) w'_+(P)^T = sum_y gamma_y u(y) w_+(y)^T, and since the u(y) are
independent, gamma_y w_+(y) is in span{w'_+(P) : P in T} for every y.

Exhaustive inputs (exact; `rank/kernel.log`, `low.log`, `c2.log`, `c2b.log`; recomputed with separate field
and basis code in `review/exh.log`):

* EXH-K. The F_2-linear map (y, P) -> (W_b(y) + W_{b+3}(8P))_{b=5,6,7} on F_2^16 x F_2^14 has rank 19 and
  kernel {y >> 5 = P >> 5 in {0,1}} (linear algebra on a basis, hence on the whole domain).
* EXH-Theta. For c = 1..6 and P in [2^c, 2^(c+1)): b(P) = sum_{y in shell(P)} Theta_c[P][y] c(y) on all 256
  coordinates, and no entry of Theta_c is 0.
* EXH-1. Over all 268,959,744 class triples (y >> 5, P_1 >> 5 <= P_2 >> 5): w_+(y) is in
  span(w'_+(P_1), w'_+(P_2)) only if y < 32, or y in [32,64) and some P_i in [32,64), or y in [64,128) and
  {P_1 >> 5, P_2 >> 5} = {2,3}.
* EXH-2. All 246,016 2x2 minors of Theta_5 and all 4,064,256 2x2 minors of Theta_6 are nonzero.

**Theorem C (one octet; PROVED+EXH).** If b(P) = sum_{y in Y} gamma_y c(y) on K with |Y| <= 29, then
P < 32 and every y with gamma_y != 0 is < 32. Any dependency among the c(y)|K, y in Y, |Y| <= 32, is
supported in [0,32).

Proof. Let y >= 32 with gamma_y != 0. By flattening w_+(y) = c w'_+(P), c != 0. Write t_b = W_b(y),
t'_b = W_{b+3}(8P). By (F4) the nonzero patterns are nested (t_7 != 0 => t_6 != 0 => t_5 != 0). If t_5, t_6
are both nonzero, the coordinates kappa = 1, 2, 3 give t_5 = c t'_5, t_6 = c t'_6, t_5 t_6 = c t'_5 t'_6,
so c = 1. If only t_5 != 0, then y is in [32,64), t_5 = 1, w'_+(P) = c^-1 delta_1, so P is in [32,64),
t'_5 = 1 and c = 1. In both cases (W_5, W_6, W_7)(y) = (W_8, W_9, W_10)(8P), and EXH-K gives y, P in [32,64).
If no y >= 32 is supported, the flattened right side is 0, so w'_+(P) = 0 and P < 32. So P < 64 and the
support is in [0,64). Exclude P in [32,64): by EXH-Theta b(P) = sum_{y in [32,64)} Theta_5[P][y] c(y) with
all 32 coefficients nonzero; on the coordinates k in [32,64) the vectors c(y), y in [32,64), are u(y)
(independent), and the c(y) with y < 32 vanish there, so gamma_y = Theta_5[P][y] != 0 for all 32 points of
[32,64), against |Y| <= 29. Hence P < 32, the flattened left side is 0, and gamma_y w_+(y) = 0: the support
is in [0,32). The second statement is the same argument with left side 0. QED

**Theorem C2 (two octets; PROVED+EXH).** If mu_1 b(P_1) + mu_2 b(P_2) = sum_{y in Y} gamma_y c(y) on K with
P_1 != P_2, mu_1 mu_2 != 0 and |Y| <= 29, then P_1, P_2 < 32.

Proof. (i) P_1, P_2 >= 32. Then w'_+(P_i) != 0 and u'(P_1), u'(P_2) are independent, so the flattened left
side is nonzero and some y >= 32 is supported. By EXH-1 either (i-a) some P_i, say P_1, is in [32,64) and
every supported y >= 32 is in [32,64); or (i-b) P_1 in [64,96), P_2 in [96,128) and every supported y >= 32
is in [64,128).
(i-a) The flattened right side has all columns in F delta_1. If P_2 >= 64, column kappa = 2 of the left side
is mu_2 W_9(8P_2) u'(P_2) != 0: contradiction. So P_1, P_2 are in [32,64) and, as in Theorem C,
gamma_y = mu_1 Theta_5[P_1][y] + mu_2 Theta_5[P_2][y] for all 32 y in [32,64) (gamma_y := 0 off Y). At least 3
of these vanish, so a 2x2 minor of Theta_5 vanishes: contradiction with EXH-2.
(i-b) Flatten with k = j + 64 kappa' (j < 64, kappa' in {1,2,3}; all in K). By (F4) b(P_i) and c(y), y < 128,
vanish for k >= 128, c(y) vanishes on k >= 64 for y < 64, and (c(y) on [64,128))_{y in [64,128)} is a basis
of F^64. So gamma_y = mu_1 Theta_6[P_1][y] + mu_2 Theta_6[P_2][y] for all 64 y in [64,128); at least 35
vanish: contradiction with EXH-2.
(ii) Exactly one of them, say P_2, is >= 32. Then w'_+(P_1) = 0 and the flattened identity is that of
Theorem C for P_2 alone, which is impossible as shown there. QED

---------------------------------------------------------------------------------------------------
## 6. Theorem D: the explicit count n(x)

E_L1 := {|Q1 n [16,32)| >= 11}.

    n(x) := #{p in Q0 : p >> 3 in shell(x)}   if x < 16 and shell(x) \ {x} is contained in Q1;   n(x) := 0 otherwise.

Exhaustive inputs (`rank/low.log`; recomputed in `review/exh.log`). The relation space
N := {delta in F^[0,32) : sum_y delta_y c(y) vanishes on K} has dimension 4 (the c(y), y < 32, are a basis of
F^[0,32), and such a combination is supported on the coordinates [16,20)).
* EXH-N. N restricted to the 16 indices [16,32) is MDS: 1,820 of 1,820 4x4 minors are nonzero.
* EXH-N5. For every P in [16,32), N and Theta_4[P], restricted to [16,32), span an MDS code of dimension
  5: 69,888 of 69,888 5x5 minors are nonzero.

**Theorem D (PROVED+EXH).** For (Q0, Q1) not in E_L1 and x unopened: Al(x) is contained in
{P in O : P in shell(x)}, and Al(x) is empty unless x < 16 and shell(x) \ {x} is contained in Q1. Hence
sum_{P in Al(x)} n_P <= n(x).

Proof. Let P be in Al(x): b(P) = lambda c(x) + sum_{q in Q1} gamma_q c(q) on K, and lambda != 0 in every such
representation. By Theorem C (29 points), P < 32, x < 32, and the representation is supported on
(Q1 u {x}) n [0,32). By EXH-Theta and (F4), b(P) = sum_{y in shell(P)} Theta[P][y] c(y) on all 256
coordinates with all coefficients nonzero. So delta := Theta[P] - gamma is in N.
Outside E_L1, gamma has weight <= 11 on [16,32). If P is in [16,32), then gamma restricted to [16,32) is
Theta_4[P] - delta there, a nonzero word of the 5-dimensional MDS code of EXH-N5, of weight >= 12:
impossible. If P < 16, then Theta[P] vanishes on [16,32), so delta restricted to [16,32) equals gamma there
and has weight <= 11 < 13; by EXH-N delta = 0 and gamma = Theta[P]. So shell(P) is contained in Q1 u {x},
and gamma_x = lambda != 0 gives x in shell(P). QED

Pr[E_L1] = Pr[Hyp(2^16, 16, 28) >= 11] = 2^-114.3 under H-pos (exact).

**Theorem P (summary of sections 3-6; PROVED+EXH).** For every (Q0, Q1) not in E_GP' u E_L1 (E_GP' as in
section 7), every challenge value with (K_x), (A), (B_x), not E_e1, and every unopened level-1 row x:

    d_x^U = 7 - k_pos(x),   and   either c(x) in C_1 (then d_x^U = 0)   or   d_x^U >= 7 - n(x).

So a row can be reduced without being class S only if x < 16, every other row of its shell is opened, and
a level-0 position is opened in 8 * shell(x).

MEASURED: k_pos(x) = min(7, n(x)) in every non-exceptional row examined: 27,268 unopened rows of 720
biased position sets (`rank/rand_2*.log`), 14,862 rows of 4,346 sets with separate code
(`review/kp_a.log`, `kp_b.log`), 2,514 rows of a re-run on new seeds (`consolidate/kp_rerun.log`); 0
violations of Theorems B + D. Equality is not proved and not used.

---------------------------------------------------------------------------------------------------
## 7. Probability of the exception (H-pos)

E_GP' := {N'_{r+2} >= 8} u {N_{r+2} >= 8 and E_2low}, an event on (Q0, Q1).

**Lemma 7.1 (level-0 relations; PROVED+EXH).** r_0 := |O| - rank{b(P)|K : P in O} is 0 unless at least 13
occupied octets lie in [16,32) (event L_0).
Proof. A relation v = sum tau_P b(P) is supported on the coordinates [16,20). The b(P), P < 32, are a basis
of F^[0,32) ((F3), (F4)), so v = sum_{P<32} nu_P b(P), and by (F3) on the <= 37 + 32 vectors involved tau is
supported on O n [0,32) and equals nu. EXH (`rank/low.log`, `review/exh.log`): the 4-dimensional space of
such nu is MDS on [16,32) (1,820 of 1,820 minors), so nu has weight >= 13 there. QED
Pr[L_0] <= Pr[Hyp(2^17, 128, 37) >= 13] = 2^-99.2.

**Lemma 7.2 (level-1 steps; PROVED).** Let r_1 := 28 - (rank{b(O), c(Q1)}|K - rank b(O)|K). For every Q0,
Pr[r_1 >= rho | Q0] <= C(28, rho) (41/(2^16 - 27))^rho.
Proof. Draw Q1 one point at a time. After j points let S be the span so far in F^K and
S^+ := {v in F^256 : v|K in S}; dim S^+ <= |O| + j + 4 <= 41 + j. By (F1) at most dim S^+ rows y have c(y) in
S^+, and the j rows already drawn are among them, so at most 41 of the 2^16 - j remaining rows make the next
step dependent. Union over the rho-subsets of steps. QED

r <= r_0 + r_1, because rank{b(O), c(Q1)}|K = dim C_1 + dim span bbar(O) and dim C_1 <= 28.

**Lemma 7.3 (occupancies; exact).** Given the occupancy profile (the multiset of the n_P) the set of occupied
octets is a uniform subset of the 2^14 octets. Enumerating the 6,630 profiles in exact rationals (total
probability exactly 1; `rank/prob.log`, `review/prob_r.log`, `consolidate/l1numbers.log`, three scripts):

    m                          2        3        4        5        6        7
    Pr[N_m >= 8]              -54.86   -37.37   -24.58   -17.41   -10.77   -4.84      (log2)
    Pr[N'_m >= 8]             -86.58   -56.45   -32.73   -24.88   -17.55   -10.82
    Pr[N_m >= 8 and E_2low]   -64.10   -46.51   -33.63   -26.38   -19.66   -13.65

**Corollary 7.4 (PROVED+EXH, H-pos).** With q := 41/(2^16 - 27) and A_rho := {N'_{rho+2} >= 8} u
{N_{rho+2} >= 8 and E_2low}:

    Pr[E_GP'] <= Pr[L_0] + sum_{rho=0..5} C(28,rho) q^rho Pr[A_rho] + C(28,6) q^6 <= 2^-42.97.

Proof. Outside L_0, r <= r_1. A_rho is increasing in rho and is a function of Q0, and Lemma 7.2 holds for
every Q0, so Pr[A_{r_1}, r_1 <= 5] <= sum_rho Pr[A_rho] max_{Q0} Pr[r_1 >= rho | Q0]. QED
Terms rho = 0..5 (log2): -64.10, -52.35, -44.83, -44.69, -45.50, -47.25; tail rho >= 6: -45.33.

The bound is set by Lemma 7.2 (2^-10.6 per step), not by anything observed: r_0 + r_1 = 0 in 20,000 of
20,000 uniform position sets, and in biased sets it was nonzero only together with an opened level-1 row
< 4 and a low octet (MEASURED, `rank/rdef.log`).

---------------------------------------------------------------------------------------------------
## 8. The matching side: a reserve of 662 pads

### 8.1 Theorem F' (fold-through with a smaller reserve; PROVED)

Row types as in `row-condition.md` section 3. For a functional f on m write f(a, l) for its weight at
coordinate 16a + l. Class map: d_l(f)(a) := e0[0] f(a, l) + e0[l] f(a, 0), l = 1..15, a in A_U; d(f) = 0 iff
f = e0 (x) g on U, so d vanishes on type-1 and type-2 functionals.

Reserve: Sigma_0 := {(a, l) : a < 37, l < 16} u {(a, l) : 37 <= a < 51, l in {0,1,2,4,8}}, 592 + 70 = 662
pads. Equation set S := {(l, a) : a < 37, 1 <= l <= 15} u {(2^g, a) : 37 <= a < 51, g < 4}, 611 equations;
eps(f) := (d_l(f)(a))_{(l,a) in S} is a function of f on Sigma_0.

**Theorem F'.** Let T be a set of functionals of types 0/1/2 whose type-0 members are the 646 type-0 rows of
T_0 (for instance T = T_0 + the lanes of a level-1 row). D := span of the lane slices of the type-0 rows,
D1 := span of the block slices of the type-1 members of T and of all u in D. Assume (N), Sigma contains
Sigma_0, and
  (a') for every f in the span of the type-0 rows: eps(f) = 0 implies d(f) = 0;
  (b) a set K1 of blocks, every word of which is covered (some (a, l) in Sigma), with D1 -> F^K1 injective;
  (c) every nonzero block contains a covered word.
Then every f in span(T) that vanishes on Sigma vanishes on U: rank(T|Sigma) = rank_U(T).

Proof. Write f = f_0 + e0 (x) g_1, f_0 in the span of the type-0 rows. f vanishes on Sigma_0, so eps(f) = 0;
eps(e0 (x) g_1) = 0, so eps(f_0) = 0 and by (a') d(f_0) = 0, hence d(f) = 0: f(a, l) = e0[l] g(a) on U with
g = u + g_1, u := f_0(., 0)/e0[0] in D. If word a is covered by (a, l), then 0 = f(a, l) = e0[l] g(a), so
g(a) = 0. Write g = g' + e1 (x) h with the block slices of g' in D1 and h from the final words.
d'_{l'} := e1[0] g(., l') + e1[l'] g(., 0) lies in D1 and vanishes on K1, so it is 0 by (b); so g = e1 (x) t
on the nonzero blocks, and by (c) t = 0. QED

### 8.2 Proposition A' ((a') for every position set; PROVED-MOD H-ind)

**Proposition A'.** For every Q0 of 37 distinct positions and every Q1 there is a nonzero polynomial
Delta' in the challenges, of total degree <= 19,216, such that (a') holds wherever Delta' != 0 and (N)
holds. Under H-ind Pr[E'_D] := Pr[Delta' = 0] <= 19,216/(2^128 - 1) < 2^-113.7. E'_D does not depend on the
level-1 row x, so there is no union over rows.

Proof. Let R0 be the free space on the 646 type-0 rows and delta, eps the maps induced by d and eps;
(a') is rank eps = rank delta.

*Upper bound, all challenge values: rank delta <= 603.* 43 formally independent combinations of rows lie
in ker delta for every challenge value: (i) 37, sum_l e0[l] (lane l of opened row p) = e0 (x) ev_p; (ii) 5,
(1 + x_3)(even DEEP row) + x_3 (odd DEEP row) of each fold-3 point, a type-1 functional; (iii) 1,
c0_3 + x_3 L_3 + x_3 (1 + x_3) c1_3 = <m_4, bind(w_3)>, type 1, where L_3 is a formal combination of header,
DEEP and coefficient rows of folds 0..2 (`k0.md` section 3) and c0_3 occurs in none of (i), (ii).

*Lower bound where one minor does not vanish.* If a 603-minor of the matrix of eps (entries polynomial in
the challenges) is nonzero at a challenge value, then 603 <= rank eps <= rank delta <= 603 there. This is
an absolute rank with a proved upper bound, so the semicontinuity is in the safe direction. It remains to
exhibit, for every Q0, one point over an extension field where rank eps >= 603.

*Witness point.* All challenges independent transcendentals, with the batching scalars specialised:
G_0 = G_1 = G_2 = 1; the fold-0 batching scalars of the DEEP points 2..6 of fold 0 are 0; all batching
scalars of the DEEP points of folds 1, 2 are 0. Three sources remain in the coefficient rows of folds
0..3: the header sources h_1, h_2 and the first fold-0 point phi; r_s := rho_{1,s}.
Lane functionals psi^g(f)(a) := x_g f(a, 0) + (1 + x_g) f(a, 2^g), g < 4; psi^g is a multiple of d_{2^g}
under (N), vanishes on functionals that factor through m_{g+1} (P1), and for f with weight w on m_g
equals pi_g (x_g w[2^(4-g) a] + (1 + x_g) w[2^(4-g) a + 1]), pi_g := prod_{i<g}(1 + x_i) (P2).
Step 1: on the columns (l, a), a < 37, the lanes l = 1..15 of the opened rows form e0[0] (I_15 (x) V),
V = (X_a(alpha_p))_{a<37, p in Q0}, invertible because deg X_a = a and the 37 points are distinct. So the
positional rows have eps-rank 555.
Step 2: P := span{ev_p on the words [0,51)} has dimension 37 and is defined over F; let Phi be the 14
functionals on F^51 vanishing on P. phi (x) psi^g is a combination of coordinates of eps (lanes 0 and 2^g
of words a < 51 are in Sigma_0) and vanishes on every positional row. So rank eps >= 555 + rank C, with
C = (C_0, .., C_3): (span of the 54 challenge rows) -> Y^4, Y := F^51/P, C_g(f) := psi^g(f) mod P.
Step 3: by (P1), if B_g are sets of elements of the challenge span that factor through m_g with C_g(B_g)
independent in Y, then rank C >= sum_g |B_g|.
Step 4: by Lemma 4.4 of `k0.md`, at most 14 slice vectors at distinct transcendental points are independent
in Y (their entries on the words a < 51 have pairwise distinct degrees 16a, 8a, 4a, 2a or a; 37 + 14 = 51).
With (S3) of `l1-match.md` 4.2 (psi^f of the even DEEP row, of E_{f,s}, O_{f,s}, l_{f,s} are explicit
nonzero multiples of the slice vector of the source):
  B_0 (8): H_1, H_2 and the even DEEP rows of the 6 fold-0 points; images are multiples of 8 slice vectors.
  B_1 (14): l_{1,h_1}, l_{1,h_2} (in the span because the 4x4 matrix expressing H_s, c0_0, c1_0 in E_{0,s},
    O_{0,s} has determinant d_1 d_2 (z_1 + z_2)(1 + z_1 z_2) != 0); l_{1,i} of the 6 fold-0 points; the even
    DEEP rows of the 6 fold-1 points. 14 slice vectors at 14 distinct points.
  B_2 (14): l_{2,i} of the 6 fold-1 points; the even DEEP rows of the 5 fold-2 points; and Xi, c0_2, c1_2
    with Xi := sum_s C_s (r_s/A_s) l_{2,s}, A_s := r_s + x_1 (1 + x_1)(1 + r_s)^2, over s in {h_1, h_2, phi}.
    The last three have images sum_s C_s kappa_{2,s} pi_2 c_s v_s with coefficient rows
    c_s = r_s (x_2 + (1 + x_2) r_s^2)/A_s, x_2, 1 + r_s^2; the functions f(r) = r (x_2 + (1 + x_2) r^2)/(r + c (1 + r^2))
    (c = x_1 (1 + x_1)), 1, r^2 are linearly independent over F(x_1, x_2) (if f = alpha + beta r^2, the r^4
    coefficient gives beta c = 0 and then the r^3 coefficient gives 1 + x_2 = 0), so the 3x3 alternant at three
    independent transcendentals is nonzero. With the 11 DEEP images: 14 slice vectors, independent.
  B_3 (12): l_{3,i} of the 5 fold-2 points; the even DEEP rows of the 5 fold-3 points; c0_3, c1_3, whose
    images have coefficient rows x_3 and 1 + rho_{3,s}, of rank 2. 13 slice vectors, independent.
So rank C >= 8 + 14 + 14 + 12 = 48 and rank eps >= 603. Choose the minor on 555 positional and 48 challenge
rows. Degree: positional rows 4 each (2,220); the 48 challenge rows of largest degree among the 54:
8 * 829 + 2 * 819 + 12 * 411 + 12 * 208 + 10 * 107 + 4 * 57 = 16,996. Schwartz-Zippel with x_0 on F \ {0}. QED

The proof uses of the positions only that the 37 points alpha_p are distinct. The full line-by-line
derivation of the memberships in B_1, B_2 is `l1-match.md` 4.2-4.3 (re-derived by the reviewer; the degree
count 19,216 was not recounted term by term, and any bound below 2^20 gives < 2^-108).

MEASURED: rank eps = rank delta = 603 in 11 position sets (`match/batD.log`) and in 27 of 27 with a
separate builder (`review/bat_full.log`, `aprime.log`); 13 extra words give 602 and 36 full words 592, so
Sigma_0 is sharp for this construction. Theorem F' end to end: rank(T'|Sigma*) = rank_U(T') on all 32,256
coordinates of U in 30 of 30 probes (`review/bat_full.log`) and 3 of 3 in `consolidate/krv_rerun.log`.

### 8.3 The matching for the new reserve (PROVED; numbers by script)

R := the 662 pads of Sigma_0. Graph M'(pi, K1), K1 = the 16 pad blocks + K_mix: left vertices are the 77
pad words 51..127 (neighbours: their own 16 pads, none in R), the 8 words of each block of K_mix (for each
of the 16 coordinates c the pad pi(c) if it is not in R), and one vertex for every other mixed block (128
coordinates). Right vertices: the 1,386 pads outside R. K_mix completes the pad blocks to an information
set of D1: D1 has rank 16 on the pad blocks (28 untwisted points, prefix k < 16), so |K_mix| <= 92 (91 for
a level-1 row). Such K1 are called admissible. t'(pi, K1) := the deficiency of M'.

Sigma* := Sigma_0 + one coordinate for each left vertex (the matched one where there is one) satisfies
(b), (c) and contains Sigma_0. Deleting the t' unmatched coordinates leaves a partial transversal of the
pad clusters: the pads of R are their own clusters and are neighbours of no left vertex, and matched pads
are distinct.

Tail: the union bound of `row-condition.md` section 6 word for word (minimal Hall violator S with i pad
words, j mixed words, h blocks, target set T; bounds A and B; union over (i, j, h), S, T and over all K_mix
at once), with 992 -> 662, 985 -> 658, 1,056 -> 1,386, 66 -> 77. The constant 658: R meets every residue
class mod 128 in at least 4 pads (pad 16a + l has residue 16(a mod 8) + l, and a = l', l' + 8, l' + 16,
l' + 24 are all < 37), so a final lane is allowed at most 662 - 4 reserved pads. The argument was
re-audited in `l1-match.md` 2.1 and re-derived by the reviewer; the sum was evaluated by three scripts
(`match/mb2.py`, `review/mbr.py` written from the text, and a re-run `consolidate/mb_new_rerun.log`), the
leading terms in exact rationals (`match/mbcheck.py`).

    r                                        1        2        3        4        5        6         7
    p'_r := Pr[t' >= r, some admissible K1]  -15.15   -31.29   -48.02   -65.17   -82.64   -100.37   -118.33   (log2)
    old reserve (992 pads)                   -5.83    -12.65   -20.07   -27.90   -36.05   -44.46    -53.10

times 1 + 2^-38 for the mixer's modulo bias (included in the totals of section 9). The entries are rounded
to the nearest 0.01; as an upper bound p'_1 <= 2.7597e-5 < 2^-15.14. Leading term C(1888, r)(658/2032)^(16r): r dead words, a word
being dead when all 16 of its pads are reserved. Because the union runs over all K_mix, p'_r bounds a
function of pi alone, t'_max(pi) := max over admissible K1 of t'(pi, K1).
MEASURED (Monte Carlo of the mixer, `match/mc_new_a.log`): 10 trials with a dead word in 400,000 (the bound
predicts 11.0).

### 8.4 Theorem 5.2' (PROVED-MOD the inherited Lemma L and Lemma 4.2)

Assume (N), all batching scalars nonzero, not E'_D. For every unopened level-1 row x and every admissible
K1: d_x^gen >= d_x^U - kappa_0 - t'(pi, K1).

Proof. T' := T_0 + lanes(x). rank(T'|Sigma*) = rank_U(T') (Theorem F' with Proposition A'); removing t'
coordinates, rank(T'|Sigma) >= rank_U(T') - t'; Lemma L at gamma_0 = 0: a'_gen >= rank_U(T') - t' =
dim_U T_0 + d_x^U - t'; Lemma 4.2: a_gen <= dim_U T_0 + kappa_0. QED

---------------------------------------------------------------------------------------------------
## 9. Theorem L1 and its proof

**Theorem L1 (PROVED-MOD).** For the Recovery stand-in, under D_int, H-ind, H-pos and the inherited results
of section 1,

    Pr[some unopened level-1 row is class B]  <=  3.2e-18  <  2^-58.1.

Proof. Let G be the event that all of the following hold: (N); all batching scalars nonzero; not E'_D;
(A); not E_e1; (K_x) and (B_x) for every unopened level-1 row x. Under H-ind (union bounds over fixed rows
for a fixed position set, then averaged over the positions):

    Pr[not G] <= 2^-90.6 ((K_x), `k0.md`) + 2^-94.0 ((B_x)) + 2^-103.1 (E_e1) + 2^-113.7 (E'_D)
                 + 2^-115.2 ((A)) + 2^-121 (a zero scalar) + 2^-124 (not N),

and together with the 2^-99.4 of Theorem R this is 2^-90.51.

On G, kappa_0 = 0 ((K_x) implies (K0)). Fix an unopened x.
* If d_x^U = 0, x is class S for all scales and all gamma_0 (Theorem 5.2 of `row-condition.md`, second
  part, by (K_x)): not class B.
* If d_x^U > t'_max(pi), then d_x^gen >= 1 by Theorem 5.2': x is gen-H.
So on G a gen-B row needs 1 <= d_x^U <= t'_max. Now use Theorem P:
* if (Q0, Q1) is not in E_GP' u E_L1, every unopened x has d_x^U = 0 or d_x^U >= 7 - n(x), so a gen-B row
  needs t'_max >= max(1, 7 - n_max), n_max := max over unopened x of n(x);
* if (Q0, Q1) is in E_GP' u E_L1, nothing is known about d_x^U and a gen-B row needs t'_max >= 1.
t'_max is a function of pi; n_max, E_GP', E_L1 are functions of (Q0, Q1). By D_int they are independent:

    Pr[G and some unopened level-1 row is gen-B]
       <=  p'_7 + sum_{j=1..6} Pr[n_max >= j] p'_{7-j}  +  p'_1 (Pr[E_GP'] + Pr[E_L1]),

the first sum being a union bound for {t'_max >= max(1, 7 - n_max)} over the events {n_max >= j, t'_max >= 7 - j},
j = 0..6. Finally Theorem R: Pr[class B somewhere] <= Pr[gen-B somewhere] + 2^-99.4.

n_max >= j needs one of the five shells {0}, {1}, {2,3}, {4..7}, {8..15} with exactly |shell| - 1 of its rows
opened and at least j of the 37 level-0 positions among the 8 |shell| positions of its octets. Under H-pos
(exact hypergeometric values, union over the shells):

    j                 1       2        3        4        5        6
    Pr[n_max >= j]    -7.79   -17.81   -28.68   -40.26   -52.51   -65.39      (log2)
    times p'_{7-j}    -108.17 -100.45  -93.85   -88.28   -83.80   -80.53

    p'_7 + sum_j ...                               = 2^-80.38
    p'_1 (Pr[E_GP'] + Pr[E_L1])  (2^-15.15 * 2^-42.97)  = 2^-58.12
    Pr[not G] + Theorem R                          <= 2^-90.51
    total                                          <= 3.199e-18 = 2^-58.12

(`consolidate/l1numbers.log`; the reviewer's `review/prob_r.log` gives the same total with a slightly
larger first line, see repair R3 in section 12.) QED

Independence used: pi independent of (positions, challenges) (D_int), for the products; the scales
independent of the rest (D_int), inside Theorem R; challenges independent and uniform given the positions
(H-ind), for Pr[not G]; Q0, Q1 uniform and independent (H-pos), for Pr[n_max >= j], Pr[E_GP'], Pr[E_L1].
No independence between pi and the choice of K1 is needed (the tail is uniform over K1).

**How to read 2^-58.1.** It is 2^-15.15 * 2^-42.97: one dead word times the event E_GP'. Neither factor is
an observed failure. A dead word has never cost rank in any model run (in 85,422,432 (row, pad selection)
samples of the lab the pad-rank excess equals d_x^U). E_GP' is bounded by Lemma 7.2, which charges 2^-10.6
for each opened level-1 row where the measured frequency of a relation is 0 in 20,000 uniform sets. The
next term, 2^-80.4, is an alias row with 6 opened positions in its octet and one dead word (the case
n = 6, d = 1 exists: positions 8..13, row 1 unopened, d_U = 1, `consolidate/krv_rerun.log`).

---------------------------------------------------------------------------------------------------
## 10. What the other notes add

### 10.1 A second positional theorem (`l1-alt.md`; PROVED, superseded in strength)

`l1-alt.md` Theorem D, found independently: for every position set, outside challenge events of total
probability < 2^-90.5, every unopened level-1 row has d_x^U = 0 (class S) or
d_x^U >= 7 - n_{P*} - n_Bad, where the octets are split greedily into Good (independent modulo C_1) and Bad,
P* is any Good octet in the expansion of cbar(x), and k_pos(x) = 0 when cbar(x) is not in span(bbar). The
reviewer re-derived it and found 0 violations in 23,641 rows. With its own counting lemma (4 resp. 41
roots per step) and the old reserve it gives 2^-34.09; with the new reserve 2^-42.45. It is weaker than
Theorem L1 because its exception is charged at N_{rho+1} >= 6 where Theorem B needs N'_{rho+2} >= 8. It
stands as an independent proof that d_x^U is controlled by positional data for every position set.

### 10.2 The bound with no assumption on the positions (`l1-match.md` 6.3; PROVED-MOD D_int, H-ind)

Without H-pos and without Theorem P: on G a gen-B row needs t'_max >= 1, so
Pr[some unopened level-1 row is class B] <= p'_1 (1 + 2^-38) + Pr[not G] + 2^-99.4 <= 2.76e-5 = 2^-15.1.

### 10.3 Reduced rows are real (lower bounds; `l1-alt.md` section 8, `l1-lab.md`, `hall-exceptional.md`)

* d_x^U <= 7 - k_pos(x) always (Theorem A (i)). Row 0 unopened with n_0 opened positions in [0,8) has
  d_0^U <= 7 - n_0 outside E_e1. Pr[n_0 = 5] = 2^-53.55, Pr[n_0 = 6] = 2^-66.55, the same for row 1 and
  [8,16): rows with 1 <= d_x^U <= 2 that are not class S occur with probability about 2^-52.6 (the upper
  bound on d is proved; that the row is not further reduced is Theorem P outside E_GP'; the conditioning was
  not treated rigorously). So any argument of the form "d_x^U > t" must sum Pr[d = n] Pr[t >= n].
* Some unopened row is class S with probability >= 2^-78.72 (`row-condition.md` section 8). The simulator's
  recomputation of class-S leaves stays necessary.
* The list of identities of Theorem E2 of `hall-exceptional.md` is incomplete as a statement for all
  position sets: on K the shells -1, 0, 1 and 4 merge, because the zero final words 16..19 are the
  coordinates that separate them. If the 16 level-1 rows 16..31 are opened, rows 0..3 are class S with no
  opened level-0 position (`l1-lab.md` Proposition X; PROVED and MEASURED). This set lies in E_L1, so it is
  consistent with Theorem D. Nothing in this note uses E2.

### 10.4 The lab (`l1-lab.md`; MEASURED)

652 position sets (320 uniform, 288 adversarial in 14 families, 44 auxiliary), two pad selections each,
every one of the 2^16 rows: d_x^pad = d_x^U in all 85,422,432 (row, pad selection) samples; d_x^U =
7 - n_Spec(x) in all 42,711,216 rows; (K_x) in all rows; all 579 samples with d = 0 are class S; no class B.
Exhaustive general-position checks that enter no bound here: Theta_c minors (all sizes for c <= 4, sizes
<= 5, 3, 3 for c = 5, 6, 7), the two-octet transition matrices, pairs and triples of points on K, and
Proposition X2 (225,792,840 maximal minors; recomputed by the reviewer). Of these the reviewer recomputed
X2, the pairs and the low-region triples only.

---------------------------------------------------------------------------------------------------
## 11. Combined status of the row condition (Recovery stand-in, idealised model)

| clause | status | bound | hypotheses |
|---|---|---|---|
| no unopened level-0 row is class B | PROVED-MOD (`k0.md` Corollary 7.1) | <= 2^-98.6 | D_int, H-ind; inherited E_D, Theorem R, Lemmas L, 4.1, 4.2, Theorems F, 5.1, matching lemma. Holds for every position set (no H-pos) |
| no unopened level-1 row is class B | PROVED-MOD (Theorem L1) | <= 2^-58.1 | D_int, H-ind, H-pos; inherited Theorem R, Lemmas L, 4.2, (K_x), (A) |
| class-B clause, both trees | PROVED-MOD (union of the two) | <= 2^-58.1 | all of the above |
| pair clause (two hidden rows of a tree with pair rank 0) | OPEN | none | not needed if the leaf hash is bound to the row position |
| other profiles, small data | not covered | | (K_x) fails at 3,072 data words; all counts are profile-specific |

So beta, as defined with the pair clause, still has no bound. With a position-bound leaf hash the row
condition is the class-B clause alone, and for the stand-in profile it is bounded by 2^-58.1 on paper,
under D_int, H-ind and H-pos. This is not a cryptographic level and not the level of the level-0 tree;
the distance is items 1 and 2 of section 13.

Level 0 is not affected by anything in this note, with one remark: Theorem F' has a level-0 variant (38
full words and 14 extra words, 678 reserved pads; `l1-match.md` section 3, remark, not written out) that
would replace E_D (2^-99.9, degree count never re-derived) by an event of the size of E'_D. Not done, and
it would not change 2^-98.6 materially because Theorem R contributes 2^-99.4.

---------------------------------------------------------------------------------------------------
## 12. Repairs applied and claims cut

* R1 (`l1-rank.md`): the law of the positions is the separate hypothesis H-pos, not part of D_int. Applied
  in sections 0, 1, 7, 9.
* R2 (`l1-rank.md`): the term "E_D 2^-99.9 inherited" and the gap about it are dropped. In the composition
  Theorem F is not used at all; Theorem A needs (A) (7,140/2^128, no union over rows) and Theorem F' needs
  E'_D.
* R3 (`l1-rank.md`, `l1-review.md` section 5): Pr[n_max >= 7] = 2^-78.72 was charged in full. The review
  justifies dropping it by "such rows have d = 0", which is the equality k_pos = min(7, n), MEASURED only.
  The term is dropped here for a different, proved reason: a row with n(x) >= 6 still needs t'_max >= 1 to be
  gen-B, so it is covered by the j = 6 term Pr[n_max >= 6] p'_1. First line of the sum: 2^-80.38 instead of
  2^-78.32. The total is unchanged at 2^-58.12.
* `l1-lab.md` sections 3, 7: "d_x^U >= 7 - n_Spec is GR, measured, not proved" is out of date. It is Theorem
  A (ii), (iii), proved outside (A), (B_x), (K_x) (n_Spec = k_pos).
* `l1-lab.md` 6.3: the "cheapest unverified configuration", a circuit {c(x), c(y1), c(y2), b(P)}, is
  excluded for all position sets by Theorem C, and {c, c, b, b} by Theorem C2. The first open circuits are
  those with three or more octets.
* `l1-match.md`: the gap "no proved upper bound on Pr[E_r]" and the CONDITIONAL figure 2^-80.3 (under E2)
  are replaced by Theorem L1. The figure 2^-80.4 survives only as the first line of the sum in section 9.
* `l1-alt.md`: no error; its Theorem L1 (2^-34.09) and Corollary 5.1 (2^-5.82) are superseded. Its remark
  that no route to general position was found is answered for up to two octets by Theorems C, C2, D.
* `row-condition.md` section 6 and `k0.md` section 7: "the present construction stops near 2^-51" was an
  artefact of the 992-pad reserve and of the missing positional theorem; it is superseded.
* Cut: the reviewer's estimate "about 2^-77.7 if r = 0 were proved" is quoted here as 2^-78.7 (with R3) and
  only as a statement of what an unproved lemma would give. The leads of `l1-match.md` section 7 (movable
  extra words, movable core, adaptive K1) and lead (b) of `l1-review.md` section 5 (a graded exception) are
  not proved and enter nothing.
* Not adopted: the phrase "unconditional in the positions" of `l1-match.md` for the 2^-15.1 bound; it is
  PROVED-MOD D_int, H-ind and inherited results (section 10.2).

---------------------------------------------------------------------------------------------------
## 13. Remaining gaps, in order of weight

1. **Mixed general position for three or more octets.** OPEN. A proof that r = 0 (the occupied octet vectors
   are independent modulo the opened level-1 vectors on K) outside an explicit low-region event would remove
   the terms rho >= 1 of Corollary 7.4 and give 2^-78.7. Theorems C, C2 are the cases of one and two octets;
   the flattening argument does not extend as it stands, because for three or more octets the 7-dimensional
   vectors w'_+(P) no longer confine the level-1 points.
2. **The matching tail.** After item 1 the bound would be p'_1 times alias events: 2^-80.4, dominated by "6
   opened positions in one alias octet and one dead word". The dead word is an artefact of reserving 662
   fixed pads. Unproved leads: movable extra words (about 2.5 bits per unit of t'), a reserve that adapts to
   pi, or a direct proof that a dead word does not cost rank. A profile with more pads would lower the
   dead-word probability (leading term C(#mixed words, r)(658/#allowed pads)^(16r) if the reserve stayed at
   662); that is an estimate only, since every count of this note (37, 14, 48, 61, 66, 107, 252, K) changes
   with the profile and nothing was re-derived for another one.
3. **H-ind, H-pos, D_int.** ASSUMED. For level 1, H-pos is new relative to level 0 and is used
   essentially: Q1 must be uniform given Q0 (Lemma 7.2). In the protocol Q1 is drawn after the level-1
   challenges from the same transcript. No lazy-sampling argument is written.
4. **Inherited results.** (K_x) rests on one proof and one review; Theorem R, Lemma L, Lemma 4.2, Theorem
   5.2 (second part), (A), Lemma 4.4, dim D1 <= 108 and the row table were not re-audited here.
5. **Review depth.** Theorems A-D, Lemmas 7.1-7.3, Theorem F', Proposition A' and the matching tail were
   each re-derived by one adversarial reviewer, who also repeated every exhaustive computation with separate
   field and basis code. The composition (section 9) was written by the reviewer and re-derived here; it has
   had no adversarial review. The degree 19,216 was not recounted.
6. **Models.** Field and basis code: `rank/pos.c` follows `k0/review/kr.c`; `review/gf.h` (with `exh.c`,
   `kp.c`) was written separately from the Rust source, and `consolidate/basics.py` separately again. So
   every exhaustive computation of sections 5-7 exists in two code lines, and the basic row facts in three.
   Full models: `rank/krx.c` and `review/krv.c` share the row builder of `kr.c`; `match/rs.c` uses the builder
   of `rk.c`; the lab uses that of `exc.c`. None was compared with the executing Rust prover. The proofs use
   only the defining properties of W_b (kernel V_b, W_b(2^b) = 1).
7. **Floating point.** The matching union bound is summed in float64 logarithms (leading terms confirmed
   in exact rationals); the position probabilities are exact rationals.
8. **Scope.** One profile, one data size. Class B only; the pair clause and A5 as a whole are open. On
   E_GP' u E_L1 nothing is proved about d_x^U, and E_GP' contains real reduced rows (section 4).
9. Not machine-checked.

---------------------------------------------------------------------------------------------------
## 14. Exact computations and files (`formal/experiments/models/l1/`)

| directory | content |
|---|---|
| `rank/` | `pos.c`: positional model (F_2 kernel, Theta shell structure, MDS minors, class triples, 2x2 minors, k_pos against n(x), measured r); `krx.c`: full model on U; `prob.py`: exact probabilities |
| `alt/` | `pos.c`, `rk2d.c`, `dp.py`, `dp2.py`, `prob.py`: `l1-alt.md` |
| `match/` | `mb2.py`, `mbcheck.py`: matching union bound, old and new reserve; `mc.c`: Monte Carlo of the mixer; `rs.c`: (a') and Theorem F' ranks; `joint.py` |
| `lab/` | `l1lab.c`, job lists, summaries, `gc/` (exhaustive general-position checks); one concatenated log per experiment |
| `review/` | `gf.h`, `exh.c`, `lab.c`, `kp.c`, `krv.c`, `mbr.py`, `prob_r.py`: the reviewer's independent recomputations |
| `consolidate/` | `l1numbers.py` (own exact-rational recomputation of sections 7, 9; total 2^-58.12), `basics.py` (own field code: tensor form of `basis.at`, (F4) on 8,096 points, aliases, shells 1..3, the relation of section 4), `mb_new_rerun.log` (re-run of `match/mb2.py`), `kp_rerun.log` (re-run of `review/kp.c` on new seeds: 750 sets, 2,514 rows checked against Theorems B + D, 0 violations), `krv_rerun.log` (re-run of `review/krv.c`: positions 8..13 with row 1 unopened give d_U = 1) |

The re-runs in `consolidate/` use the reviewer's binaries and are repetitions, not independent checks;
`l1numbers.py` and `basics.py` were written for this note.

---------------------------------------------------------------------------------------------------
## 15. Final audit (a further reader, who wrote none of the above)

Scope: this note, the edited `docs/zk-unsalted.md`, and `l1-review.md`. Files:
`formal/experiments/models/l1/audit/`. No Rust or Lean file was changed; nothing was committed.

**Re-derived line by line, no error found.**
* Section 2 against the code: `evaluate_rows` (`commitment.rs` l.204-219: `chunks_exact(lanes)` zipped with
  `basis.at`, so index = lanes * a + lane), `NovelBasis::new` / `scaled_at` (l.277-304: W_{i+1} = W_i (W_i + n_i),
  output index bit i <-> factor W_i), `Layout::visit` (`compact_mask.rs` l.47-78: start 2668, first block 2560,
  per final lane a draw without replacement among the 2032 pads with `i % 128 != lane`), `positions`
  (`mod.rs` l.715-721). The tensor form e0 (x) a(p) (x) b(p >> 3) was also checked numerically (`third.py`).
* Theorem A, all three parts, against `k0.md` section 1 (row table) and 4.3 (stage 1 and stage 2), which
  were read for this purpose; the count 24 + 37 = 61 slice vectors, 41 + 66 = 107 block slices and the
  degree 255 * 1003 of (B_x).
* Theorem B including the refinement; Theorems C, C2 (all cases; in (ii) the step "impossible as shown
  there" is valid because b(P_1) vanishes on the coordinates [32,64) when P_1 < 32); Theorem D; Lemmas 7.1,
  7.2, the inequality r <= r_0 + r_1, Corollary 7.4.
* Theorem F' (the theorem), the matching graph and its tail (minimal violator, bounds A and B, the constants
  658, 1,386, 77, the union over all K_mix), Theorem 5.2', and the composition of section 9 with its three
  uses of independence.
* A remark that the note does not state but that follows from Theorem C (second statement) and EXH-N:
  outside E_L1 no unopened row has c(x) in C_1 on K (a relation among <= 29 vectors c(y)|K lies in N and
  needs weight >= 13 on [16,32)). So outside E_GP' u E_L1 the case "c(x) in C_1" of Theorem P is empty and
  d_x^U = 0 occurs only through n(x) >= 7.

**One imprecision, no effect on the bound.** Section 8.3 defines t'_max(pi) as a maximum over admissible
K1, but which K1 are admissible depends on x, the positions and the challenges (through D1). What the
union bound controls, and what section 9 needs, is the maximum of t'(pi, K1) over ALL K_mix of at most 92
mixed blocks; that is a function of pi alone and dominates t'(pi, K1) for every admissible K1 (an
admissible K1 exists for every x because D1 has rank 16 on the pad blocks and dimension <= 108). Read
t'_max with that definition. The document was corrected accordingly.

**Recomputed.**
* `own.py` (written for this audit, exact rationals): Pr[n_max >= j], Pr[E_L1], Pr[L_0], the 6,630 profiles,
  the terms of Corollary 7.4 (2^-42.97), first line 2^-80.38, total 3.1992e-18 = 2^-58.117; without H-pos
  2^-15.145; hypothetical r = 0 figure 2^-78.71. All as stated.
* Matching tail: `review/mbr.py` and `match/mb2.py` re-run for r = 1..7, identical to the table.
* `consolidate/l1numbers.py` re-run: identical log.
* `review/exh.c` rebuilt and re-run: identical log (EXH-K, EXH-Theta, EXH-1, EXH-2, EXH-N, EXH-N5, the
  b-version of N).
* `third.py`, a third field and basis implementation (Python, written from the Rust source): (F4) on 300
  random points, aliases, EXH-K (rank 19, kernel as stated), Theta_1..Theta_5 by linear solve (0 violations
  on all 256 coordinates, 0 zero entries), all 246,016 2x2 minors of Theta_5 nonzero, all 1,820 minors of
  EXH-N nonzero. Not repeated in the third implementation: EXH-1, Theta_6 and its minors, EXH-N5, the
  b-version of N.
* `review/kp.c` on a new seed (424242), 7 families, 420 position sets: 948 rows checked against Theorems
  B + D, 0 violations; equality k_pos = min(7, n(x)) in all of them.
* `review/krv.c`, 4 new position sets, 12 probe rows, all 32,256 coordinates of U: d_nc = d_U and (K_x) rank
  13 in every probe; d_U = 1 for positions 32-35, 40-41 with rows 5, 6, 7 opened and x = 4 (n = 6); d_U = 2 for
  positions 16-18, 24-25 with row 3 opened and x = 2 (n = 5); d_U = 1 for positions 64-66, 80-81, 100 with
  rows 8-13, 15 opened and x = 14 (n = 6); d_U = 7 in the 9 other probes; rank eps = rank delta = 603 and
  rank(T'|Sigma*) = rank_U(T') in every case. These are repetitions with the reviewer's program on new
  inputs, not an independent model.
* `lake build` in `formal/`: completed successfully (no Lean file changed).

**Not verified by this audit.** Proposition A' beyond its structure (the memberships in B_0..B_3 and the
3 x 3 alternant were read, not re-derived; the arithmetic 2,220 + 16,996 = 19,216 was checked, the degrees
of the individual rows were not); everything listed as inherited in section 1, in particular (K_x),
Theorem R, Lemma L, Lemma 4.2 and the DEEP, pin and coefficient rows of `mod.rs` l.797-997 (taken from the
table of `k0.md`); H-ind, H-pos, D_int; the lab (`l1-lab.md`) and `l1-alt.md`; agreement of any model with
the executing prover; float64 summation of the matching tail beyond its leading terms.

**Status after the audit.** Unchanged: Theorem L1 is PROVED-MOD D_int, H-ind, H-pos and the inherited
results, with bound 3.2e-18 < 2^-58.1; without H-pos 2^-15.1. The composition has now been re-derived by
two readers after its author, neither of them in an adversarial review.

**Changes made to `docs/zk-unsalted.md` by this audit** (wording only; no number changed).
1. Section 1.1, "Not proved": "four notes, each re-derived by one adversarial reviewer" replaced by three
   proof notes and a lab, with the statement that the reviewer did not repeat the lab's 652 runs and that the
   combining step has had a final audit but no adversarial review.
2. Section 5.6, review status: the list of inherited results was incomplete (added: second part of Theorem
   RC1, Lemma 4.4 and the row table of `k0.md`, dim D1 <= 108); a record of this audit and of its limits added.
3. Theorem P1, concluding sentence: "outside these events" replaced by the explicit conditions ((b)'s
   conditions, not E_e1, position set outside E_GP u E_L1).
4. Theorem FT': the statement omitted that T must have exactly the type-0 rows of T_0 (so it does not apply
   to the lanes of a level-0 row) and that D1 must contain the block slices of the elements of D. Added.
5. Theorem L1, proof: "the largest deficiency over admissible K1 is a function of the pad selection alone"
   replaced by the maximum over all choices of at most 92 mixed blocks, and the independence of the pad
   selection from the positions named at the point of use.
6. Theorem L1: a sentence naming the inherited results the theorem uses.
7. Section 9, item 10: "none was rebuilt from that directory" is no longer true; replaced by what was
   rebuilt and re-run.
8. References: the level-1 notes added to the list of working notes.
