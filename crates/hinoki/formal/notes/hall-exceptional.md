# hall-exceptional: the exceptional-set theory of the unsalted-ZK row condition

Scope: which relations valid on the whole message space ("identities") exist among view rows and
unopened Merkle rows, as a function of the opened position sets Q0 (level-0 tree) and Q1 (level-1 tree)
and the layout; how they move the row ranks d_x; how likely each is for the Recovery stand-in
(37 distinct of 2^17 level-0 positions, 28 distinct of 2^16 level-1 positions).

Status words used below: PROVED (complete argument in this note), PROVED-MOD-X (complete given the
named hypothesis X), NUMERIC (checked by exact computation, not proved), GAP.

Everything was checked against a structure-faithful C model of the prover's linear map
(`/tmp/claude-0/s/819529963963/scratchpad/hall/exceptional/exc.c`, section 9). No repository file was modified.

---------------------------------------------------------------------------------------------------

## 0. Summary of what is new

1. One principle explains every known identity and predicts new ones: **tensor form + point geometry**.
   Every row functional is a tensor `lane-part (x) point-part`; the point parts of the two trees and of
   the final message live in the same 256-dimensional space C, and the novel basis makes low-index points
   collide in a nested family of small subspaces ("shells").
2. New identity families that were not on the known list (all confirmed in the model):
   - **Octet relation** (any position, not only low ones): for every level-0 octet {8P..8P+7} the final
     message fixes one linear combination of the 8 rows' e0-folds. 8 opened positions in one octet give
     one extra view identity; 7 opened give d = 15 for the 8th row.
   - **Shell identities** for level-1 rows 2..255 and level-0 positions 16..2047. Example: level-1 row 3
     opened plus n opened level-0 positions in [16,32) gives row 2 rank 7 - n, class S at n >= 7.
     Level-1 rows 2 and 3 both opened give d = 15 for all 16 level-0 rows 16..31.
3. The "reverse effect" (opened level-1 position 1 lowers level-0 rows 8..15 to d = 15) is the exact alias
   `b(1) = c(1)` read backwards: the opened level-1 row contains the e0-fold of every level-0 row in octet 1.
4. Classification (section 5): modulo a general-position hypothesis GC on fixed field constants (verified
   exhaustively for shells 0..3 and by sampling for 4..7) and a generic-row hypothesis GR (challenge rows
   add no row-specific relation; verified in all 19 forced configurations, 16 of them in both the pad space and
   the message space), the identities of section 4 are all of them.
5. Level-0 rows never fall below 15 by special-row identities (PROVED, section 3.3), so identity-driven
   class S occurs only for level-1 rows, and requires at least 7 opened level-0 positions inside one
   shell region. Every identity-driven d_x = 0 is class S (never B) by definition (section 6).
6. Exact Recovery probabilities (section 7): some row reduced 5.36e-3 (2^-7.54);
   **Pr[some unopened row is class S by identities] = 2.010e-24 = 2^-78.72** (exact for shells -1,0,1
   under GC; all higher shells add at most 2^-93.5).
7. Small-data transition values (level-1 d = 3, 6, then 7; and "all rows S" below) are explained by a
   nested capacity count (section 8), confirmed level by level in the model.

---------------------------------------------------------------------------------------------------

## 1. Setting and notation (Recovery stand-in; validated against the code)

Sources read: `src/pcs/beep/mod.rs` (Policy, prove_or_verify), `src/pcs/beep/compact_mask.rs`,
`src/pcs/commitment.rs` (Code, evaluate_rows, NovelBasis), `src/binary_field.rs`.

- N = 2^15 message words. Level 0: 16 lanes, lane polynomials with 2048 coefficients, 2^17 rows.
  Level 1 (after 4 folds): 8 lanes, 256 coefficients, 2^16 rows. Final message: 256 words (after 7 folds).
- Message index = (mu, lam, k): mu in [16) level-0 lane, lam in [8) level-1 lane, k in [256) block.
  Functionals on messages live in `F^16 (x) F^8 (x) F^256`; write A = F^16, B = F^8, C = F^256.
- The message space U (pads plus masked data) is supported on the block set K = pad blocks [0,16)
  union occupied blocks [kfb, 256). Recovery, A = 30100: K = [0,16) u [20,256), |K| = 252, Z = 4 zero
  final words. Functionals on U live in `A (x) B (x) C_K`, C_K = F^K (restriction of C).
- Novel basis: `X_i(alpha) = prod_{b in bits(i)} S_b(alpha)`, S_b the normalised subspace polynomial of
  span(1, x, ..., x^{b-1}). Define `W_b(p) := S_b(alpha_p)` for a row index p (alpha_p the p-th domain
  point). Facts (PROVED from the definition; re-checked numerically in `alias.py`):
  - (P1) W_b is F_2-linear in p, with kernel exactly {p < 2^b}, and W_b(2^b) = 1.
  - (P2) hence X_i(alpha_p) = 0 whenever p < 2^{msb(i)}, and W_b(p) depends only on p >> b.
- ML(xi) for xi in F^n denotes the vector of the 2^n multilinear monomials `(prod_{b in bits(k)} xi_b)_k`.
- e0 in A, e1 in B: equality tables of the fold challenges (x0..x3) and (x4..x6). Folding by 4 rounds
  contracts the A factor with e0; 3 more rounds contract B with e1.

Tensor forms of the "special" (position-indexed) functionals (read off `evaluate_rows` and the fold loop;
reproduced by the model, which matches the predicted pad rank 1126):

    level-0 row p, lane mu :  e_mu (x) a(p) (x) b(P),   P = p >> 3
          a(p) = ML(W_0(p), W_1(p), W_2(p)) in B,   b(P) = ML(W_3(8P), ..., W_10(8P)) in C
    level-1 row y, lane lam:  e0 (x) e_lam (x) c(y),    c(y) = ML(W_0(y), ..., W_7(y)) in C
    final word k           :  e0 (x) e1 (x) delta_k

Remaining ("generic") functionals depend on Fiat-Shamir challenges, not on positions: 2 binding rows,
level-0 DEEP sample pairs (6,6,5,5 per fold), level-1 DEEP pairs (5,5,5), 2 fold-coefficient rows per fold,
2 pins. Total view 1164 functionals; rank on pads 1126, on U 1127.

Filtration by folding depth: L_f = functionals that factor through the f-times folded message.
L_4 = e0 (x) B (x) C (the "m1 world"), L_7 = e0 (x) e1 (x) C = Fin (final words).
Everything in the view except opened level-0 rows, the binding rows, and the DEEP/coefficient rows of
folds 0..3 lies in L_4.

---------------------------------------------------------------------------------------------------

## 2. Two lemmas

**Lemma R (rank lemma). PROVED.** Let t_1..t_n in T, M_1..M_n subspaces of M. The kernel of
`(+) M_i -> M (x) T, (m_i) |-> sum m_i (x) t_i` is `(M (x) Rel) n prod M_i`, where
Rel = {rho in F^n : sum rho_i t_i = 0}. In particular if the t_i are independent the sum is direct, and
`v (x) t_1 in sum_{i>1} M_i (x) t_i + M' (x) T'` forces the obvious coordinate-wise conditions after
expanding in a basis that extends {t_i}.
Proof: expand each m_i in a basis of M; each coordinate gives a relation among the t_i. QED

**Lemma I (interpolation sets). PROVED.** (a) The 256 vectors c(y), y < 256, are a basis of C.
(b) For every octet P the 8 vectors a(8P+i), i < 8, are a basis of B.
(c) For p ranging over any set of at most 2048 distinct positions, the vectors
t(p) := a(p) (x) b(p>>3) in F^2048 are linearly independent.
Proof: t(p) = (X_i(alpha_p))_{i<2048} is the evaluation vector of a basis of polynomials of degree
< 2048 at the point alpha_p, so (c) is Vandermonde. (a) is the same with degree < 256. For (b):
W_b(8P+i) = W_b(8P) + W_b(i) by (P1), so the points are a translate of the points for P = 0, which are an
interpolation set by the degree-< 8 Vandermonde; translation acts invertibly on multilinear polynomials. QED

---------------------------------------------------------------------------------------------------

## 3. The special identity space

Let Spec(Q0,Q1) be the span in `A (x) B (x) C_K` of: all 16 lanes of opened level-0 rows, all 8 lanes of
opened level-1 rows, and all final words. (The view contains 7 lanes of each opened level-1 row plus the
final words; the 8th lane is then in the span, which is the known "omitted lane" identity, see 4.1.)

### 3.1 Reduction to B (x) C. PROVED.

`Spec n L_4 = e0 (x) T'`, with

    T' = sum_{P} U_P (x) b(P)  +  sum_{y in Q1} B (x) c(y)  +  e1 (x) C_K   (inside B (x) C_K),
    U_P = span{ a(p) : p in Q0, p >> 3 = P },   dim U_P = #(Q0 n octet P)   (Lemma I(b)).

Proof: an element of Spec is `sum_{p in Q0} v_p (x) t(p) + e0 (x) (...)`. Modulo `e0 (x) F^2048` the
classes `vbar_p (x) t(p)` are independent by Lemma I(c) and Lemma R, so membership in L_4 forces every
v_p in <e0>. QED

### 3.2 Row ranks relative to Spec + L_4-generic rows

- Level-1 unopened row x: `r_x = 8 - dim{ v in B : v (x) c(x) in T' }` (relative to Spec).
  Baseline: e1 (x) c(x) in T' always (since c(x) restricted to K lies in C_K), so r_x <= 7.
- Level-0 unopened row x (octet P): see 3.3; the only possible loss is the e0-combination, and it is lost
  iff `a(x) (x) b(P) in T'` (relative to Spec).

### 3.3 Level-0 rows never drop below 15 relative to Spec + all of L_4. PROVED.

Let x be an unopened level-0 position and suppose `v (x) t(x) in sum_{p in Q0} A (x) t(p) + L_4`.
Modulo e0 the classes are independent as in 3.1 (x is distinct from every p in Q0), so vbar = 0, i.e.
v in <e0>. Hence at most one dimension of the 16 lanes of row x lies in Spec + L_4, whatever Q0, Q1, K,
the challenges and the scales are. Note this bound already absorbs **every** view row that lies in L_4
(all level-1 material, final words, pins, DEEP and coefficient rows of folds 4..6). The only view rows
outside its scope are the 2 binding rows and the DEEP / fold-coefficient rows of folds 0..3
(54 functionals for Recovery); for those see hypothesis GR (section 5).

Consequence: an identity among special rows can never make a level-0 row class S. Class S by identities
is a level-1 phenomenon.

---------------------------------------------------------------------------------------------------

## 4. Point geometry: shells, aliases, and the identity families

### 4.1 Identities present for every (Q0, Q1)  (the "generic identities")

- Zero final words: delta_k restricted to U vanishes for k not in K (Z = 4 for Recovery).
- Omitted lane: for y in Q1, `e0 (x) e1 (x) c(y)` is in Fin, so the e1-combination of the 8 lanes of an
  opened level-1 row is a combination of final words: 28 identities.
- Last-fold DEEP pairs: each fold-6 sample pair has a combination lying in Fin: 5 identities.
- 28 + 5 + 4 = 37 = 1164 - 1127 (message space); one more pad-free combination (the claim relation)
  gives 1164 - 1126 = 38 on pads. Matches the model (baseline run: pad 1126, U 1127).

### 4.2 Lagrange formula and shells. PROVED.

For any point xi in F^8:

    ML(xi) = sum_{y < 256} Theta(xi, y) c(y),   Theta(xi, y) = prod_{b<8} (1 + xi_b + W_b(y)).

Proof: both sides are vectors of multilinear polynomials in xi. At xi = xi(y') := (W_b(y'))_b the product
is prod_b (1 + W_b(y + y')) by (P1); if y != y' the factor b = msb(y + y') is 1 + 1 = 0, and if y = y' the
product is 1. A vector of multilinear polynomials vanishing on the 256 points xi(y') is zero by
Lemma I(a). QED  (Also verified exactly for n = 5 in `theta.py`.)

Apply it to the level-0 octet points xi'(P) := (W_{b+3}(8P))_{b<8}:
`b(P) = sum_y Theta[P,y] c(y)`, `Theta[P,y] = prod_b (1 + W_b(y) + W_{b+3}(8P))`.

Shells. For c >= 0 let shell c consist of the level-1 rows y in [2^c, 2^{c+1}) and the level-0 octets
P in [2^c, 2^{c+1}) (positions [8*2^c, 16*2^c)); shell -1 is {y = 0, P = 0}.
By (P1), for y in shell c: W_c(y) = 1 and W_b(y) = 0 for b > c; identically for xi'(P), P in shell c
(8P in [2^{c+3}, 2^{c+4}), coordinate b <-> W_{b+3}). Consequently:

- c(y) for y in shell c spans E_c := {(v, v, 0, ..., 0) : v in F^{2^c}} (coordinates k < 2^{c+1}),
  dim E_c = 2^c, and C = E_{-1} (+) E_0 (+) ... (+) E_7 (1 + 1 + 2 + ... + 128 = 256).
- Theta[P, y] = 0 whenever P < 256 and y < 256 are in different shells (let c* be the larger of the two shell indices; the factor
  b = c* is 1 + 1 + 0 = 0 or 1 + 0 + 1 = 0); so b(P) in E_c for P in shell c. (Asserted in `theta.py`.)
- Within shell c, b(P) = sum_{y in shell} Theta_c[P,y] c(y) with the 2^c x 2^c matrix
  `Theta_c[P,y] = prod_{b<c} (1 + W_b(y) + W_{b+3}(8P))`.

Shells -1 and 0 are single points with Theta = 1: **exact aliases b(0) = c(0) = delta_0 and b(1) = c(1)**.
`alias.py` computes, for every truncation level j = 0..7, the F_2-kernel of
(y, P) |-> (W_b(y) + W_{b+3}(8P))_{b >= j}: its dimension is the structural 2j + 1 in every case, so there
are no other exact aliases and no accidental partial ones. (Single-coordinate check: the only
non-structural coincidence is W_0(278) = W_3(16) in coordinate 0 alone, which is the trivial fact
W_0 = identity; it creates no alias because the other coordinates differ.)

For rows y >= 256 and octets P >= 256 ("high points") no coordinate is forced; c(y), b(P) are points of C
with no structural relation.

### 4.3 Identity families (each PROVED as an identity; the rank consequences use 3.1-3.3)

Write n_P = #(Q0 n octet P) and e1 = sum_i eps_i(P) a(8P+i) (Lemma I(b); the eps_i(P) are products of
three affine functions of the challenges x4..x6, each nonzero outside a set of challenge probability
<= 3/2^128 per (P, i)).

**(O) Octet relation (new; every octet, low or high).** `e0 (x) e1 (x) b(P)` lies in Fin, and
`e0 (x) e1 (x) b(P) = sum_i eps_i(P) * [e0-fold of level-0 row 8P+i]`. So the final message fixes one
combination of the e0-folds of the 8 rows of each octet. This is the level-0 counterpart of the omitted
lane (which is the same statement for a level-1 row and its 8 lanes).
  - n_P = 8: one extra identity among view rows (view rank drops by 1).   [model C8: 1125 / 1126]
  - n_P = 7: the 8th row of the octet has d = 15.                           [model C7: row 8007 -> 15]

**(A) Alias shells c = -1, 0 (rows y0 in {0, 1}, octet P = y0, positions [0,8) and [8,16)).**
`e0 (x) a(p) (x) b(P) = e0 (x) a(p) (x) c(y0)`: the e0-fold of level-0 row p equals the a(p)-combination
of the 8 lanes of level-1 row y0.
  - y0 unopened: r_{y0} = 8 - dim(U_P + <e1>) = 7 - min(n_P, 7) (challenge-generic e1), i.e. each opened
    level-0 position below 16 removes one dimension from level-1 row 0 or 1; class S at n_P >= 7.
    [model C1: p0 = 5 -> row 0 at 6; C12: positions 0..6 -> row 0 at 0, level-0 row 7 at 15]
  - y0 opened: every unopened level-0 row of octet y0 has d = 15 (the "reverse effect"), and every
    opened level-0 position of that octet gives one extra view identity (the known cross-tree aliasing).
    [model C2: p1 = 1 -> rows 8..15 at 15; C3: p1 = 0 -> rows 0..7 at 15; C13: p0 = 3, p1 = 0 -> view rank -1]

**(S) Shell identities, c >= 1 (new).** In E_c the 2^c vectors c(y) are a basis and the 2^c vectors b(P)
are the columns of Theta_c. Any 2^c + 1 of these 2^{c+1} points are dependent. With J = Q1 n shell,
j = |J|, s = 2^c - j, Ebar = E_c / span{c(y) : y in J}:

    r_x = 8 - dim{ v : v (x) cbar(x) in sum_P U_P (x) bbar(P) + e1 (x) Ebar }.

  Shell 1 (rows 2, 3; octets 2, 3 = positions [16, 32)), using Theta_1 entries and 2x2 minor nonzero
  (checked) and general position of the a-vectors (GC2 below):
  - rows 2, 3 both opened: all unopened level-0 rows 16..31 have d = 15; each opened position in [16,32)
    gives one extra view identity.                                             [C6]
  - exactly one opened (say 3): r_2 = 7 - min(7, n_2 + n_3); class S at n_2 + n_3 >= 7; and at
    n_2 + n_3 >= 7 every unopened level-0 row in [16,32) has d = 15.
    [C4: p0 = 17, p1 = 2 -> row 3 at 6; C9: p0 = 17, 25 -> row 3 at 5; C17: p0 = 17..23, p1 = 3 -> row 2
     at 0 and level-0 rows 16, 24..31 at 15; C14: p0 = 9, p1 = 2 -> row 1 at 6 (alias), row 3 at 7]
  - none opened: r_2 = r_3 = 7 - max(0, m_2 + m_3 - 7) with m_P = min(n_P, 7); class S only at
    n_2, n_3 >= 7.  [batch2: p0 = 16..24 -> rows 2, 3 at 6 and view rank -1 from the full octet;
     C5: p0 = 17 alone -> nothing]
  Shell 2 (rows 4..7, positions [32, 64)):
    [C11: p0 = 33, p1 = 4, 5, 6 -> row 7 at 6; C18: p0 = 33, 41, p1 = 4, 5 -> nothing (4 points in a
     4-dim shell are independent); batch2: p0 = 32..38, 40..46, p1 = 4, 5 -> rows 6, 7 at 0 and 18
     level-0 rows at 15; with one position fewer, rows 6, 7 at 1]

All of (O), (A), (S) are the same statement: **`v (x) point` lies in T' because the point (or a
dependency among points) is shared between the level-0 octets, the level-1 rows and the final words.**
The known list is the c <= 0 part plus the trivial "Fin contains every point" part.

---------------------------------------------------------------------------------------------------

## 5. Classification

Hypotheses (statements about fixed field constants and about challenges):

- **GC (shell general position).** For c = 1..7 every square minor of Theta_c is nonzero, i.e. the
  matroid of the 2^{c+1} points of shell c is uniform of rank 2^c.
  Status: NUMERIC. c = 1 (5 minors), c = 2 (69), c = 3 (12869): exhaustive, none vanish.
  c = 4..7: 700 sampled minors of sizes 1..6 each, none vanish. (`theta.py`, `theta.log`)
- **GC2 (lane general position).** Inside a shell, the vectors a(p) of the opened positions that enter a
  given count are independent up to dimension 8 (used for dim(U_P + U_P') = min(8, n_P + n_P')).
  Status: NUMERIC for the octet pair (2,3) (shell 1, the only pair used in an exact probability):
  all 12869 minors of the 8x8 transition matrix between a(16..23) and a(24..31) are nonzero (`gc2.log`).
  Other octet pairs: not completed (the script was stopped), so GC2 beyond shell 1 is a hypothesis.
- **GC-high.** The restricted points c(y)|_K (y in Q1 u {x}, y >= 256) and b(P)|_K (P occupied, P >= 256)
  are linearly independent modulo the span of the occupied low shells, for the at most 28 + 37 + 1 points
  that occur. Status: GAP as a statement for all position sets (it concerns low-weight dependencies among
  evaluation vectors of fixed constants and cannot be proved by genericity); holds in every random run
  of the model. It fails only on a position set of tiny measure, if at all; but no bound on that measure
  is proved here.
- **GR (generic rows).** The challenge-dependent rows (binding, DEEP pairs, fold coefficients, pins) add
  nothing to `(view span) n (lanes of an unopened row)` beyond Spec, and create no further view identity,
  for all but a negligible set of challenges and scales, when |K| is large (Recovery).
  Status: partly proved. (i) For level-0 rows, all generic rows inside L_4 are already covered
  unconditionally by 3.3. (ii) "Big envelope" lemma (PROVED): if w(z) is a vector of N' linearly
  independent polynomials in z and dim S < N', then (V (x) w(z)) n S = 0 for all but finitely many z
  (at most deg * dim-many); this handles one challenge point against a fixed span when the count
  dim S < N' holds. (iii) The fold-coefficient rows are dense (D_0 w and J w of the running weights) and
  the composition over several challenges was only sketched; the dimension count has room for Recovery
  (dim(S n L_6) <= |K| + ~160 < 2|K| - 1) but a complete written proof is a GAP.
  NUMERIC: in all 19 forced configurations (16 on pads and on U, 3 on pads only) and the random baseline, the model's ranks (which include
  every generic row with random challenges and scales) equal the Spec-only predictions of section 4, in
  both the pad space and U.

**Theorem E1 (exact, unconditional part). PROVED.** For every (Q0, Q1, K, challenges):
(a) Spec n L_4 = e0 (x) T' (3.1); (b) relative to Spec + L_4 every unopened level-0 row keeps rank >= 15,
and relative to Spec it loses the one dimension iff a(x) (x) b(P) in T'; (c) relative to Spec an unopened
level-1 row x has rank 8 - dim{v : v (x) c(x) in T'} <= 7; (d) the identities (O), (A), and the
dependency statement of (S) hold as identities on the whole message space.

**Theorem E2 (classification). PROVED-MOD-(GC, GC2, GC-high, GR), challenge-generic e1.**
For Recovery-size K, a row has d_x^U below its maximum (16, resp. 7) if and only if one of:
  1. (O7) level-0 row whose octet has the 7 other positions opened;
  2. (A) shell c in {-1, 0}: level-1 row y0 unopened and n_{y0} >= 1; or level-0 row in octet y0 with
     y0 in Q1, or with n_{y0} >= 7;
  3. (S) shell c >= 1: a row of the shell (either tree) such that the shell is saturated:
     (number of opened level-1 rows of the shell) + (number of occupied octets of the shell) >= 2^c,
     with the exact rank given by the formula of 4.3.
And the view has an identity beyond the 37 generic ones iff: an octet is fully opened; or an alias row
y0 in Q1 with n_{y0} >= 1; or a shell c >= 1 whose opened points are dependent
(j + sum over occupied octets > 2^c in the tensor count of 4.3).
Proof of "only if" for a level-1 row x in shell c >= 1 under GC: if j + occ + 1 <= 2^c then
cbar(x) and the bbar(P) of occupied octets are independent in Ebar (uniform matroid); extend to a basis
and expand `v (x) cbar(x) = sum u_P (x) bbar(P) + e1 (x) w` coordinate-wise (Lemma R): v in <e1>. So
r_x = 7. For a high row x, GC-high gives independence of all points and the same argument. Level-0 rows:
3.3 plus the same expansion for a(x) (x) b(P). The shells do not interact because C is their direct sum
and K removes no coordinate needed by shells c <= 3 (for Recovery K contains [0,16); for c >= 4 the
restriction to K is still injective on each E_c, and cross-shell dependencies after restriction need the
points to meet the 4-dimensional kernel of restriction, excluded by GC-high). QED (mod hypotheses)

What E2 does **not** claim: that the pad-rank d_x equals the message-space rank (that is the Hall
question treated elsewhere), nor anything about the true D_int distribution of positions beyond
"distinct uniform positions".

---------------------------------------------------------------------------------------------------

## 6. Identity-driven degeneracies are class S, never class B. PROVED.

Class S: ker V subset ker R_x on U. Class B: pad-rank d_x = 0 but not S. If all lanes of row x lie in the
view span as functionals on U (which is what "identity" means throughout: T' and Spec are spans inside
`A (x) B (x) C_K`, the dual of the message space, not of the pad space), then R_x = Lambda V on U with
Lambda depending on (Q0, Q1, challenges) only: class S by definition. Class B needs a relation that
holds on pads but not on U; none of (O), (A), (S) is of that kind.
NUMERIC confirmation: in every configuration where the model reports pad-rank 0 for a row (C12, C17,
batch2 shell-2 case) the U-rank is 0 as well; more generally pad-space and U-space row ranks agreed in
all 16 x 2 runs.

Combined with 3.3: identity-driven class S is impossible for level-0 rows; for level-1 rows it needs
- row 0 or 1: >= 7 opened level-0 positions in its own octet ([0,8) resp. [8,16));
- row 2 or 3: >= 7 opened positions in [16,32) and the other row opened; or >= 7 in each octet;
- shell c >= 2 with j opened rows: for every set T of 2^c - j - 1 octets, at least 7 opened positions in
  the shell outside T (PROVED-MOD-GC: apply a functional on Ebar that is 1 on cbar(x) and kills the
  bbar(P), P in T); in particular at least ceil(7 * 2^c / (j + 1)) opened positions in the shell region.

---------------------------------------------------------------------------------------------------

## 7. Probabilities for Recovery (exact big-integer hypergeometrics, `prob.py`, `prob.log`)

Model: Q0 uniform among 37-subsets of [2^17], Q1 uniform among 28-subsets of [2^16], independent.
(The real distribution has queries drawn with replacement and deduplicated, and level-1 positions are a
Fiat-Shamir function of the transcript; these numbers are for the stated model.)

| event | probability |
|---|---|
| T1: some opened level-0 position < 16 (level-1 row 0/1 reduced or alias identity) | 4.507e-3 = 2^-7.79 |
| T2: level-1 row 0 or 1 opened (8 level-0 rows at 15) | 8.543e-4 = 2^-10.19 |
| some level-1 row among 0..3 reduced | 4.509e-3 = 2^-7.79 |
| level-1 row 2 or 3 reduced (shell 1) | 3.85e-6 = 2^-17.99 |
| extra view identity in shells -1, 0, 1 (alias type) | 1.93e-6 = 2^-18.98 |
| some row of either tree reduced, shells <= 1 | 5.362e-3 = 2^-7.54 |
| rows 2, 3 both opened (16 level-0 rows at 15) | 2^-22.44 |
| any reduction in shells 2..7 (needs saturation) | <= 2^-31.19 (shell 2), 2^-61.1 (3), 2^-122 (4), ... |
| some octet with >= 7 opened (O7: a level-0 row at 15) | 2^-66.41 |
| some octet fully opened (extra view identity) | 2^-81.50 |
| class S, row 0: >= 7 of Q0 in [0,8) | 6.243e-25 = 2^-80.41 |
| class S, row 1 | 6.243e-25 = 2^-80.41 |
| class S, row 2 or 3 | 7.616e-25 = 2^-80.12 |
| **some unopened row class S (shells <= 1)** | **2.0102e-24 = 2^-78.72** |
| class S in shells 2..7 (bound under GC) | <= 2^-93.47 (shell 2), 2^-126.6, 2^-174, ... |
| **Pr[some unopened row is class S by identities]** | **in [2.0102e-24, 2.0103e-24] = 2^-78.72** |

Consistency with earlier estimates: 2^-80.4 per alias row (red team), and the new shell-1 term is as large
as both alias rows together (the count is "7 of 37 in 16 slots" (2^-69.93) times "one specific row of two
opened" (2 * 28/65536)).

Conditional statements used: "some row reduced" is exact under GC/GC2 for shells <= 1 (GC verified
exhaustively there); the shell >= 2 rows are upper bounds; high-point contributions are zero under GC-high.

---------------------------------------------------------------------------------------------------

## 8. Small-data transition values (level-1 d = 3, 6, 7; "all S")

Let B = number of occupied blocks, |K| = 16 + B. Use the filtration
L_4 > L_5 > L_6 > L_7 = Fin, with dim(L_f / Fin) on U equal to 7|K|, 3|K|, |K| for f = 4, 5, 6.
Count view functionals native to each level modulo the next (Recovery policy at this data size, 37/28
queries): n_6 = 28 + 5 + 5 + 2 = 40 (two fold-6-level lane combinations of each opened level-1 row,
DEEP pairs, coefficient rows), n_5 = 56 + 5 + 5 + 2 = 68, n_4 = 112 + 37 + 2 + 5 + 5 + 2 = 163.

**Capacity formula.** r_6 = min(n_6, |K|), r_5 = min(n_5 + r_6, 3|K|), r_4 = min(n_4 + r_5, 7|K|);
free dimension of the 4-times-folded message given the view = 7|K| - r_4.
Status: the inequality "rank <= formula" is PROVED (rank of a filtered space is at most the capped sums);
equality is NUMERIC (it is a genericity statement for a laminar family; the natural proof is the Hall /
transversal theorem of beta-research restricted to this chain, not redone here).

| B | |K| | r_6 | r_5 | r_4 | free m^(4) | consequence | observed |
|---|---|---|---|---|---|---|---|
| 21 | 37 | 37 | 105 | 259 = 7K | 0 | all level-1 rows S; every level-0 row loses its e0-fold: d = 15 | level-1 r0, level-0 r15 (model, A = 2688) |
| 22 | 38 | 38 | 106 | 266 = 7K | 0 | all S | README |
| 23 | 39 | 39 | 107 | 270 | 3 | level-1 row has at most 3 free dims: d = 3 | r3; m^(4): 3, m^(6): 0 |
| 24 | 40 | 40 | 108 | 271 | 9 | L_6 fully determined, so 2 of the 8 lane combinations of each row are fixed: d = 8 - 2 = 6 | r6; m^(4): 9, m^(5): 9, m^(6): 0 |
| 25 | 41 | 40 | 108 | 271 | 16 | L_6 has 1 free dim; only the Fin combination is fixed: d = 7 | r7; m^(4): 16, m^(5): 15, m^(6): 1 |

(The "observed" free dimensions come from the model's added diagnostic "rank of folded kernel messages":
free m^(5) = 3*41 - 108 = 15 and free m^(6) = 41 - 40 = 1 at B = 25 match exactly.)

So the values are: d = 3 is the total remaining freedom (3 < 7); d = 6 is "the 6-times-folded message is
completely determined by the view" (L_6 saturated: n_6 = 40 = |K| exactly at B = 24), which costs every
level-1 row the two-dimensional space `(e-prefix (x) F^2) (x) c(y)` instead of the one-dimensional Fin
combination; d = 7 as soon as |K| > n_6.

Default slack (39/30 queries): n_6 = 42, n_5 = 72, n_4 = 173 gives all S for B <= 24, free = 1 at B = 25
(d = 1), L_6 saturated at B = 26 (|K| = 42 = n_6, d = 6), d = 7 from B = 27. Matches the README data
(d = 1, 6, 7 at B = 25, 26, 27).

Profile `4-7~12-11` (56/32 queries; observed all S for B <= 29, d = 4 at B = 30, d = 7 at B = 31): GAP,
not checked; its per-fold sample counts were not extracted. The same mechanism predicts "d = total free"
followed by "d = 7"; a d = 6 step appears only if some B has n_6 = |K| exactly.

In these small-data regimes the degeneracy is a capacity (Hall) effect, not a position identity: it is
the same for every position set, and all-S there is class S by section 6 only if the relation holds on U;
the model reports identical ranks on pads and on U for B = 21, 23, 24, 25 (so no class B there).

---------------------------------------------------------------------------------------------------

## 9. Numerical validation log

Model `exc.c`: GF(2^128) with clmul, novel basis, mixer scales, every view functional in native form,
additive-FFT port of `evaluate_coset`; computes the view rank on 2048 pads or on random messages in U,
and the rank of **every** unopened row of both trees over kernel samples. Self-test: all view functionals
vanish on kernel messages; opened rows vanish on the kernel.

Baseline (random high positions, A = 30100): pad rank 1126, U rank 1127; all level-0 rows 16, all
level-1 rows 7.

Forced configurations (each on pads and on U; ranks identical in both spaces; view rank 1126 / 1127
unless stated). All predictions were written down before the run.

| id | opened | prediction | result |
|---|---|---|---|
| C1 | p0 = 5 | level-1 row 0 -> 6 | pass |
| C2 | p1 = 1 | level-0 rows 8..15 -> 15 | pass |
| C3 | p1 = 0 | level-0 rows 0..7 -> 15 | pass |
| C4 | p0 = 17, p1 = 2 | level-1 row 3 -> 6 | pass |
| C5 | p0 = 17 | nothing | pass |
| C6 | p1 = 2, 3 | level-0 rows 16..31 -> 15 | pass |
| C7 | p0 = 8000..8006 | level-0 row 8007 -> 15 | pass |
| C8 | p0 = 8000..8007 | view rank -1, no row drop | pass (1125 / 1126) |
| C9 | p0 = 17, 25; p1 = 2 | row 3 -> 5 | pass |
| C10 | p1 = 2 | nothing | pass |
| C11 | p0 = 33; p1 = 4, 5, 6 | row 7 -> 6 | pass |
| C12 | p0 = 0..6 | level-1 row 0 -> 0, level-0 row 7 -> 15 | pass |
| C13 | p0 = 3, p1 = 0 | view rank -1; level-0 rows 0..7 except 3 -> 15 | pass (1125 / 1126) |
| C14 | p0 = 9, p1 = 2 | row 1 -> 6, row 3 stays 7 | pass |
| C17 | p0 = 17..23, p1 = 3 | row 2 -> 0; level-0 16, 24..31 -> 15 | pass |
| C18 | p0 = 33, 41; p1 = 4, 5 | nothing | pass |
| B2a | p0 = 16..24 | rows 2, 3 -> 6; view rank -1 | pass (pad space only) |
| B2b | p0 = 32..38, 40..46; p1 = 4, 5 | rows 6, 7 -> 0; level-0 39, 47, 48..63 -> 15 | pass (pad only) |
| B2c | p0 = 32..38, 40..45; p1 = 4, 5 | rows 6, 7 -> 1; level-0 39 -> 15 | pass (pad only) |

(B2b/B2c were predicted from the tensor formula: v (x) c(6) in the span iff v in (U_4 + e1) n (U_5 + e1).)

Other scripts: `gf.py` (field, W table), `alias.py` (P1 triangularity, alias kernels), `theta.py`
(Lagrange formula, shell block structure, minors), `gc2.py` (lane general position), `prob.py`
(probabilities), logs `batch1.log`, `batch2.log`, `theta.log`, `gc2.log`, `prob.log`.

---------------------------------------------------------------------------------------------------

## 10. Gaps (explicit)

1. GC for shells 4..7 is only sampled; GC-high is unproved for all position sets and no bound on the
   measure of its failure set is given. Therefore the classification E2 and the "exactly" in the
   probability table are conditional. Unconditional: Theorem E1 (the identities exist; the rank formulas
   relative to Spec). The value 2^-78.72 is a lower bound on Pr[some row is identity-class-S] needing only
   the exhaustively verified shell-1 facts (GC for c = 1, GC2 for octets 2, 3) and challenge-generic e1,
   because a row whose lanes lie in Spec is class S whatever the generic rows do; it is an upper bound
   only under GC (shells >= 2), GC-high and GR.
2. GR (generic rows contribute nothing row-specific) is proved only in pieces: unconditional for level-0
   rows against every L_4 view row; the single-challenge envelope lemma; the composition for
   fold-coefficient rows and for the 54 non-L_4 generic rows is a sketch plus numerics.
3. E2 is about ranks on the message space U. Equality of pad-rank and U-rank for non-identity rows
   (absence of class B) is the Hall statement of beta-research and is not proved here.
4. The capacity formula of section 8 is proved as an upper bound only; equality is matched numerically
   for the two Recovery slack settings; the `4-7~12-11` profile was not checked.
5. Probabilities assume uniform distinct positions, independent between trees.
6. Challenge-generic e1: the statements "7 - min(n, 7)" etc. exclude challenge sets of probability
   O(2^-125) (a challenge coordinate hitting one of at most 3 * 8 * (number of relevant octets) values).
