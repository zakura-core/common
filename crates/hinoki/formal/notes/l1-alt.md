# l1-alt: level-1 rows, proof attempt B (independent of attempt A; attempt A's notes were not read)

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only; the level-1 tree (8 lanes,
2^16 rows, 28 opened). Goal: an explicit proved bound on Pr[some unopened level-1 row is class B].
Notation: `row-condition.md` sections 2, 4, 5, 6 and `k0.md` section 1. Read for this note: `row-condition.md`,
`k0.md`, `hall-exceptional.md`, `hall-review-algebra.md`, `hall-specialize.md` (Theorem F), the models
`k0/review/kr.c`, `consolidate/rk2.c`, `consolidate/matchbound.py`, and the code lines cited below.
Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/l1/alt/`. No Rust, Lean, doc or repo file was changed.

Status words: PROVED (complete argument here), PROVED-MOD (complete except for named hypotheses),
INHERITED (taken from the cited note, not re-audited), MEASURED (exact GF(2^128) computation, finitely many
cases), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

| statement | status | number |
|---|---|---|
| Thm D: for EVERY position set, outside challenge events, every unopened level-1 row has d_x^U = 0 (class S) or d_x^U >= 7 - n_{P*} - n_Bad | PROVED-MOD (K_x), H-ind; inherited row table | challenge events <= 2^-90.5 over all rows |
| Lemma P: the counts entering Thm D are dominated by explicit binomial-type laws for uniform positions | PROVED-MOD H-pos | 4 resp. 41 "root" positions per step |
| **Thm L1: Pr[some unopened level-1 row is class B]** | **PROVED-MOD D_int, H-ind, H-pos, and the inherited results listed in section 7** | **<= 5.47e-11 = 2^-34.09** |
| same, without any assumption on the distribution of the positions (Cor. 5.1) | PROVED-MOD D_int, H-ind, inherited | <= 1.77e-2 = 2^-5.82 |
| a position set family of probability about 2^-52.6 has a level-1 row with 1 <= d_x^U <= 2, not class S | upper bound d <= 7 - n PROVED; lower bound by Thm D; conditioning on the family not treated rigorously; MEASURED on two explicit sets | section 8 |
| what the method could give with exact knowledge of d_x^U | estimate, not a bound | about 2^-53 |

What is NOT proved: anything below 2^-34; the positional general-position hypotheses GC, GC2, GC-high of
`hall-exceptional.md` (they are not used here, and I found no way to prove them); that a dead word ever costs
rank (section 9: measured that it does not); H-ind, H-pos, D_int themselves.

The number 2^-34.09 is an artefact of two crude steps, not of a real phenomenon: (i) the number of opened
points that are "accidentally dependent" is bounded by root counting (a polynomial of degree <= s + 4 has at
most 4, resp. 41, unexplained roots), giving per-step probabilities 2^-12 and 2^-10.6 where the truth is
presumably about 2^-100; (ii) the loss n_{P*} is bounded by the largest octet occupancy of the whole
transcript, because the octet that an exceptional row aliases is not known. In 400 random position sets,
searched exhaustively over all 2^16 rows each, there was no accidental dependency at all (section 10).

---------------------------------------------------------------------------------------------------
## 1. Hypotheses (all of them)

* **D_int** (`row-condition.md` section 2): the pad selection pi, the scales, and (positions, challenges, q)
  are mutually independent; pi has the mixer's law (modulo-bias factor <= 1 + 2^-38).
* **H-ind** (`k0.md` section 2): conditionally on (Q0, Q1) the header points, DEEP points, level-1 pin points,
  fold challenges and batching scalars are independent and uniform (x_0 uniform on F \ {0}).
* **H-pos**: Q0 is a uniform random 37-subset of [2^17], Q1 a uniform random 28-subset of [2^16], and Q0, Q1
  are independent. (`positions`, `mod.rs` l.715-721, inserts oracle outputs into a `BTreeSet` until the count
  is reached, so each set is uniform for an ideal oracle; the independence of the two sets and of the
  challenges is the idealised Fiat-Shamir assumption.) Used only in Lemma P / Theorem L1.
* **Inherited, not re-audited here**: the row table of `k0.md` section 1 (audited there against the source);
  (K0) and (K_x) (`k0.md` Theorem K0 and Corollary 5.1; (K_x) has one proof); condition (A) of `k0.md` 4.3-4.4;
  Theorem F (`hall-specialize.md`), Lemma L, Theorem R, Lemma 4.2, Theorem 5.2 and the matching lemma with its
  table (`row-condition.md` sections 3-6).

---------------------------------------------------------------------------------------------------
## 2. Positional objects (from the code)

K := K_U = [0,16) u [20,256) (252 blocks; `compact_mask.rs` l.47-50: mixing starts at the block boundary
below `start`, here block 20). All block-slice vectors below are restricted to K.

Novel basis (`commitment.rs` l.271-304): with `value_0 = point`, `value_{i+1} = value_i (value_i + nrm_i)`,
X_k(point) = prod over set bits i of k of value_i / nrm_i. Write Shat_i(alpha) for value_i; it is the monic
F_2-linearised polynomial with kernel W_i = span(1, x, .., x^(i-1)), of degree 2^i.

* c(y) := (X_k(alpha_y))_{k in K}, alpha_y = from_bits(y): the block slice of the lanes of level-1 row y
  (`evaluate_rows`, `commitment.rs` l.204-219, with `basis.at(8, from_bits(y))`). For g in F^K put
  g(beta) := sum_k g_k X_k(beta); then <g, c(y)> = g(alpha_y), and g(beta) is a nonzero polynomial of degree
  max{k : g_k != 0} when g != 0 (deg X_k = k).
* For an opened level-0 position p (octet P = p >> 3): ev_p(a) = X_a(alpha_p), and for a = 8k + l',
  X_a = X_{l'} X_{8k} (disjoint bits), so ev_p = a(p) (x) b(P) with a(p) = (X_{l'}(alpha_p))_{l'<8} in F^8 and
  b(P) := (X_{8k}(alpha_{8P}))_{k in K}; b depends on the octet only because Shat_i(alpha_p) = Shat_i(alpha_{8P})
  for i >= 3 (F_2-linearity, kernel W_i containing alpha_0..alpha_7).
* Twist. For i >= 3, Shat_i is obtained from u = Shat_3(alpha) by iterating u -> u (u + nrm_j), j = 3..i-1,
  so Shat_{b+3}(alpha) is a polynomial of degree 2^b in u, and X_{8k}(alpha) = X'_k(Shat_3(alpha)) with X'_k a
  polynomial of degree exactly k. Put gamma_P := Shat_3(alpha_{8P}); P -> gamma_P is injective (kernel of Shat_3
  is W_3 = {alpha_0..alpha_7}). For g in F^K put (tau g)(gamma) := sum_k g_k X'_k(gamma): a nonzero polynomial
  of degree max{k : g_k != 0} when g != 0, and <g, b(P)> = (tau g)(gamma_P).
  (This is the "incompatible bases" problem: tau is linear and degree preserving but not multiplicative, so
  c-points and b-points cannot be put into one Vandermonde system. Nothing below needs more than the degrees.)

Exact aliases: exhaustive check of all 2^14 octets against all 2^16 rows (`alias_exh.py`, `alias_exh.log`):
the only pairs with gamma_P/nrm_3 in the level-1 domain are (P,y) = (0,0), (1,1), (2,278), (3,279), and
b(P) = c(y) on K holds exactly for (0,0) and (1,1). (Agrees with `hall-exceptional.md` 4.2.)

For a transcript let P_1, .., P_m be the distinct occupied octets of Q0 in some fixed order, n_P the number
of opened positions in octet P, C := span{c(y) : y in Q1}, B_j := span{b(P_1), .., b(P_j)}, B := B_m,
S_pos := C + B (dimension <= 65), U_P := span{a(p) : p in Q0, p >> 3 = P} (dimension <= n_P).

**Definition (Bad octets).** P_j is Bad if b(P_j) is in C + B_{j-1}, Good otherwise. n_Bad := sum of n_P over
Bad octets. Fix G_c in Q1 with {c(y) : y in G_c} a basis of C. Then
B_G := {c(y) : y in G_c} u {b(P) : P Good} is a basis of S_pos, and every b(P), P Bad, lies in its span.

---------------------------------------------------------------------------------------------------
## 3. Theorem D (description of d_x^U for every position set)

Let x be an unopened level-1 row. V_x := {v in F^8 : e0 (x) v (x) c(x) is in span(T_0) on F^U}; the 8 lanes of
x are independent on U (c(x)_0 = 1), so d_x^U = 8 - dim V_x.

**Challenge condition CH_x.** The 41 challenge block slices s_i (header X_{8k}(z^16) x2, fold 0 X_{8k}(z^8) x6,
fold 1 X_{32k}(z) x6, fold 2 X_{16k}(z) x5, fold 3 X_{8k}(z) x5, level-1 pins X_{8k}(z) x2, folds 4/5/6
X_{4k}(z), X_{2k}(z), X_k(z) x5 each; `k0.md` 4.3, stage-2 table), restricted to K, are linearly independent
modulo S_pos + F c(x).

**Theorem D (PROVED-MOD).** Fix any (Q0, Q1) and any unopened level-1 row x. Assume (K_x), condition (A) of
`k0.md` 4.3 (the 61 slice vectors are independent on the words a < 61) and CH_x. Then exactly one of:

* (A) c(x) is not in S_pos. Then V_x = F e1 and d_x^U = 7.
* (B0) c(x) is in C. Then V_x = F^8, d_x^U = 0, and x is class S.
* (B1) c(x) is in S_pos but not in C. Write c(x) = sum_{y in G_c} alpha_y c(y) + sum_{P Good} beta_P b(P)
  (unique); some beta_P != 0, and for every Good P* with beta_{P*} != 0

      V_x is contained in F e1 + U_{P*} + sum_{P Bad} U_P,   so   d_x^U >= 7 - n_{P*} - n_Bad.

(All memberships are of vectors restricted to K.) In particular d_x^U is 0 or at least 7 - n_max - n_Bad,
n_max the largest octet occupancy.

Proof.
Step 0 (coefficient rows). By (K_x) the coefficient rows have rank 13 modulo nc + lanes(x), and the claim
relation (`k0.md` (3.2)) is a relation of the coefficient rows modulo nc alone. So if a lane combination equals
n + c with n in span(nc), c in span(coef), then c is a multiple of that relation modulo nc, i.e. c is in
span(nc) (this is the argument of `row-condition.md` Theorem 5.2). Hence V_x = {v : e0 (x) v (x) c(x) in
span_U(nc)}.

Step 1 (lanes l). Let e0 (x) v (x) c(x) = nu on U, nu in span(nc). By the row table of `k0.md` section 1, on
[16] x A_U,  nu = sum_p lam_p (x) ev_p + sum_i lam_i (x) v_i + e0 (x) G, with lam_p, lam_i in F^16, v_i the 24
challenge slice vectors and G the sum of the nc rows that are functionals of m_4. By (A) the 61 vectors ev_p,
v_i are independent on A_U; extend them to a basis of F^(A_U) and expand G + v (x) c(x). Comparing
coefficients (e0 != 0): lam_p = t_p e0, lam_i = t_i e0 with scalars t_p, t_i, and
G + v (x) c(x) = sum_p t_p ev_p + sum_i t_i v_i on A_U.

Step 2 (lanes l'). A_U = [8] x K. Every v_i is (a vector of F^8) (x) (one of the 41 slices s_i); every nc row
on m_4 is (a vector of F^8) (x) (s_i or c(y), y in Q1), or e1 (x) delta_k (final words, `mod.rs` l.900-901).
So, on [8] x K,

    (*)   v (x) c(x) = sum_{y in Q1} u_y (x) c(y) + sum_{p in Q0} t_p a(p) (x) b(P_p) + sum_i w_i (x) s_i + e1 (x) h,

with u_y, w_i in F^8 and h in F^K unrestricted. (Only this necessary condition is used.)

Case (A). By CH_x, B_G u {c(x)} u {s_i} is independent, so there is phi in (F^K)* with phi(c(x)) = 1 and
phi = 0 on B_G and on all s_i. phi vanishes on S_pos, hence on every c(y) and every b(P). Applying id (x) phi to
(*): v = phi(h) e1. Conversely e1 is in V_x (e0 (x) e1 (x) c(x) is a combination of final words). So V_x = F e1.

Case (B0). v (x) c(x) = sum_y alpha_y v (x) c(y) is a combination of lanes of opened level-1 rows on U, for
every v. Class S: `row-condition.md` Theorem 5.2 (or directly: the lanes of x are combinations of view rows on
U with coefficients depending on positions only).

Case (B1). Not all beta vanish, since c(x) is not in C. Fix P* Good with beta_{P*} != 0. By CH_x (here
S_pos + F c(x) = S_pos) there is phi with phi(b(P*)) = 1, phi = 0 on the other elements of B_G and on all s_i.
Then phi(c(x)) = beta_{P*}, phi(c(y)) = 0 for all y in Q1, phi(b(P)) = 0 for Good P != P*, and
phi(b(P)) =: mu_P for Bad P. Applying id (x) phi to (*):

    beta_{P*} v = sum_{p in octet P*} t_p a(p) + sum_{P Bad} mu_P sum_{p in octet P} t_p a(p) + phi(h) e1.   QED

Remarks.
1. Theorem D holds for every position set; Bad is defined by linear algebra over fixed constants and no
   general-position hypothesis (GC, GC2, GC-high, GR) is used. Its content is: the only octets that can cost
   an exceptional row dimension are one octet P* of its own expansion and the Bad octets.
2. Tightness (MEASURED, `rk2_checks.log`, `pos` runs of section 10, and the logs of `hall-exceptional.md`):
   positions 0-4 opened, x = 0: bound 2, d = 2. Positions 0-5: bound 1, d = 1. Positions 8, 9 and level-1 row 0
   opened, x = 1: bound 5, d = 5. Positions 17, 25 and row 2 opened, x = 3: octet 3 is Bad, bound 7 - 1 - 1 = 5,
   d = 5. Positions 32-38, 40-45 and rows 4, 5 opened, x = 6: c(6) = comb(c4, c5, b4, b5), bound 7 - 6 = 1, d = 1.
   Rows 0-27 opened, x = 28: case (B0), d = 0 (c(28) lies in span(c(0..3), c(16..27)) on K because the blocks
   16..19 are missing; a class-S family not on the list of `hall-exceptional.md`; probability below 2^-150).
3. Pr[CH_x fails]: for fixed (Q0, Q1, x), add the 41 slices one at a time to S_pos + F c(x) with Lemma 4.4 of
   `k0.md` (entries X_{2^c k}(z^e), k in K, have pairwise distinct degrees; the span so far has dimension
   <= 66 + 40 < 252). Some minor is a nonzero polynomial of degree <= 255 (2*128 + 6*64 + 6*32 + 5*16 + 7*8 +
   5*4 + 5*2 + 5) = 255 * 1003 = 255,765. Under H-ind, Pr <= 255,765 / 2^128 per row and <= 2^-94.0 over the
   2^16 rows. (A): <= 7,140 / 2^128 (`k0.md` 4.4), independent of x. (K_x) for all x: < 2^-90.6 (`k0.md` Cor. 5.1).

---------------------------------------------------------------------------------------------------
## 4. Lemma P (the counts, for uniform positions)

Expose Q0 as p_1, .., p_37 and Q1 as y_1, .., y_28 in uniformly random orders (sampling without replacement);
order the octets by first appearance. Define
* a_b := #{j : b(P_j) in B_{j-1}} (octets dependent on earlier octets alone),
* c := 37 - m (positions that fall into an already occupied octet),
* m_c := #{i : c(y_i) in span(c(y_1..y_{i-1})) + B}.

**Lemma P1 (counting identity; PROVED).** #Bad <= a_b + m_c, and for every Good P*:
n_{P*} + n_Bad <= 1 + a_b + m_c + c.
Proof. dim B = m - a_b; dim(C + B) = dim B + 28 - m_c (adding the c(y_i) to B one at a time);
#Good = dim(C + B) - dim C. So #Bad = m - dim(C+B) + dim C = a_b + m_c - (28 - dim C) <= a_b + m_c.
P* and the Bad octets are distinct octets, and the positions beyond the first in each of them number at most
c. QED

**Lemma P2 (root counts; PROVED-MOD H-pos).**
(i) Given p_1..p_{j-1}, the probability that p_j opens a new octet P with b(P) in B_prev is <= 32 / M_j,
    M_j = 2^17 - (j-1). (ii) Given p_1..p_{j-1}, the probability that p_j falls into an occupied octet is
    <= 7 (j-1) / M_j. (iii) Given Q0 and y_1..y_{i-1}, the probability that c(y_i) is in
    span(c(y_1..y_{i-1})) + B is <= 41 / (2^16 - 27).
Proof. (i) Let r be the number of occupied octets and s = dim B_prev <= r. There is g != 0 in F^K supported
on the first s + 1 elements of K and orthogonal to B_prev; deg(tau g) <= s + 4 (K omits 16..19). tau g
vanishes at the r distinct points gamma_P of the occupied octets and at gamma_P of every new octet with
b(P) in B_prev. So there are at most s + 4 - r <= 4 such new octets, 32 positions. (ii) at most 7 free
positions in each of at most j - 1 octets. (iii) Let S = span(c(y_<i)) + B, s = dim S <= (i-1) + dim B. Take
g != 0 supported on the first s + 1 elements of K, orthogonal to S: g(beta) has degree <= s + 4, vanishes at
the i - 1 distinct points alpha_{y_1..y_{i-1}} and at alpha_y for every y with c(y) in S. So at most
s + 4 - (i-1) <= dim B + 4 <= 41 further rows. QED

Consequently (a_b + c) is stochastically dominated by a sum of independent Bernoulli variables with
parameters (32 + 7(j-1))/M_j, j = 1..37, and, conditionally on Q0, m_c by Binomial(28, 41/65509); for any
nondecreasing f, E f(a_b + c + m_c) is at most its value under the product of the two dominating laws.
Tails (`dp2.log`): Pr[a_b + c + m_c >= k] <= 2^-4.05, 2^-9.10, 2^-14.76, 2^-20.86, 2^-27.31, 2^-34.05 for k = 1..6.

Why not better: (i)-(iii) bound "accidental" dependencies by the degree of one test polynomial. A sharper
bound needs the common zero set of the whole annihilator, i.e. the general-position statements that are out
of reach. The octet-collision term (ii) is real (2^-4.84) but is charged to every exceptional row although it
matters only for the octet P* of that row.

---------------------------------------------------------------------------------------------------
## 5. From d_x^U to class B

INHERITED (`row-condition.md` Theorem 5.2 first part, with `k0.md` (K0)): under (N), nonzero batching scalars
(Lemma 4.2), (A) (which is E_D's complement when x is a level-1 row: D has the 61 slice vectors of the view),
kappa_0 = 0,
for every admissible K1 for T' = T_0 + lanes(x) (16 pad blocks + at most 92 mixed blocks, D1' injective on K1):
d_x^gen >= d_x^U - t(pi, K1); and x is class S if d_x^U = 0 and (K_x). So x is neither gen-H nor class S only if
t(pi, K1) >= max(1, d_x^U) for the K1 used.

Two choices of K1:
* non-exceptional rows (case (A), d = 7): any admissible K1(x); tail tau_all(t) := Pr[deficiency >= t for some
  admissible K1] (`row-condition.md` section 6): tau_all(1) = 1.7634e-2, tau_all(7) = 1.0379e-16.
* exceptional rows (cases (B0), (B1): c(x) in S_pos): D1'(x) = D1 on K, because c(y) and b(P) are block slices
  of rows of T_0 (a(p)_0 = 1). So one set K1^0, a function of (positions, challenges) only, consisting of the 16
  pad blocks and exactly 91 mixed blocks and containing a basis of D1|K (D1 has at most 28 + 37 + 41 = 106
  generators and rank 16 on the pad blocks), is admissible for all exceptional rows at once. By D_int, pi is
  independent of K1^0: tail tau_f(t) for one fixed K1 (`mb_fixed.log`, same union bound as `matchbound.py`,
  NW = 8*91, NB = 145): tau_f(1..6) = 6.7788e-3, 2.2926e-5, 5.1626e-8, 8.7090e-11, 1.1740e-13, 1.3176e-16.

**Corollary 5.1 (no assumption on the positions; PROVED-MOD D_int, H-ind, inherited).** If t = 0 for every
admissible K1, every unopened level-1 row with d_x^U >= 1 is gen-H and every row with d_x^U = 0 is class S. So
Pr[some unopened level-1 row is class B] <= tau_all(1)(1 + 2^-38) + Pr[some (K_x) fails] + 2^-99.4 + (field
terms) <= 1.77e-2 = 2^-5.82. (No description of d_x^U is needed; this seems not to have been recorded before.
`row-condition.md` section 0 says "no bound".)

---------------------------------------------------------------------------------------------------
## 6. Theorem L1

**Theorem L1 (PROVED-MOD D_int, H-ind, H-pos and the inherited results).**

    Pr[some unopened level-1 row is class B]
      <= tau_all(7) (1 + 2^-38)                                   [non-exceptional rows]
       + E[ tau_f( max(1, 7 - N) ) ] (1 + 2^-38)                  [exceptional rows],  N := 1 + a_b + c + m_c
       + Pr[some (K_x) fails] + Pr[some CH_x fails] + Pr[(A) fails] + Pr[not N] + Pr[a batching scalar is 0]
       + Pr[Theorem R's event]
      <= 2^-53.10 + 2^-34.091 + 2^-90.6 + 2^-94.0 + 2^-115 + 2^-124 + 2^-121 + 2^-99.4
      <= 5.47e-11 = 2^-34.09.

Proof. Outside the events of the last line, Theorem D applies to every unopened row. A row in case (A) fails
only if t(pi, K1(x)) >= 7, an event contained in {deficiency >= 7 for some admissible K1}. A row in case (B0)
is class S. A row in case (B1) with d_x^U = 0 is class S by (K_x) (Theorem 5.2); one with d_x^U >= 1 has
d_x^U >= max(1, 7 - n_{P*} - n_Bad) >= max(1, 7 - N) by Theorem D and Lemma P1, and fails only if
t(pi, K1^0) >= max(1, 7 - N). N is a function of (Q0, Q1); pi is independent of (positions, challenges)
(D_int), so the probability of the last event is at most E[tau_f(max(1, 7 - N))](1 + 2^-38); tau_f(max(1,7-N)) is
nondecreasing in N, so Lemma P2 bounds the expectation by its value under the dominating laws. Theorem R
converts "no row is gen-B" into "no row is class B". Arithmetic: `dp2.py`, `dp2.log`. QED

Term table (`dp2.log`):

| N | Pr[N] <= | tau_f | product |
|---|---|---|---|
| 1 | 2^-0.09 | tau_f(6) = 2^-52.75 | 2^-52.84 |
| 2 | 2^-4.10 | tau_f(5) = 2^-42.95 | 2^-47.05 |
| 3 | 2^-9.13 | tau_f(4) = 2^-33.42 | 2^-42.55 |
| 4 | 2^-14.78 | tau_f(3) = 2^-24.21 | 2^-38.99 |
| 5 | 2^-20.88 | tau_f(2) = 2^-15.41 | 2^-36.29 |
| 6 | 2^-27.32 | tau_f(1) = 2^-7.20 | 2^-34.53 |
| >= 7 | 2^-34.05 | tau_f(1) = 2^-7.20 | 2^-41.26 |

Variants: with tau_all in place of tau_f (no use of K1^0): 2^-32.04. If a_b = m_c = 0 could be proved
(no accidental dependency; NOT proved), the same computation gives 2^-37.97, limited by the octet collisions
charged through n_max. With exact knowledge of d_x^U (E2 of `hall-exceptional.md`) the method gives about
tau_all(7) + sum_n Pr[n_0 or n_1 = n] tau_f(7-n) = 2^-53.0 (estimate, dominated by tau_all(7) = 2^-53.1).

---------------------------------------------------------------------------------------------------
## 7. What the proof rests on

New here: Theorem D, Lemmas P1, P2, Corollary 5.1, Theorem L1 (one author, no review).
Inherited without re-audit: row table and conditions (A), (K0), (K_x) of `k0.md` ((K_x): one proof, one
reviewer); Theorem F; Lemma L; Theorem R; Lemma 4.2; Theorem 5.2; the matching lemma and `matchbound.py`
(tau_f(3..6) are new runs of the same script with the "fixed K1" parameters already used there for t = 1, 2, 7).
Assumed: D_int, H-ind, H-pos.

---------------------------------------------------------------------------------------------------
## 8. Counterexample search (what caps the method)

Question: is there a position-set family of probability above 2^-60 on which some level-1 row has
1 <= d_x^U <= 2 without being class S? **Yes, about 2^-52.6.**

* Row 0 unopened and n_0 in {5, 6} opened level-0 positions in [0,8): b(0) = c(0) = delta_0, so
  e0 (x) a(p) (x) c(0) is the e0-fold of opened row p, a view-span element; hence U_0 + F e1 is in V_0 and
  d_0^U <= 7 - n_0 whenever e1 is not in U_0 (PROVED; e1 generic: at most a few 2^-125). Theorem D gives
  d_0^U >= 7 - n_0 - n_Bad. So d_0^U = 7 - n_0 in {2, 1} unless a Bad octet exists. (Unconditionally
  Pr[a_b + m_c >= 1] <= 0.027 by Lemma P2; I did not redo the sequential argument conditionally on n_0, so
  "at least 0.97 of the family" is an estimate, not a theorem. The inequality d <= 7 - n_0 is unconditional.) Exact hypergeometric (`dp.log`):
  Pr[n_0 = 5] = 2^-53.55, Pr[n_0 = 6] = 2^-66.55; same for row 1 and [8,16). Total about 2^-52.6.
  MEASURED: positions 0-4: d(x=0) = 2 on U and on pads; positions 0-5: d = 1 on U and on pads
  (`rk2_checks.log`, run of section 3 remark 2). (Earlier notes' "5 of 37 in 8 slots" must be computed with
  C(8,5), not 8^5/5!.)
* Shell 1 (row 2 or 3 opened, 5 or 6 positions in [16,32)): about 2^-57.5 more. Shells >= 2: far below.
* Consequence. Any argument of the form "d_x^U > t" needs Pr[d_x^U = n] Pr[t >= n] summed over n. With the
  alias rows alone: n = 6: 2^-7.79 x tau; n = 2: 2^-52.6 x Pr[t >= 2]; n = 1: 2^-65.6 x Pr[t >= 1]. With the
  present Sigma (tau_f) these products are all below 2^-60; the cap of the present method is tau_all(7) =
  2^-53.1 (generic rows, whose K1 depends on x), not the reduced rows. A method with Pr[t >= 1] = eps would be
  capped only at 2^-65.6 eps + ...; a method with t = 0 always has no cap from reduced rows at all
  (Corollary 5.1's observation).
* No accidental exceptional row was found: 400 random position sets, each searched over all 2^16 rows
  (`pos_random400.log`): 0 Bad octets, 0 dependent c-points, 1 exceptional row, namely x = 1 in a transcript
  with an opened position in [8,16) (the alias). So no counterexample outside the shell families is known.

---------------------------------------------------------------------------------------------------
## 9. Other routes tried (suggestions (i)-(iii) of the task) and why they stop

(iii) Characterisation of span(nc) on type-1 functionals: this is (*) of Theorem D, which is what made the
proof work. The converse inclusion (which tuples (u_y, t_p, w_i, h) are realised) was not needed.

(ii) Schwartz-Zippel in e1 and the DEEP points: disposes of all 41 challenge slices (CH_x) for all rows at
cost 2^-94, but cannot touch the positional part: whether c(x) lies in C + B is a statement about fixed
constants. Counting arguments over the position grid give only 2^-9..2^-12 per point (grid 2^14..2^16 against
degrees 30..70), which is why Lemma P is weak; I see no way to use the high codimension (>= 187) of the
dependency locus rigorously. In particular the existence of an "accidental" exceptional row
(c(x) in C + B with no structural reason) cannot be excluded for any single transcript by these means: for a
fixed span S of dimension s at most s + 4 rows x have c(x) in S, but nothing shows the number is 0. Theorem D
is built so that this is harmless: an accidental exceptional row still has d >= 7 - n_{P*} - n_Bad.

(i) Bypassing d_x^U / only one lane needs to be new. Two facts, derived (sketches only, NOT written out as
proofs and NOT used in Theorem L1):
* Two-word trick. Let K1^0 be a basis set for D1 (no x), all its words covered, and suppose c(x) is not in
  D1|K (so d = 7). Write c(x) = omega + zeta_x with omega in D1 and zeta_x = 0 on K1^0. If some block k with
  zeta_x(k) != 0 has two covered words l', l'', then for v = e_{l'}: rank((T_0 + F e0 (x) v (x) c(x))|Sigma) =
  dim_U T_0 + 1. (In Theorem F's proof the differences e1[0] psi_{l'} - e1[l'] psi_0 equal
  s (e1[0] v_{l'} - e1[l'] v_0) zeta_x on K; at block k this forces s e1[l''] = 0.) It needs only 2 words of one
  extra block instead of 8, but it needs deficiency 0 on K1^0, so it gives about tau_f(1) = 2^-7.2 for a
  generic row, far worse than the tolerant route (t >= 7). Not used.
* Dead-word kernel. If Sigma covers everything Theorem F asks for except one word (l*, k*) of a block of a
  basis set K1, the kernel of T' -> F^Sigma is at most one-dimensional and consists of the multiples of
  e0 (x) e_{l*} (x) eta, eta the element of D1' vanishing on K1 \ {k*}, PROVIDED that functional lies in
  span(T'). So a dead word costs rank only if the view contains a "lane-like" functional
  e0 (x) e_{l*} (x) eta. Under general position the only such eta are in span c(Q1 u {x}), and then never for a
  basis K1 in general position. MEASURED (`dead.log`, K1 = first 108 nonzero blocks, exactly dim D1'): leaving
  1 or 3 words of block 40 uncovered: rank on Sigma unchanged (1126 / 1149; alias transcript with d(x) = 4:
  1126 / 1146); leaving all 8 words of the block uncovered: 1125 / 1148. So the deficiency t overcounts, as
  `row-condition.md` section 9 suspected; but turning this into a proof needs, again, that the opened points
  are independent on K (an x-free version of GC-high), available only with the root-count probabilities of
  Lemma P. A worst-case (position-free) count gives at most about 345 "vulnerable" words of 736 and improves
  tau_f(1) by one bit only. Not pursued.
* A0 flexible: (a) of Theorem F holds for A0 = [0,37) u (any 24 further pad words) (the 37 positional vectors
  are independent on the prefix a < 37; the 24 challenge vectors are added by Lemma 4.4 on any 61 words).
  Then a word is irreparably dead only if all 16 pads lie in [0,592): (592/2032)^16 = 2.7e-9 per word, about
  2^-17.6 over all mixed words, against 2^-5.8. This would lower every tau, but needs a new matching lemma for
  "choose 24 of 91 pad words and a matching"; the pad budget (1923 of 2048 used) makes that a genuine
  Hall-type problem. OPEN; the most promising way to improve Theorem L1 and Corollary 5.1 without positional input.

---------------------------------------------------------------------------------------------------
## 10. Exact computations (all in `/tmp/claude-0/s/819529963963/scratchpad/l1/alt/`)

| file | content |
|---|---|
| `pos.c`, `pos_random400.log` | own program (field and basis routines as in `kr.c`): c(y)|K, b(P)|K, Good/Bad classification, exhaustive search of all 2^16 rows for c(x) in S_pos, with coefficients. 400 random position sets: 0 Bad, 0 c-dependent, 1 exceptional row (alias x = 1). Forced sets (shell output of this session): positions 0-4 / 0-5 (x = 0, b0); 8,9 + row 0 (x = 1); 17,25 + row 2 (x = 3 = comb(c2,b2), octet 3 Bad); 16-24 (x = 2, 3 = comb(b2,b3), bound 6, measured 6 in `hall-exceptional.md` batch2); 32-38,40-45 + rows 4,5 (x = 6, 7); rows 0-27 (x = 28..31 in C); positions 0-36 (x = 0..3) |
| `rk2` (= `consolidate/rk2.c` rebuilt), `rk2_checks.log` | d_x^U on a Theorem-F column set and pad rank for 5 forced configurations: 5, 1, 1, 5, 0, equal to the bound of Theorem D in each; (K0), (K_x) = 13 in all; plus positions 0-4: 2 |
| `rk2d.c` (rk2 + option `-dead`), `dead.log` | dead-word experiment of section 9 |
| `alias_exh.py`, `alias_exh.log` | exhaustive single-point alias check (2^14 octets x 2^16 rows) |
| `mb_fixed.py`, `mb_fixed.log` | tau_f(1..8) by `matchbound.bound(8*91, 145, None, t)`; reproduces 6.78e-3, 2.29e-5 and tau_all(1), (2), (7) |
| `dp2.py`, `dp2.log` | Theorem L1 arithmetic (exact rationals for the position laws); `dp.py`, `dp.log`: a first, cruder accounting (2^-28.15, superseded) and the alias hypergeometrics |

---------------------------------------------------------------------------------------------------
## 11. Gaps

1. D_int, H-ind, H-pos are assumed. H-pos is new as a named hypothesis (independent uniform Q0, Q1); in the
   protocol Q0 is drawn before the level-1 challenges and Q1 after them, so independence is again a
   random-oracle statement.
2. Everything in section 7's "inherited" list, in particular Theorem 5.2 and the matching lemma (one audit, no
   second review), (K_x) (one proof) and the row table. Theorem D uses the row table in the form (*) only.
3. Theorem D, Lemma P and Theorem L1 have had no review. The exact computations test Theorem D's bound on 6
   forced configurations (tight in all) and never contradict it; they do not test Lemma P's probabilities
   (the events are too rare to sample).
4. The bound is 2^-34, about 19 bits weaker than the conditional estimate (2^-53). Closing the gap needs
   either general position of the opened points on K (sections 4, 9) or a better matching (A0 flexible).
5. One profile, one data size; the constants 4 and 41 in Lemma P2, |K| = 252, the 41 slices and both tau tables
   are profile-specific. Pair clause not addressed. gamma_0 = 0 only, as in the inherited theorems.
6. No model was compared with the running prover; nothing is machine-checked.
