# Level-1 rows: positional lower bound for d_x^U and an explicit class-B bound (attempt A, "rank")

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only. Level-1 tree: 8 lanes,
2^16 rows, q1 = 28 opened. Level-0 tree: 16 lanes, 2^17 rows, q0 = 37 opened. Notation of
`formal/notes/row-condition.md` and `formal/notes/k0.md` (N = 2^15, U, K = K_U = [0,16) u [20,256), nc
rows, coefficient rows, T_0, d_x^U, (K_x), matching deficiency t).

Nothing in the repository was changed. Rust was read, not run. Scripts and logs:
`/tmp/claude-0/s/819529963963/scratchpad/l1/rank/`.

Status words: PROVED (complete argument in this note), PROVED+EXH (complete argument that uses a finite
exact computation over the full stated range; the computation is named), PROVED-MOD (complete modulo named
hypotheses), INHERITED (statement taken from another note, not re-audited here), MEASURED (exact GF(2^128)
ranks at finitely many sample points; evidence, not used in any proof).

---------------------------------------------------------------------------------------------------
## 0. Result

**Theorem (level 1; PROVED-MOD).** Assume

* D_int (row-condition.md section 2): pi, the scales, and (positions, challenges, q) are mutually
  independent; Q0 is a uniform 37-subset of [2^17], Q1 an independent uniform 28-subset of [2^16]
  (`mod.rs` l.715-721 draws distinct positions into a BTreeSet; the 2^-38 modulo bias is carried by the
  factor (1 + 2^-38) on the matching tail, as in row-condition.md);
* H-ind (k0.md section 2): conditionally on (Q0,Q1) all challenges are independent uniform field elements;
* the inherited results: Theorem R, Theorem F, Lemma L, the matching lemma (tail tau_t), Theorem 5.2 of
  row-condition.md with its events E_D, (N), nonzero batching scalars; Corollary 5.1 of k0.md ((K_x) for
  all 2^16 level-1 rows outside probability 2^-90.6).

Then

    Pr[some unopened level-1 row is class B]  <=  2.41e-15  <  2^-48.5.

Composition (prob.log): 2^-51.30 (aliases and shells against the matching tail, section 7)
+ 2^-48.80 (the event E_GP' of section 6, a proof artefact, times tau_1) + 2^-90.5 (challenge and scale
events). If "R = 0 for all position sets outside the low region" were proved, the bound would be 2^-51.30.

What is proved about d_x^U itself, for every position set (Q0,Q1) and every unopened level-1 row x:

    (K_x), (A), (B_x), not E_e1, (Q0,Q1) not in E_GP' u E_L1   ==>   d_x^U = 7 - k_pos(x) >= 7 - n(x),

    n(x) := #{p in Q0 : p>>3 in shell(x)}   if x < 16 and shell(x) \ {x} is contained in Q1,   else 0,

shell(0) = {0}, shell(1) = {1}, shell(x) = [2^s, 2^(s+1)) for 2^s <= x < 2^(s+1). So a row can be reduced
only if x < 16, all the other rows of its shell are opened, and a level-0 position is opened in
8*shell(x). E_GP', E_L1 are explicit events on the positions; (A), (B_x), E_e1 are explicit challenge events.

**Not proved** (section 9): mixed independence of many twisted level-0 vectors against many level-1
vectors for all position sets (GC-high in general). It is replaced by a counting argument over random
positions, which is what costs the 2^-48.8 term. No model was compared with the running prover. No second
review of this note.

---------------------------------------------------------------------------------------------------
## 1. Row structure, from the code

`commitment.rs` l.204-219 (`evaluate_rows`): row `position` of a tree with `log` message variables is
`basis.at(log, F::from_bits(position))`, the same code for both trees (log = 11 for level 0, 8 for level 1).
`commitment.rs` l.266-304 (NovelBasis): X_n = product over the set bits b of n of W_b, W_b the normalised
subspace polynomial of V_b = {p < 2^b} (F_2-linear, kernel V_b, W_b(2^b) = 1, degree 2^b). Checked against
the implementation of the model (`pos kernel`: "P1 check ok", "tensor form check ... 50 random: ok").

Index of m_0: j = 128k + 16l' + l. With e0 in F^16, e1 in F^8 the fold tables (k0.md section 1):

* opened level-0 row p, lane l0: [l = l0] X_{8k+l'}(alpha_p) = e_{l0} (x) a(p) (x) b(p>>3),
  a(p) := (X_{l'}(p))_{l'<8} = ML(W_0,W_1,W_2)(p),  b(P) := (X_{8k}(8P))_{k<256} = ML(W_3..W_10)(8P)
  (W_b(p) = W_b(8(p>>3)) for b >= 3 since V_3 is in the kernel). "Octet" P = p>>3, P < 2^14.
* level-1 row y, lane lam: e0 (x) e_lam (x) c(y),  c(y) := (X_k(y))_{k<256} = ML(W_0..W_7)(y).

Facts used (all PROVED, elementary):

(F1) c(y), y in any set of <= 256 distinct points, are independent (deg X_k = k).
(F2) a(p), p in any set of <= 8 distinct points, are independent (same reason).
(F3) b(P), P in any set of <= 256 distinct octets, are independent. Proof: W_{3+i} is F_2-linear with kernel
     V_{3+i} containing V_3 = ker W_3, so W_{3+i} = g_i o W_3 with g_i a linearised polynomial of degree 2^i.
     Hence X_{8k}(z) = prod_{i in bits(k)} g_i(zeta), zeta = W_3(z), a polynomial of degree exactly k in zeta,
     and zeta_P = W_3(8P) are distinct for distinct P < 2^14. (The twist is in the mixed family b versus c,
     not inside the b family.)
(F4) Triangularity: W_b(y) depends only on y>>b, is 0 iff y>>b = 0 and 1 iff y>>b = 1. So c(y) is supported
     on k < 2^(s+1) if y < 2^(s+1); likewise W_{3+i}(8P) depends only on P>>i and b(P) is supported on
     k < 2^(s+1) if P < 2^(s+1). In particular c(0) = b(0) = e_0 and c(1) = b(1) (the "aliases").

---------------------------------------------------------------------------------------------------
## 2. Theorem A: reduction to a positional space

Let V := F^8 / F e1 (dimension 7), C_K := F^K, and for an unopened level-1 row x

    k_pos(x) := dim { vbar in V : there are wbar_q in V (q in Q1), t_p in F (p in Q0) with
                      vbar (x) c(x) + sum_q wbar_q (x) c(q) = sum_p t_p abar(p) (x) b(p>>3)  in V (x) C_K }.

(vectors c, b restricted to K; abar = a mod e1). k_pos depends on positions and on e1 only.

Challenge conditions: (A) of k0.md 4.3 (the 61 stage-1 slice vectors are independent on the words a < 61;
Delta_A != 0, degree <= 7,140). (B_x): on all of K, the 41 challenge block slices of k0.md 4.3 are linearly
independent modulo P_x := span of the 66 positional block slices b(p>>3) (37), c(q) (28), c(x) (1).

**Theorem A (PROVED).** For all positions and challenges, d_x^nc := rank_U(nc + lanes x) - rank_U(nc)
<= 7 - k_pos(x). Under (A) and (B_x), d_x^nc = 7 - k_pos(x). Under (K_x), d_x^U = d_x^nc.

Proof. Theta_x := {theta in F^8 : e0 (x) theta (x) c(x) in span_U(nc)}; d_x^nc = 8 - dim Theta_x.
e1 is in Theta_x (final-word rows e0 (x) e1 (x) [k = k0], k0 in K).

(>=, no condition.) If (vbar, wbar, t) is a solution, lift it: v (x) c(x) + sum w_q (x) c(q) + sum t_p a(p)
(x) b(P_p) = e1 (x) h on [8] x K for some h. Tensor with e0: e0 (x) w_q (x) c(q) is a combination of the
lanes of the opened row q; e0 (x) a(p) (x) b(P_p) = sum_l e0(l) (opened lane l of p); e0 (x) e1 (x) h is a
combination of final words. So v is in Theta_x, and dim Theta_x >= 1 + k_pos(x).

(<=, under (A), (B_x).) Let e0 (x) theta (x) c(x) = nu in span_U(nc). Run stage 1 of k0.md Prop. 4.3 with
all c_s = 0 and with theta (x) c(x) added to G: by (A) the coefficients of the 61 slice vectors are
multiples t_p e0, t_i e0, and (4.1) there reads G' + theta (x) c(x) = sum_p t_p ev_p + sum_i t_i v_i on
A_U, an identity of functionals of m_4 on [8] x K, where G' is a combination of the nc rows of the form
e0 (x) (functional of m_4): the opened level-1 lanes w_q (x) c(q), the final words e1 (x) h, and rows with
challenge block slices. ev_p = a(p) (x) b(P_p). Grouping by block slice:

    theta (x) c(x) + sum_q w_q (x) c(q) + sum_p t_p a(p) (x) b(P_p) + sum_j tau'_j (x) b_j + e1 (x) h = 0.

Modulo F^8 (x) P_x only sum_j tau'_j (x) b_j + e1 (x) h remains; by (B_x) the 41 b_j are independent
modulo P_x, so (expanding h in a basis extending them) tau'_j in F e1 for every j. Substituting back, the
challenge terms join e1 (x) h, and reducing modulo e1 gives a solution with vbar = theta mod e1.
So dim Theta_x / F e1 <= k_pos(x).

(K_x): rank_U(T_0 + lanes x) = rank_U(nc + lanes x) + 13 and dim_U T_0 = rank_U(nc) + 13 (13 >=
rank(coef mod nc) >= rank(coef mod nc + lanes) = 13, k0.md Theorem K0(a)). QED

(B_x) is a nonzero polynomial condition for every position set and every x: k0.md Lemma 4.4, adding the
41 challenge block slices one at a time to a basis of P_x (dimension so far <= 66 + 40 = 106 < 252; the
entries X_{2^c k}(z^e), k in K, have pairwise distinct degrees). Degree <= 255 * 1003 = 255,765 (largest
block index 255; 1003 as in k0.md 4.4). Under H-ind: Pr[(B_x) fails] <= 255,765 / 2^128 for each fixed
(Q0,Q1,x); union over 2^16 rows: < 2^-94.0. Pr[(A) fails] <= 7,140 / 2^128.

MEASURED (full exact model on all 32,256 columns of U, `krx.c`, logs `krx_101.log`, `krxbat.log`; 9
transcripts, 32 probe rows): d_nc = d_U = 7 - k_pos(x) in every probe, including forced low configurations
with d = 0, 3, 4, 5, 6; "coef mod (nc + lanes x)" = 13 in every probe.

---------------------------------------------------------------------------------------------------
## 3. Theorem B: the tensor lemma (analogue of the lane lemma)

O := set of occupied octets, n_P := #{p in Q0 : p>>3 = P}, S_P := span{abar(p) : p>>3 = P} in V.
C_1 := span{c(q)|K : q in Q1}, Cbar := C_K / C_1, bbar, cbar the classes.
r := |O| - dim span{bbar(P) : P in O}  (relations of the occupied octets modulo the opened level-1 rows).
N_m := sum of the m largest n_P.  N'_m := n_(2) + ... + n_(m+1) (the m largest after removing one largest).
E_2low := at least two occupied octets are < 32.
Al(x) := {P in O : b(P)|K in (C_1 + F c(x)|K) \ C_1}.

E_e1 (challenge event): for some 7 distinct positions of Q0, a(p_1..p_7), e1 are dependent. Each
determinant is a nonzero polynomial of degree <= 3 in (x_4,x_5,x_6) (the a(p_i) are independent by (F2) and
the vectors e1 span F^8), so under H-ind Pr[E_e1] <= C(37,7) * 3 / 2^128 < 2^-103.1. Outside E_e1 the
abar(p) of any <= 7 distinct opened positions are independent in V.

**Theorem B (PROVED+EXH; the EXH part is Theorem C2 only).** Outside E_e1, for every position set and
every unopened x: if c(x)|K is in C_1 then k_pos(x) = 7 (d_x^nc = 0); otherwise

    k_pos(x) <= sum_{P in Al(x)} n_P     unless   N'_{r+2} >= 8   or   (N_{r+2} >= 8 and E_2low).

Without Theorem C2 the exception reads "N_{r+2} >= 8" (PROVED, no computation).

Proof. A solution gives A_P := sum_{p in P} t_p abar(p) in S_P with vbar (x) cbar(x) = sum_P A_P (x)
bbar(P) in V (x) Cbar. If cbar(x) = 0 every vbar is a solution. Let cbar(x) != 0 and
Lambda := {mu in F^O : sum mu_P bbar(P) in F cbar(x)}, dim Lambda <= r + 1. For every functional psi on V,
(psi(A_P))_P is in Lambda; so (A_P) is in V (x) E, E in Lambda its column space, rho := dim E <= r + 1,
T := supp E = {P : A_P != 0}.

Good case E = F^T. Then every P in T has bbar(P) = kappa_P cbar(x), and vbar = sum_{P in T} kappa_P A_P
= sum_{P in T n Al(x)} kappa_P A_P lies in sum_{P in Al(x)} S_P. If all solutions are of this kind,
k_pos(x) <= sum_{Al(x)} n_P.

Bad case |T| > rho. Take a reduced echelon basis mu^1..mu^rho of E with pivots P_1..P_rho; A_{P_i} =: v_i
are independent, and for a non-pivot P' in T, 0 != A_{P'} = sum_i mu^i_{P'} v_i: a nonzero element of
S_{P'} n sum_{i in I} S_{P_i}, I = {i : mu^i_{P'} != 0}. Outside E_e1 this forces
n_{P'} + sum_{i in I} n_{P_i} >= 8, with at most rho + 1 <= r + 2 octets: N_{r+2} >= 8.

Refinement. Write E = F^{T_1} (+) E', T_1 the set of unit vectors in E, E' := E n F^{T \ T_1}, rho' = dim E'
>= 1 in the bad case. E' has no vector of weight 1. If E' has a vector of weight 2 then, as E' is in
Lambda, mu_1 b(P_1) + mu_2 b(P_2) in span c(Q1 u {x})|K with mu_1 mu_2 != 0, and Theorem C2 gives
P_1, P_2 < 32: E_2low holds (and N_{r+2} >= 8 by the first part). Otherwise E' has minimum distance >= 3,
so |T \ T_1| >= rho' + 2. Let P* be an octet of largest occupancy. Puncture E' at P* (if P* is in its
support): the dimension stays rho' (no weight-1 vector), the length is still >= rho' + 1, the punctured
tensor (A_P)_{P != P*} has column space the punctured code and every coordinate nonzero. The bad-case
argument applied to it gives at most rho' + 1 <= r + 2 octets, none equal to P*, with total occupancy
>= 8: N'_{r+2} >= 8. QED

---------------------------------------------------------------------------------------------------
## 4. Theorems C, C2: flattening of mixed relations (twisted level-0 vectors against level-1 vectors)

Split k = j + 32 kappa (j < 32, kappa < 8). All k with kappa >= 1 are in K. c(y)_k = u(y)_j w(y)_kappa with
u(y) = ML(W_0..W_4)(y) = (X_j(y))_{j<32}, w(y) = ML(W_5,W_6,W_7)(y); b(P)_k = u'(P)_j w'(P)_kappa with
u'(P) = ML(W_3..W_7)(8P), w'(P) = ML(W_8,W_9,W_10)(8P). w_+, w'_+ := the 7 coordinates kappa >= 1.
u(y) for <= 32 distinct y are independent; u'(P) for distinct P are independent (as (F3)).
By (F4): w_+(y) = 0 iff y < 32; w_+(y) = e_1 := (1,0,..,0) iff y in [32,64); same for w'_+(P).

**Flattening (PROVED).** If sum_{P in T} mu_P b(P)|K = sum_{y in Y} gamma_y c(y)|K with |Y| <= 32, then
on the coordinates kappa >= 1: sum_P mu_P u'(P) w'_+(P)^T = sum_y gamma_y u(y) w_+(y)^T, and since the u(y)
are independent, gamma_y w_+(y) is in span{w'_+(P) : P in T} for every y.

**Theorem C (one octet; PROVED+EXH).** If b(P)|K = sum_{y in Y} gamma_y c(y)|K with |Y| <= 29, then
P < 32 and every y with gamma_y != 0 is < 32.
Any dependency among c(y)|K, y in Y, |Y| <= 32, is supported in [0,32).

Proof. For y >= 32 with gamma_y != 0: w_+(y) = c w'_+(P), c != 0. The nonzero patterns of (W_5,W_6,W_7)(y)
are nested (W_7 != 0 => W_6 != 0 => W_5 != 0, by (F4)); if two coordinates t_5, t_6 are nonzero, then
t_5 t_6 = c t'_5 t'_6 = c^-1 t_5 t_6 gives c = 1; if only t_5 != 0 then y in [32,64), t_5 = 1, and
w'_+(P) = c^-1 e_1 forces P in [32,64), t'_5 = 1, c = 1. So (W_5,W_6,W_7)(y) = (W_8,W_9,W_10)(8P).
EXH: the F_2-linear map (y,P) -> (W_b(y) + W_{b+3}(8P))_{b=5,6,7} on F_2^16 x F_2^14 has kernel exactly
{y>>5 = P>>5 in {0,1}} (`pos kernel`, j = 5: rank 19, kernel dimension 11; exact F_2 linear algebra on a
basis, i.e. over the whole domain). So y, P in [32,64). If no y >= 32 is supported, the flattened right side
is 0, so w'_+(P) = 0 and P < 32. So in every case P < 64 and the support is in [0,64).
Exclude P in [32,64): by (F4) and EXH (`pos low`: "Theta zero across shells", "all entries inside a shell
nonzero") b(P) = sum_{y in [32,64)} Theta_5[P][y] c(y) with all 32 coefficients nonzero; flattening and
independence of u(y) on the 32 points of [32,64) (supported y < 32 do not contribute to kappa >= 1) give
gamma_y = Theta_5[P][y] != 0 for all 32 points, but |Y| <= 29. Then P < 32, the flattened left side is 0,
gamma_y w_+(y) = 0, and the support is in [0,32). The second statement is the same argument with left
side 0. QED

**Theorem C2 (two octets; PROVED+EXH).** If mu_1 b(P_1)|K + mu_2 b(P_2)|K = sum_{y in Y} gamma_y c(y)|K
with P_1 != P_2, mu_1 mu_2 != 0, |Y| <= 29, then P_1, P_2 < 32.

Proof. EXH-1 (`pos c2`, c2.log): w_+(y) depends on y>>5 < 2^11 and w'_+(P) on P>>5 < 2^9; over all
268,959,744 triples (y>>5, P_1>>5 <= P_2>>5), w_+(y) in span(w'_+(P_1), w'_+(P_2)) holds only if y < 32
(trivially), or y in [32,64) and some P_i in [32,64) (512 class pairs), or y in [64,128) and
{P_1>>5, P_2>>5} = {2,3} (2 triples). EXH-2: all 246,016 2x2 minors of Theta_5 and all 4,064,256 2x2
minors of Theta_6 (b(P) in terms of c(y) on the coordinates [64,128), P, y in [64,128)) are nonzero.

(i) P_1, P_2 >= 32. Then w'_+(P_i) != 0 and, u'(P_1), u'(P_2) being independent, the flattened left side
is nonzero; so some y >= 32 is supported. By EXH-1 either (i-a) some P_i, say P_1, is in [32,64) and all
supported y >= 32 lie in [32,64), or (i-b) P_1 in [64,96), P_2 in [96,128) and all supported y >= 32 lie in
[64,128).
(i-a): the right side has all columns in F e_1. If P_2 >= 64, the column kappa = 2 (entry W_9(8P_2) != 0) of
the left side is mu_2 W_9(8P_2) u'(P_2) != 0: contradiction. So P_1, P_2 in [32,64); as in Theorem C,
gamma_y = mu_1 Theta_5[P_1][y] + mu_2 Theta_5[P_2][y] for all 32 y in [32,64); at least 3 of them have
gamma_y = 0, which makes a 2x2 minor of Theta_5 vanish: contradiction with EXH-2.
(i-b): flatten with k = j + 64 kappa' instead (j < 64, kappa' in {1,2,3}, all in K). By (F4) b(P_i) and
c(y), y < 128, vanish for k >= 128, c(y) vanishes on k >= 64 for y < 64, and (c(y)|[64,128))_{y in [64,128)}
is a basis of F^64. So gamma_y = mu_1 Theta_6[P_1][y] + mu_2 Theta_6[P_2][y] for all 64 y in [64,128)
(gamma_y := 0 off Y); at least 35 vanish: contradiction with EXH-2.
(ii) exactly one, say P_2 >= 32 > P_1: w'_+(P_1) = 0, and the flattened identity is that of Theorem C for
P_2 alone, impossible as shown there. QED

MEASURED: `pos theoremc 1 400`: 25,600 random membership tests of one octet against 29 level-1 points on
K (biased to low indices), 132 dependent, 0 violations.

---------------------------------------------------------------------------------------------------
## 5. Theorem D: the explicit count n(x)

E_L1 := {|Q1 n [16,32)| >= 11}.

**Theorem D (PROVED+EXH).** For (Q0,Q1) not in E_L1 and x unopened: Al(x) is contained in
{P in O : P in shell(x)}, and Al(x) is empty unless x < 16 and shell(x) \ {x} is contained in Q1. Hence
sum_{P in Al(x)} n_P <= n(x) as defined in section 0.

Proof. Let P in Al(x): b(P)|K = lambda c(x)|K + sum_{q in Q1} gamma_q c(q)|K, lambda != 0 (if lambda = 0 in
every representation, b(P)|K is in C_1). By Theorem C, P < 32, x < 32, and the representation is supported
on Y := (Q1 u {x}) n [0,32). By (F4)+EXH (`pos low`) b(P) = sum_{y in shell(P)} Theta[P][y] c(y) on all
256 coordinates, all coefficients nonzero. So delta := Theta[P] - gamma is in the relation space
N := {delta in F^[0,64) : sum delta_y c(y) vanishes on K}, dim N = 4.
EXH (`pos low`): N restricted to the 16 indices [16,32) is an MDS code (1820 of 1820 4x4 minors nonzero),
so a nonzero element of N has weight >= 13 on [16,32); and for P in [16,32) the code spanned by N and
Theta[P] on [16,32) is MDS of dimension 5 (69,888 of 69,888 5x5 minors nonzero), so its nonzero elements
have weight >= 12 there.
Outside E_L1, gamma has weight <= 11 on [16,32). If P is in [16,32), gamma|[16,32) = Theta[P] - delta is a
nonzero word of the 5-dimensional code of weight <= 11: impossible. If P < 16, delta|[16,32) = gamma|[16,32)
has weight <= 11 < 13, so delta = 0 and gamma = Theta[P]: shell(P) is contained in Q1 u {x}, and
lambda = gamma_x != 0 gives x in shell(P). QED

Pr[E_L1] = Pr[Hyp(2^16, 16, 28) >= 11] = 2^-114.3 (exact, prob.log).

MEASURED: `pos low` brute force over all J of size <= 2 in [0,64), all x, P < 64 (8,261,632 tests): the
memberships found are exactly the ones of Theorem D. `pos rand 21|22|23 240`: 720 position sets biased to
low indices and crowded octets, 27,268 unopened rows, k_pos(x) computed exactly from its definition:
k_pos(x) = min(7, n(x)) in every row (0 differences; 254 rows with k_pos > 0). `pos kpos` forced cases:
`-pos0 16-19,24-27` (N_2 = 8, two octets below 32, nothing opened at level 1 in the shell) gives
k_pos(2) = k_pos(3) = 1 with n = 0: the exception of Theorem B is real, not only an artefact.

---------------------------------------------------------------------------------------------------
## 6. Probability of the exception E_GP'

E_GP' := {N'_{r+2} >= 8} u {N_{r+2} >= 8 and E_2low}, an event on (Q0,Q1).

**Lemma 6.1 (level-0 relations; PROVED+EXH).** r_0 := |O| - rank{b(P)|K : P in O} is 0 unless at least 13
occupied octets lie in [16,32) (event L_0: at least 13 opened positions in [128,256)).
Proof. A relation sum tau_P b(P) =: v is supported on the coordinates [16,20). By (F4), (F3) the b(P),
P < 32, are a basis of F^[0,32), so v = sum_{P<32} nu_P b(P); by (F3) applied to the <= 37 + 32 vectors
involved, tau is supported on O n [0,32) and equals nu there, and nu is supported in O. EXH (`pos low`):
the 4-dimensional space of such nu is MDS on [16,32) (1820 of 1820 minors), weight >= 13. QED
Pr[L_0] = Pr[Hyp(2^17, 128, 37) >= 13] = 2^-99.2.

**Lemma 6.2 (level-1 steps; PROVED).** Let r_1 := 28 - (rank{b(O), c(Q1)}|K - rank b(O)|K). For every Q0,
Pr[r_1 >= rho | Q0] <= C(28,rho) (41 / (2^16 - 27))^rho.
Proof. Draw Q1 one point at a time. After j points let S be the span so far in F^K and
S^+ := {v in F^256 : v|K in S}, dim S^+ <= |O| + j + 4 <= 41 + j <= 68. By (F1) at most dim S^+ rows y have
c(y) in S^+, and the j rows already drawn are among them; so at most 41 of the 2^16 - j remaining rows make
the step dependent. Union over the rho-subsets of steps. QED

r <= r_0 + r_1 (rank{b(O), c(Q1)}|K = dim C_1 + dim span bbar(O), dim C_1 <= 28).

**Lemma 6.3 (occupancies; exact).** Given the occupancy profile (the multiset of n_P), the set of occupied
octets is uniform. prob.py enumerates the 6,630 profiles with all parts <= 8 with exact rationals
(total probability exactly 1) and gives (log2)

    m               2        3        4        5        6        7
    Pr[N_m >= 8]    -54.86   -37.37   -24.58   -17.41   -10.77   -4.84
    Pr[N'_m >= 8]   -86.58   -56.45   -32.73   -24.88   -17.55   -10.82
    Pr[N_m >= 8 and E_2low]  -64.10  -46.51  -33.63  -26.38  -19.66  -13.65

**Corollary 6.4 (PROVED+EXH).** Pr[E_GP'] <= Pr[L_0] + sum_{rho=0..5} C(28,rho) q^rho
(Pr[N'_{rho+2} >= 8] + Pr[N_{rho+2} >= 8, E_2low]) + C(28,6) q^6 <= 2^-42.97, q = 41/(2^16 - 27).
(Outside L_0, r <= r_1; the occupancy events are functions of Q0, and Lemma 6.2 holds for every Q0.)
With the unrefined exception "N_{r+2} >= 8" the same sum is 2^-36.19.

The terms rho = 2..5 and the tail rho >= 6 are each about 2^-45: the bound is limited by the weak estimate
of Lemma 6.2 (2^-10.6 per step), not by anything observed. MEASURED (`pos rdef`, rdef.log): R = r_0 + r_1 =
0 in 20,000 of 20,000 uniform position sets; with positions biased to the low region, R = 1 in 93 and 2 in
1 of 20,000, every time with an opened level-1 row < 4 together with a low level-0 octet (aliases/shells).

---------------------------------------------------------------------------------------------------
## 7. The bound

Fix pi, positions, challenges with: (K_x) for all unopened x; (A); (B_x) for all x; not E_e1; the events of
Theorem 5.2 of row-condition.md; (Q0,Q1) not in E_GP' u E_L1. For an unopened x, by Theorems A, B, D:
either c(x)|K in C_1, then d_x^U = 0 and x is class S by Theorem 5.2 (not class B); or
d_x^U >= 7 - n(x). By Theorem 5.2, x is not gen-B if d_x^U > t, t the matching deficiency (maximum over
admissible K1). So a gen-B row needs t >= 7 - n_max, n_max := max over unopened x of n(x).

t is a function of pi alone (row-condition.md section 6: the tail is a union over all admissible K1 and
needs no independence between pi and positions); n_max, E_GP', E_L1 are functions of (Q0,Q1). By D_int they
are independent, so

    Pr[gen-B somewhere] <= tau_7 + sum_{j=1..6} Pr[n_max >= j] tau_{7-j} + Pr[n_max >= 7]
                           + tau_1 (Pr[E_GP'] + Pr[E_L1]) + (challenge events),

where on E_GP' u E_L1 nothing is claimed about d_x^U and only t >= 1 is used (d_x^U in 1..t needs t >= 1).
tau_t = Pr[t >= .] (1 + 2^-38): 2^-5.83, -12.65, -20.07, -27.90, -36.05, -44.46, -53.10 (t = 1..7;
matchbound_t.log, INHERITED).

n_max >= j needs a shell s in {-1,0,1,2,3} with exactly |shell| - 1 of its rows opened and >= j opened
level-0 positions among the 8 |shell| positions of its octets. Exact hypergeometric values (prob.log):

    j                 1       2        3        4        5        6        7
    Pr[n_max >= j]    -7.79   -17.81   -28.68   -40.26   -52.51   -65.39   -78.72     (log2, union of 5 shells)
    by shell, j = 1:  row 0: -8.79; row 1: -8.79; rows 2,3: -17.99; rows 4..7: -38.53; rows 8..15: -82.33

    tau_7 = 2^-53.10; products j = 1..6: 2^-52.25, -53.86, -56.58, -60.33, -65.16, -71.21;  sum 2^-51.30.
    tau_1 (Pr[E_GP'] + Pr[E_L1] + 2^-66.4) = 2^-48.80
        (the 2^-66.4 term, "an octet with >= 7 opened positions", is redundant slack kept in prob.py).
    challenge and scale events, 2^-90.47 in all:
        (K_x) for all level-1 rows        2^-90.6    INHERITED (k0.md Cor. 5.1), H-ind
        (B_x) for all 2^16 rows           2^-94.0    section 2, H-ind
        (A)                               2^-115.2   k0.md 4.4, H-ind
        E_e1                              2^-103.1   section 3, H-ind
        E_D, (N), zero batching scalar    2^-99.9    INHERITED (row-condition.md), H-ind
        Theorem R (class B versus gen-B)  2^-99.4    INHERITED

    TOTAL: Pr[some unopened level-1 row is class B] <= 2.405e-15 = 2^-48.56.

---------------------------------------------------------------------------------------------------
## 8. What replaced GC and GC-high, and how

| old hypothesis | here |
|---|---|
| GC (low region: which level-0 octets are combinations of level-1 rows) | Theorem D: PROVED+EXH for all position sets outside E_L1 (2^-114); exhaustive parts: Theta shell structure for indices < 64, two MDS checks (1820 and 69,888 minors) |
| GC-high, one octet against all opened level-1 rows | Theorem C: PROVED+EXH for ALL position sets (exhaustive part: one F_2 kernel on the full domain, Theta_5 entries) |
| GC-high, two octets against all opened level-1 rows | Theorem C2: PROVED+EXH for ALL position sets (exhaustive: 2.7e8 class triples, 2x2 minors of Theta_5, Theta_6) |
| GC-high, m >= 3 octets against the opened level-1 rows (r = 0 for all position sets outside the low region) | NOT PROVED. Replaced by: Theorem B tolerates r relations as long as the r + 2 (or r + 3) most crowded octets hold < 8 positions; r is bounded in probability by Lemmas 6.1, 6.2 |
| level-0 vectors among themselves (twisted) | (F3): PROVED for all position sets; on K: Lemma 6.1 |

No "generic position" argument is used for positions anywhere: every positional statement is for all
position sets, or excludes an explicit event whose probability is computed exactly (hypergeometric /
profile enumeration) or bounded by a proved count (Lemma 6.2).

---------------------------------------------------------------------------------------------------
## 9. Gaps and limits

1. The bound is conditional on D_int and H-ind (both ASSUMED; H-ind is the idealised Fiat-Shamir model, the
   level-1 positions are drawn after the level-0 challenges from one transcript) and on the inherited
   results listed in section 0, none re-audited here. In particular I did not re-derive that the E_D figure
   of row-condition.md (stated there "about 2^-100 over all level-0 rows") covers the level-1 rows x; per
   row it is 2074/2^128, so 2^16 rows give 2^-101, which is what the table assumes.
2. Mixed independence for m >= 3 octets (GC-high in general) is open. Consequence: the term 2^-48.8.
   A proof of "r = 0 unless an explicit low-region event holds" would give 2^-51.3; then the limit is the
   matching tail tau_7 and the alias events, i.e. row-condition.md's matching lemma, not this note.
3. On E_GP' u E_L1 nothing is proved about d_x^U; the event is charged in full against tau_1. E_GP' contains
   real reduced rows (section 5, forced case), with d = 6 there.
4. Equality d_x^U = 7 - n(x) is MEASURED only; proved is ">=" (all that the bound needs).
5. The exhaustive computations are exact but were run once, with one implementation (`pos.c`; field,
   basis and echelon code written for this note, cross-checked against `krx.c`, a copy of the reviewer's
   `kr.c`, on 32 probe rows). `pos.c` was not compared with the Rust `NovelBasis` by execution; its W_b
   satisfy the defining properties (kernel V_b, W_b(2^b) = 1) which is what the proofs use.
6. One profile, one data size. The counts 41, 61, 66, 252, K = [0,16) u [20,256), and the role of the
   blocks [16,20) (which create the 4-dimensional relation spaces) are profile-specific.
7. Class B is treated through gen-B and Theorem R as in row-condition.md; the pair clause and A5 as a whole
   are not addressed. `docs/zk-unsalted.md` 5.6 was only skimmed (headings and the level-1 lines), not read.
8. Not machine-checked; no independent review.

---------------------------------------------------------------------------------------------------
## 10. Files (all under /tmp/claude-0/s/819529963963/scratchpad/l1/rank/)

| file | content |
|---|---|
| pos.c | positional model: field, novel basis, c/b/a vectors; modes kernel, low, c2, theoremc, kpos, rand, rdef |
| kernel.log | F_2 kernels (Theorem C), basis and tensor-form checks |
| low.log, low2.log | Theta shell structure, aliases, relation spaces, MDS minors, brute force |J| <= 2 |
| c2.log, c2b.log | Theorem C2: class enumeration; 2x2 minors of Theta_5, Theta_6 |
| thc.log | random test of Theorem C |
| kpos.log | forced configurations (written before n(x) was extended to shells 2, 3) |
| rand_21.log, rand_22.log, rand_23.log | k_pos against n(x), final rule; rand_11..13.log: earlier rule (|J| <= 2 only) |
| rdef.log | measured R |
| krx.c, krxbat.sh, krx_101.log, krxbat.log | full model on U: d_nc, d_U, coefficient rank per probe row |
| prob.py, prob.log | exact probabilities and the final sum |
