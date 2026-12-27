# rs-cross: cross-family independence / positional distance (the open hypothesis d_pos >= 7 of cv-rank.md)

Scope: `PAD_WORDS = 3072` only; geometry of Theorem CV-rank = `Policy::new(15,[6,8],18,3,30916,Some([14,10]))`
(N = 2^16, kb = 270, 242 mixed blocks M = [270,512), pad blocks [0,24), K_U = [0,24) u M). Nothing under
`crates/*/src`, Lean or docs was touched; nothing committed. Own code and logs:
`/tmp/claude-0/s/819529963963/scratchpad/rs/cross/` (section 8).

Status words: PROVED (complete argument here, from the model of `cv-rank.md` sections 1-5 and its INHERITED
lemmas), EXHAUSTIVE (exact computation over the full stated finite range), RUN (exact computation on
finitely many instances: evidence only), OPEN, NOT PROVED (a design sketched, numbers heuristic).

---------------------------------------------------------------------------------------------------
## 0. Verdict

**The target is NOT reached by this line.** d_pos >= 7 (or >= 6, which is what 2^-100 needs) is not proved
for all position sets, and I show in section 5 why no argument of the kind tried so far can prove it or
bound its failure probability below about 2^-9 over random positions. What is established:

1. (PROVED) d_pos >= 7 is not what the proof needs. Theorem M' (section 3) replaces it by
   **(XF): the level-0 block slices of the distinct high classes are linearly independent modulo the
   level-1 block slices, on the full set of mixed blocks** (no quantifier over block subsets, no distance),
   plus a multiplicity condition on the level-0 positions (m = 1: no two opened level-0 rows >= 2^11 in the
   same class p >> 3). Under (XF) and m = 1: Pr[rank(V G) != rank_U(nc) + 13] <= 2^-110.48, same constant as
   the d = 7 line of Theorem CV-rank plus 114/2^128. Under (XF) and m = 2: 2^-66.99 (d = 4 line). The
   position set with d_pos = 7 exactly (family 17) satisfies (XF) with m = 1, so the "edge" of the old
   hypothesis is not an edge of the new one.
   (XF) is still a statement about fixed field constants and is OPEN for all position sets. RUN: 20,000
   random honest-distribution position sets and 10,000 structured ones, 0 failures between distinct points.
2. (PROVED, trivial, but it changes what has to be proved) The set of dead words is a function of the
   pad selection pi alone, hence independent of the positions. So any positional hypothesis is needed only
   on the event t(pi) >= 1 (probability <= 2^-15.57), and may be a probabilistic statement over honest
   positions: eps <= 2^-110.5 + 2^-15.57 * Pr_positions[not (XF)] + (terms with m >= 2).
   Needed for 2^-100: Pr_positions[not (XF)] <= 2^-85. NOT available (section 5).
3. (EXHAUSTIVE, all three N) The only "tensor tail" coincidences between the two towers are the
   structural ones at the bottom: (S_b(beta_q))_{b >= w} = (S_{b+3}(alpha_{8c}))_{b >= w} iff q, c < 2^(w+1)
   and bit_w(q) = bit_w(c). So no coset-type cross dependency exists between high positions
   (section 4). This does not prove (XF).
4. (PROVED modulo the inherited lemmas of Theorem CV-rank) **Corollary S (section 6): for every pad
   selection pi with t(pi) = 0 (the bipartite graph H(pi) of cv-rank section 4 has a matching saturating
   all 2,065 left vertices), for EVERY pair of position sets and every q:
   Pr_{scales, challenges}[(CV) fails] <= 184,642/(2^128 - 1) = 2^-110.50.** No positional hypothesis at
   all (d_pos >= 1 is trivial). t(pi) = 0 is a property of the mixer seed alone, decidable by one
   bipartite matching (2,065 x 2,099 vertices, about 33,000 edges) before anything is committed, and
   it fails with probability <= 2^-15.57. So a MIXER RULE "re-draw the mixer seed until H(seed) has a
   saturating matching" gives eps_CV <= 2^-110.5 at 30,916 data words. This is a change of a public rule
   (the law of the mixer seed), not a rank check on the transcript; it is the only complete route to
   2^-100 that I can state as proved, and only for this one circuit.
5. (NOT PROVED; design only) Without any rule change the dead-word event can be made negligible by a
   reserve that the proof chooses depending on pi (per-lane choice among the three aligned pad windows).
   The algebra of that design needs no cross-family statement; its failure probability needs a new
   union bound that I did not complete (section 7).

Remaining obstruction, exactly: (XF) for all position sets, or a bound 2^-85 on its failure probability
over honest positions; or the probability computation of section 7.

---------------------------------------------------------------------------------------------------
## 1. What d_pos is and where the proof uses it

Notation of `cv-rank.md`. Block k < 512, level-1 lane l' < 8, word a = 8k + l'. alpha_p = from_bits(p),
p < 2^18 (opened level-0 rows, 38), beta_q = from_bits(q), q < 2^17 (opened level-1 rows, 28).
S_b = normalised subspace polynomial of span(1, x, .., x^(b-1)), S_b(x^b) = 1, X_n = prod_{b in bits(n)} S_b.

Vectors (functions of the block k in K_U):

    level 1:  V_q(k)  = X_k(beta_q)     = prod_{b in bits(k)} S_b(beta_q),        b = 0..8
    level 0:  V'_p(k) = X_{8k}(alpha_p) = prod_{b in bits(k)} S_{b+3}(alpha_p),   depends on the class c = p >> 3.

P = span of the 38 + 28 slices on K_U. d_pos = least number of mixed blocks carrying the support of a
nonzero element of P. No DEEP point, no final-word functional and no challenge enters d_pos: those are
handled by (B*) (challenge slices independent modulo P on 108 blocks, a nonzero polynomial condition) and
by the e1 (x) h term (final words).

Where it is used (Theorem M of cv-rank 5.2). After Lemma S1 an element f of T that vanishes on the
transversal Sigma(pi) is f = e0 (x) g with

    g(8k + l') = sum_i tau_i[l'] b_i(k) + sum_p t_p x_p[l'] V'_p(k) + sum_q d_q[l'] V_q(k) + e1[l'] h(k),      (1)

x_p[l'] := X_{l'}(alpha_p) (l' < 8), t_p in F, d_q in F^8, h arbitrary; g vanishes on every covered word. The
level-0 term comes from t_p ev_p(a), ev_p(a) = X_a(alpha_p) = X_{l'}(alpha_p) X_{8k}(alpha_p): its lane vector x_p is
RIGID (a fixed function of the position); the level-1 lane vectors d_q are free. Theorem M applies a
functional psi with psi(e1) = 0 on the blocks without an uncovered word and needs
"e_psi := sum_p t_p psi(x_p) V'_p + sum_q psi(d_q) V_q vanishes on K_U \ B  =>  vanishes on K_U": d_pos > |B|.

Two remarks that the earlier notes did not use.

(a) B = B(pi) (blocks with an unmatched word of H(pi)) does not depend on the positions: R0, H(pi) and
the matching are functions of pi. Positions and pi are independent in the product experiment. So
"for every block set B" is not needed, only "for B(pi)", and a hypothesis on the positions may fail with
a (small) probability over the positions; the reviewer's objection "useless under the union over block
sets" (cv-review 6) does not apply. It does not help by itself, see section 5.

(b) For 2^-100, d_pos >= 6 would suffice (d = 6 line of Theorem CV-rank: 2^-103.117).

---------------------------------------------------------------------------------------------------
## 2. Both families in one frame (and why no Vandermonde spans both)

Multilinear form. With z_b(q) := S_b(beta_q) and z'_b(c) := S_{b+3}(alpha_{8c}), b = 0..8,

    V_q = (x)_{b=0..8} (1, z_b(q)),     V'_c = (x)_{b=0..8} (1, z'_b(c))        in (F^2)^{(x) 9} = F^512,

i.e. both families are evaluation vectors of the SAME space (multilinear polynomials in 9 variables,
monomial basis indexed by k) at the points z(q), z'(c) of F^9. S_b is F_2-linear with kernel
{from_bits(n) : n < 2^b}, so z_b(q) = bit_b(q) + S_b(from_bits(q with bits 0..b cleared)): the points are
F_2-linear images of the position bits, "triangular" in the low 9 bits and shifted by a generic-looking
field vector sigma(q >> 9).

One polynomial ring. Also V_q(k) = Lambda(X_k), V'_p(k) = Lambda'(X_{8k}) for point evaluations in the same
ring F[X] and the same basis (X_n): the level-0 slices sample the basis at the indices 8k, the level-1
slices at the indices k. In the variable y = S_3(alpha): X_{8k}(alpha) = X''_k(y) where X'' is the novel basis of
the tower U''_b = S_3(U_{b+3}) = span(1, S_3(x^4), .., S_3(x^(b+2))), against U_b = span(1, x, .., x^(b-1)) for
level 1. The towers agree at b <= 1 (both contain exactly {0, 1}: this is L4 of clearview.md) and differ
from b = 2 on (S_3(x^4) is not in span(1, x); EXHAUSTIVE consequence in section 4). A Cantor basis would
give U''_b = U_b and X_{8k}(alpha) = X_k(S_3(alpha)): one family. Hinoki's basis is not one.

Consequence. Each family alone is Vandermonde-like on ALIGNED windows (X_{2^w u + j} = X_{2^w u} X_j,
deg X_j = j): any n distinct points are independent on an aligned window of width >= n with nonzero
multiplier; this is Proposition W. Across the families a dependency on a window of width 2^w is
Lambda(X_j) = Lambda'(X''_j) for j < 2^w, and the linear map X_j -> X''_j is not multiplicative, so the locator
polynomial of one side is not transported to the other. Concretely for width 4 the two families are the
points t -> (1, t, s(t), t s(t)) of one twisted curve and of its image under diag(1, 1, rho, rho), rho a
fixed field constant != 1: four points, some on each curve, are coplanar on a hypersurface of point
tuples, and whether a tuple of the 2^17 / 2^15 admissible points lies on it is an arithmetic accident of
the constants, not a structural fact. See section 5.

---------------------------------------------------------------------------------------------------
## 3. Theorem M': the hypothesis the proof really needs

"High": level-0 position p >= 2^11 (class c = p >> 3 >= 256), level-1 position q >= 256. Low slices vanish
on M (S_11(alpha_p) = 0 iff p < 2^11; S_8(beta_q) = 0 iff q < 256); high slices have no zero entry on M, and
x_p has no zero entry for p >= 4.

**(XF)** (a property of the two position sets and kb only). The vectors V'_c restricted to M, c running
over the DISTINCT high classes of the opened level-0 rows, are linearly independent modulo
span{ V_q restricted to M : q an opened high level-1 row }.

m := the largest number of opened level-0 rows in one high class (1 <= m <= 8).
For the set D of unmatched words (t = |D|): B := their blocks, L_D := their level-1 lanes l' (|L_D| <= t).

**(R)** (challenge condition, given positions and D): for every high class c,
span{x_p : p opened, p >> 3 = c} meets span(e1, delta_l : l in L_D) only in 0.

**Theorem M' (PROVED).** G16, data 30,916. Assume (N), (A), (A7) (as in cv-rank section 3), t = t(pi) <= 6,
(B*)(S') for S' as in Theorem M, (XF) and (R). Then every f in T that vanishes on Sigma(pi) vanishes on U:
rank(T restricted to Sigma(pi)) = rank_U(T).

Proof. Lemma S1 gives f = e0 (x) g with g as in (1), g = 0 on every covered word: on all words of the pad
blocks, on all 8 words of every block outside B, and on at least 2 words of every block of B.
Step 1 (challenge slices; unchanged from Theorem M). For psi with psi(e1) = 0 and k in S = K_U \ B:
0 = sum_i psi(tau_i) b_i(k) + e_psi(k). (B*)(S') gives psi(tau_i) = 0 for all i and all such psi, i.e.
tau_i in F e1. Absorb sum_i (tau_i/e1) b_i into h. From now on (1) has no challenge term.
Step 2 (level 0, by rigidity). Psi_D := { psi : psi(e1) = 0, psi_l = 0 for l in L_D }. For psi in Psi_D and
EVERY block k of K_U, psi(g(k, .)) only involves words (k, l') with l' not in L_D, which are all covered, so

    sum_p t_p psi(x_p) V'_p(k) + sum_q psi(d_q) V_q(k) = 0     for all k in K_U, in particular on M.

On M the low slices vanish. By (XF), for every high class c: psi(xi_c) = 0 for all psi in Psi_D, where
xi_c := sum_{p in c} t_p x_p. Hence xi_c lies in the annihilator of Psi_D, which is span(e1, delta_l : l in L_D).
By (R), xi_c = 0, and the x_p of one class are independent (they are (X_{l'}(alpha_p))_{l' < 8} at <= 8 distinct
points, deg X_{l'} = l'), so t_p = 0 for every high p.
Step 3 (level 1, one family). On M, (1) is now g(8k + l') = sum_{q high} d_q[l'] V_q(k) + e1[l'] h(k). For any
psi with psi(e1) = 0, e_psi = sum_q psi(d_q) V_q vanishes on M \ B and |B| <= 6; by Proposition W (a nonzero
level-1 combination is nonzero in each of the 7 windows 256 + 32u + [0,28), u = 1..7) e_psi = 0 on M. So
g(k, .) is a multiple of e1 for every k in M; it vanishes at a covered word and e1 has no zero entry: g = 0
on M. On the pad blocks g = 0 because all their words are covered. QED

The theorem never restricts P to a proper subset of blocks across the two families: the cross-family
statement is used on all of M (Step 2), the distance statement only inside the level-1 family (Step 3),
where it is proved.

**Lemma R (PROVED).** Fix positions and D (a function of pi), with (N).
(i) m = 1, |L_D| <= 6: Pr over (x_4, x_5, x_6) of not (R) <= 3 * 38/2^128.
(ii) m <= 2, |L_D| <= 3: Pr[not (R)] <= 3 * 19/2^128.
Proof. (i) Pick two lanes l1 != l2 outside L_D. If x_p[l1] e1[l2] != x_p[l2] e1[l1] then x_p is not in
span(e1, delta_l : l in L_D). e1[l] = prod_g (x_g or 1 + x_g) are 8 linearly independent polynomials and
x_p[l1], x_p[l2] != 0, so the difference is a nonzero polynomial of total degree 3 in uniform independent
variables. (ii) Let p != p' be in one class, delta = p xor p' in 1..7, b* its top bit, rho_b :=
S_b(alpha_p)/S_b(alpha_p'): rho_b = 1 for b > b*, rho_b != 1 for b <= b* (the two values differ by
S_b(from_bits(delta)) != 0). x_p[l]/x_p'[l] = prod_{b in l, b <= b*} rho_b. On R := lanes outside L_D, |R| >= 5: the
projection of R to the bits <= b* contains two elements at Hamming distance 1 or is all of a set on
which the ratio takes the values {1, rho_0} (b* = 0, |R| >= 5 > 4), {1, rho_0, rho_1, rho_0 rho_1} on at least 3
of the 4 residues (b* = 1), or 5 of the 8 vertices of the 3-cube, which contain an edge (b* = 2); an edge in
direction b <= b* changes the ratio by rho_b != 1, and for b* = 1 three equal values among
{1, rho_0, rho_1, rho_0 rho_1} force rho_0 = 1 or rho_1 = 1. So x_p, x_p' are not proportional on R; e1 restricted
to R spans F^R as the challenges vary, |R| >= 5 > 2, so "e1 restricted to R is in the plane of x_p, x_p'" is
a proper polynomial condition of degree 3; if e1|R is outside that plane then no nonzero combination of
x_p, x_p' lies in span(e1, delta_L). QED
(For m = 2 and |L_D| in {4, 5} the argument fails exactly when the lanes outside L_D all give the same ratio,
e.g. p' = p xor 1 and all dead lanes odd; then xi_c can be supported on the dead lanes and the proof would
again need a distance statement. Not pursued.)

**Theorem CV-rank' (PROVED modulo the same INHERITED lemmas and G2-G4 of cv-rank).** Fix position sets
with (XF). In the product experiment:

    m = 1:   Pr[rank(V G) != rank_U(nc) + 13] <= (187,300 + 114)/(2^128 - 1) + (1 + 2^-37.5) p_7   = 2^-110.48,
    m <= 2:  <= (185,971 + 57)/(2^128 - 1) + (1 + 2^-37.5) p_4                                      = 2^-66.99.

Proof: as cv-rank section 7 with Theorem M' in place of Theorem M; bad events {t(pi) >= 7} (resp. >= 4),
(B*) with max(S') <= kb + 83 + t, not (R) (Lemma R, challenges independent of (pi, positions)). QED

Honest positions: Pr[m >= 2] <= C(38,2) * 7/(2^18 - 1) = 2^-5.7. So even GIVEN (XF) for all position
sets, this proof gives eps_O' <= 2^-110.5 + 2^-5.7 * 2^-67.0 = 2^-72.7 at 30,916 words, unless the m = 2 case
is pushed to t <= 5 (then 2^-103).

RUN (own model `core.c`; generator matrix of the positional core (1) without challenge slices: 38 + 224 +
266 generators on the 2,128 words of K_U, random e1; "loss" := rank on all words - rank on live words):

| positions | dead words | instances | (XF) | loss |
|---|---|---|---|---|
| random | 6 random words | 12 | holds | 0 |
| random | 6 words, 6 distinct lanes | 12 | holds | 0 |
| random | 6 words, all in lane 0 | 12 | holds | 0 |
| random | 7 words, 7 distinct lanes (outside the theorem) | 6 | holds | 0 |
| family 17 (d_pos = 7) | 6 of the 7 codeword blocks, distinct lanes | 6 | holds | 0 |
| family 17 | all 7 codeword blocks, lane 0 (t = d_pos; outside "t <= 6" only through Step 3) | 6 | holds | 0 |
| family 17 | all 7 codeword blocks, distinct lanes | 6 | holds | 0 |
| one pair p, p xor 1 in a class | 4 words in the 4 odd lanes (Lemma R fails) | 8 | holds | 0 |
| positive control: all 8 words of one mixed block dead (t = 8, outside the theorem) | | 2 | holds | 1 (the final word of the block), 2 of 2 |
| positive control: family 17, all 56 words of the 7 codeword blocks dead | | 2 | holds | 7, 2 of 2 (the loss cv-rank 10.4 measured on its Sigma) |
| four level-0 rows in one class | 4 words in the 4 odd lanes | 6 | holds | 0 |

---------------------------------------------------------------------------------------------------
## 4. The exceptional coincidences, exactly (EXHAUSTIVE)

Both z(q) and z'(c) are F_2-linear in the position bits, so for each w the set

    C_w := { (q, c) : S_b(beta_q) = S_{b+3}(alpha_{8c}) for all b in [w, nb) }

is an F_2-subspace of F_2^(L1) x F_2^(LC), computed by Gaussian elimination over F_2 on the 128 (nb - w)
coordinate bits of the generators S_b(x^i), S_{b+3}(x^(j+3)) (`coin.c`, `logs/coin.log`). It always contains
{q < 2^w} x {c < 2^w} and (2^w, 2^w) (dimension 2w + 1: all S_b, b >= w, vanish below 2^w, and
S_w(x^w) = 1 = S_{w+3}(x^(w+3))).

**Result: C_w has dimension exactly 2w + 1 for every w, for all three geometries**
(N = 2^16: L1 = 17, LC = 15, nb = 9; N = 2^17: 18, 16, 10; N = 2^13: 13, 10, 6). Equivalently:

    the tails (S_b(beta_q))_{b >= w} and (S_{b+3}(alpha_{8c}))_{b >= w} coincide  iff  q, c < 2^(w+1) and bit_w(q) = bit_w(c).

Consequences (PROVED from this).
* w = 0: V_q = V'_c as vectors iff (q, c) in {(0,0), (1,1)}: exactly the L4 identities (level-0 rows 0..7
  with level-1 row 0; rows 8..15 with row 1). Probability for honest positions (recomputed with the
  consolidation's formula): 2^-20.9 (N = 2^16), 2^-22.9 (2^17), 2^-11.1 (2^13).
* Full aligned cosets: the level-1 slices of a coset q0 + [0, 2^w) span F^(2^w) (x) (tail of q0), the
  level-0 slices of a class coset span F^(2^w) (x) (tail of c0); the two spans are equal iff the tails
  coincide iff q0, c0 in {0, 2^w}: both cosets lie below 2^(w+1). For high positions (>= 256) this needs
  w >= 8, i.e. 256 opened rows in one coset: impossible with 28 and 38. So every dependency between the
  two families that comes from the tensor structure lives at low positions, which vanish on M.
This is the complete list of the "known exceptions" in the sense of the task (coincident images and low
alias cases). It is NOT a proof of (XF): dependencies that are not of tensor type are not excluded.

---------------------------------------------------------------------------------------------------
## 5. Why (XF) (or d_pos >= 6) is not provable by the available tools: the exact obstruction

(XF) says: about 66 vectors, each a fixed function of a 15- or 17-bit position, are independent in F^242.
* Counting: a dependency is 242 - 65 = 177 independent conditions over GF(2^128) on the last vector,
  against 17 bits of freedom; heuristically no non-structural dependency exists at all
  (expected number about 2^1,160 * 2^(-128 * 177)).
* Structure: every structural source I can name is excluded by section 4.
* Proof: what remains is the statement that certain determinants in the fixed constants S_b(x^i) do
  not vanish at ANY of 2^1,160 position tuples. The two families are not evaluations of one univariate
  basis (section 2), and a multilinear evaluation matrix at arbitrary distinct points of F^9 is not
  generically invertible (three points differing in one coordinate are dependent; Kruskal-type bounds
  give independence only for <= 10 vectors). I found no identity that turns such a determinant into a
  product of differences. The only general tool is the degree bound: for a fixed subspace W of
  dimension <= 65 the number of beta in the domain with V_beta in W is at most the degree of a minor in
  beta (a few hundred), which gives Pr <= 2^-8.7 PER POSITION (this is the reviewer's count) and one
  such accident is enough to violate (XF). Since the domain has 2^17 points, no counting of this kind
  can give less than 2^-17 per accident, and (XF) needs 2^-85 (remark (a) of section 1: the factor
  2^-15.57 of the dead word is the only other factor available).
* Exhaustive verification is impossible for the same reason as for d_pos (the statement quantifies over
  position sets); (XF) for a GIVEN position set is one exact rank computation of a 66 x 242 matrix.
* The rigidity argument of Theorem M' weakens what a failure of (XF) must look like (the rows
  (t_p psi(x_p))_p, psi in Psi_D, span a space of dimension min(|supp t|, 7 - |L_D|) inside the relation
  space N_0 of the level-0 slices modulo level 1; so a failure of the theorem needs either a single
  high level-0 slice inside the level-1 span on M, or dim N_0 >= 2), but both alternatives are again
  accidents of the same kind.

So: **cross-family independence of the two towers is true on every instance computed, has no structural
counterexample (section 4), and cannot be proved for all position sets, nor with probability 1 - 2^-85
over honest positions, by any argument I know.** The proof must be arranged so that it is not needed.
That requires t(pi) = 0 for the transversal the proof uses (sections 6, 7): Step 2 of Theorem M' is the
ONLY place where the two families meet, and it is entered only when a word is uncovered.

The same analysis applies verbatim to any proof design in which the positional slices must be injective
on a proper subset of the words (a partial information set of the g-space): single-family statements on
non-aligned subsets are accidents of the same kind. Safe (accident-free) statements are exactly:
one family, initial segment or aligned window of width >= number of points, all words of the window
available. This is the design constraint for the other geometries as well.

---------------------------------------------------------------------------------------------------
## 6. Corollary S: no positional hypothesis when t(pi) = 0; the seed rule

**Corollary S (PROVED modulo the INHERITED lemmas of Theorem CV-rank: Proposition IND for the product
experiment of scales and challenges, Lemma 5.1, Proposition C, Theorem R+, E_ch of r3k-rederive.md).**
G16, data 30,916, 3,072 pads. Let pi be ANY pad selection (obeying the two mixer rules) such that H(pi)
(cv-rank section 4: 129 pad words and 1,936 mixed words against the 2,099 pads outside R0) has a matching
saturating its left side. Then for every pair of position sets and every q, over uniform nonzero
scales and uniform challenges (x_0 != 0):

    Pr[ rank(V G) != rank_U(nc) + 13 ]  <=  (24,305 + 2,508 + 443 * 353 + 1,437 + 13)/(2^128 - 1) = 184,642/(2^128 - 1) = 2^-110.50,

and on the complement (CV) holds.
Proof. This is the proof of Theorem CV-rank with d = 1, conditioned on pi: every bad event other than
{t(pi) >= 1} is bounded conditionally on (pi, positions) (E_ch and (A7) involve challenges and positions
only; (B*) is conditional on (pi, positions); delta_s on (pi, positions, challenges); delta_d on all but
13 scalars), and Theorem M with t = 0 needs d_pos >= 1, which holds by definition. QED

Consequences.
* eps_O'-type statement without rule change: Pr <= 2^-110.50 + Pr_pi[t(pi) >= 1] <= 2^-15.57 (nothing new;
  it only shows that the WHOLE loss is the event t(pi) >= 1 and that positions play no role in it).
* **Mixer rule (change of a public rule; not in the code).** "The prover draws the mixer seed until the
  graph H(seed) has a saturating matching." The predicate depends on the seed and the layout only (not on
  the witness, the pads, the positions or any challenge), is decidable by Hopcroft-Karp on a graph with
  4,164 vertices and <= 33,040 edges, and rejects with probability <= (1 + 2^-37.5) p_1 = 2^-15.57. Under
  this rule, for the honest prover in G_int: **eps_CV <= 2^-110.5 at 30,916 data words (IronwoodJoinSplit<2>),
  for every q**, by Corollary S and the argument of Theorem SZ'-free form of cv-rank section 7 (the bound
  is uniform in q). The simulator draws the seed with the same rule. The verifier need not check the
  rule for zero knowledge. This is cheaper and of a different kind than the rank check of clearview
  section 9 (no field elimination, no dependence on the transcript), but it IS a prover-side predicate on
  public randomness, and it is specific to the proof design: for 34,525 / 51,931 / 62,280 data words and
  for N = 2^13, 2^17 a corresponding graph (with block vertices, cv-rank section 8, which was CUT as a
  theorem) would have to be designed and proved first. I did not do that.
* An equivalent deterministic rule (the mixer assigns to each mixed word one pad from a fixed injection
  into the pads outside R0) would give t = 0 for every seed; it changes `Layout::visit` and the law of
  pi used by Proposition IND and by the final-lane injection rule; not examined.

---------------------------------------------------------------------------------------------------
## 7. A proof design that needs no positional hypothesis and no rule change (NOT PROVED: probability open)

Lemma S1 uses the reserve only through, for each level-0 lane l = 1..15, a set A_l of pad words with
(a, 0), (a, l) in the reserve for a in A_l and the 58 (resp. 63) slice vectors independent on A_l. The 20 / 25
challenge slices can be pinned on any words (Lemma 4.4). The 38 positional slices are independent on
[64u, 64u + 38) for u = 0, and for u = 1, 2 when all opened level-0 rows are >= 128 (X_{64u + j} = X_{64u} X_j,
multiplier S_6 resp. S_7, nonzero iff p >= 64 resp. p >= 128; opened rows below 128 can be pinned on the
first words of window 0, block-triangularly). These are single-family, aligned-window statements: no
accident. So the proof may choose, after seeing pi, a window u_l in {0, 1, 2} per lane (3^15 reserves, each
of 973 pads up to the lane-0 bookkeeping), and Theorem M with t = 0 applies as soon as ONE of them has a
saturating matching. A word is dead for a reserve only if all its 16 pads lie in it; changing the window
of a lane in which the word has a pad revives it.
Heuristic size of the failure event: every one of the 3^15 choices must be blocked; a dead word with
pads in j distinct lanes blocks a fraction 3^-j of them; blocking all needs either words with all pads
in one or two lanes (probability below 2^-130 by a first-moment count) or thousands of potentially dead
words (each has probability about 2^-13). I expect far below 2^-100, but a rigorous bound needs a union
bound over families of Hall violators for several reserves simultaneously (the minimal violators with
tau > 0 have probability about 2^-32 per reserve and cannot be added over 3^15 reserves; they must be
multiplied over a code of reserves at pairwise distance >= 10, about 8 codewords for 2^-100). I did not
carry this out. With only the three global windows the same argument gives about (2^-15.57)^3 = 2^-46.7.

---------------------------------------------------------------------------------------------------
## 8. Files and computations (`/tmp/claude-0/s/819529963963/scratchpad/rs/cross/`)

* `gf.h`: GF(2^128) arithmetic (copied from `cv/rank/gf.h`; self-test in every run of `core`: 3,000 products
  against a bit-serial reference, one inverse).
* `core.c` / `core`: (i) mode `xf`: rank of the high slices on M for a position set; (ii) mode `dead`:
  positional core (1) on the 2,128 words of K_U with chosen dead words, loss of rank.
  `core <mode> <n> <seed> <family> <t> <lanemode> [kb]`.
  - `logs/xf_rand.log`: 20,000 random position sets (uniform distinct, honest law): (XF) holds in all.
  - `logs/xf_f17.log` (full 32-coset of level-0 classes + q = 0..15, 2,000 sets), `xf_f6.log` (28 consecutive
    level-1 rows of one 32-coset + a 32-coset of level-0 classes, 2,000), `xf_f3.log` (four level-0 rows in
    one class, 2,000): (XF) holds in all.
  - `logs/xf_f5.log` (level-1 rows q = p >> 3 for 28 of the level-0 rows, 2,000 sets): 18 failures with rank
    deficit 1. This generator can repeat a level-1 row (two level-0 rows in one class give the same q;
    expected 2,000 * C(28,2) * 7/2^18 = 20 sets), which the honest sampler excludes. Rerun with the 28
    classes forced distinct, `logs/xf_f55.log`: 4,000 sets, (XF) holds in all. So "q = class of p" (the
    image of a level-0 fibre under the fold) is not an exceptional configuration on M, as section 4
    predicts; that the 18 failures are all repeated rows is inferred from this rerun, not checked set by set.
  - `logs/dead_*.log`: the table of section 3. `logs/ctl_*.log`: positive controls (all 8 words of one mixed
    block dead: expected loss 1, the final word of that block; family 17 with all 56 words of the 7
    codeword blocks dead: cv-rank 10.4 measured a loss of 7 on its Sigma). Both controls give the expected loss (1 and 7, 2 of 2 each), so the
    test does detect a loss. (A first run of the second control had an indexing bug in the generator and was
    killed; `core.c` as stored is the corrected source.)
* `coin.c` / `coin`, `logs/coin.log`: section 4 (exhaustive, three geometries).

Not done: N = 2^13 and 2^17 and the other three sizes of 2^16 (no proof design exists there; section 4 covers
their towers, section 5 applies to any design); the probability of section 7; (XF) with the m = 2 case for
t in {4, 5}; a rerun of family 5 with distinct q; nothing was checked on the executing prover in this
task (the model is the positional core only).
