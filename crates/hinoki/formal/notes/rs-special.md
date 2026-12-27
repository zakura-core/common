# rs-special: non-general position sets and the correct rank statement (PAD_WORDS = 3072)

Scope: hinoki BEEP opening, compact mask, `PAD_WORDS = 3072` only. Geometries: N = 2^13 (data 3,692),
N = 2^16 (30,916 / 34,525 / 51,931 / 62,280), N = 2^17 (69,332 / 100,656 / 114,581). Nothing under
`/home/user/common` was modified. All computations are with my own code
(`/tmp/claude-0/s/819529963963/scratchpad/rs/special/`, section 10); it does not link the prover.

Labels: PROVED (complete proof here), INHERITED (cited from `cv-rank.md` / `r3k-rederive.md` /
`clearview.md`, read but not re-proved here), COMPUTED (exact GF(2^128) computation, own code), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

1. **Classification (Theorem K, section 3).** For every pair of position sets P = (P0, P1) and every
   geometry, on the space F^U (all vectors supported on the pad and mixed blocks) and on F^N:

       rank_U(nc) <= F(P; e1) := 4 + 2 (s_0 + .. + s_5) + s_6 + 15 Q0 + |K_U| + 7 r1(P) + rx(P; e1)

   for ALL challenge values (PROVED), where r1 and rx are two explicit ranks of small matrices built from
   the position sets alone (rx also from the three fold challenges x_4, x_5, x_6 through e1). Equality holds
   for generic challenges, for every P, at the seven circuits of N = 2^16 and N = 2^17 (PROVED, "room"
   argument). At N = 2^13 equality for generic challenges is PROVED only up to the last step (the 15
   DEEP points of folds 4, 5, 6); there it is COMPUTED for every set tried and OPEN for general P.
   The identities among view rows are exactly: (Z), (L1), (D6) (generic), plus 7 (Q1 - r1) level-1 slice
   relations, plus Q0 - rx cross identities (level-0 rows folded by e0 lying in the span of level-1
   lanes and final words). Nothing else exists.
2. **Which position sets are special.** r1 = Q1 and rx = Q0 except on explicit families. The leading ones
   are the tower-bottom coincidences F_L (L = 0, 1, 2, ..; F_0 and F_1 are "L4" of `clearview.md`):
   all 2^(L-1) level-1 positions of length L opened and a level-0 position whose class has length L.
   PROVED identity for every L. Exact probabilities: F_0 u F_1: 2^-11.133 / 2^-20.945 / 2^-22.945
   (N = 2^13 / 2^16 / 2^17); F_2: 2^-19.17 / 2^-33.19 / 2^-36.19; F_3: 2^-34.4 / 2^-56.9 / 2^-61.9; a full
   level-0 octet: <= 2^-47.9 / 2^-88.2 / 2^-95.2. In 1,200,000 honest position sets at N = 2^13: 558 in
   F_0 u F_1, 2 in F_2, no other deficit (COMPUTED).
3. **The rank theorem relative to the kernel.** The chain of `cv-rank.md` (Lemma S1, (B*), Theorem M,
   Proposition C, Theorem R+) proves rank(T restricted to Sigma) = rank_U(T) "whatever rank_U(T) is"; its
   only positional input is d_pos. Lemma LP (PROVED): d_pos(P) >= d_mix(P), the minimum weight on the
   mixed blocks of the code spanned by the slices of the NON-low positions; every position of the
   special families is low (its slice vanishes on all mixed blocks), so **special sets need no new
   positional lemma**: they change rank_U(nc) (Theorem K) and leave the positional condition to the
   non-low positions. What stays open is the main-line gap, unchanged: a lower bound on d_mix (resp.
   d_pos, d_sel) for every set of non-low positions.
4. **(O'') and Theorem SZ''** (section 6, PROVED given the inherited claim chain and degree bound D):
   for every (pi, P), if the generic rank of V_0 G equals (generic rank of the nc rows on the message
   space) + 13, then for EVERY q, Pr_{s,ch}[(CV) fails] <= D / (2^128 - 1). No exclusion of position sets,
   and no extra 2^-128 event. Certificates: deterministic one-sided (Proposition C1) and Monte-Carlo
   two-sided with error <= D/(2^128 - 1) (Proposition C2).
5. **Not done / open** (details section 9): equality in Theorem K at N = 2^13 for general P; closed form of
   (r1, rx) outside hypothesis H* (they are then small exact computations); a bound on eps_O'' (this is
   the main-line gap: d_mix for every position set, and the matching event for pi); real-prover runs with
   forced special positions were not made by me (my model is an independent row model with an ideal
   mixer; it reproduces the real-prover ranks reported in `cv-geoms.md` 4.2 / 4.3, section 8.4).

---------------------------------------------------------------------------------------------------
## 1. Setting (INHERITED from `cv-rank.md` section 1, re-implemented in `km.c`)

F = GF(2^128) = F_2[x]/(x^128 + x^7 + x^2 + x + 1). Message index j = 128 k + 16 l' + l: block k < nb = N/128
= 2^kappa (kappa = 6 / 9 / 10), level-1 lane l' < 8, level-0 lane l < 16; word a = 8k + l'.
Pads = blocks [0,24); zero region = blocks [24, kb); mixed blocks [kb, nb); K_U := [0,24) u [kb, nb).

| circuit | N | kb | \|K_U\| | Q0 / Q1 | DEEP points s_0..s_6 | nc rows | generic rank_U(nc) |
|---|---|---|---|---|---|---|---|
| 3,692 (ks13) | 2^13 | 35 | 53 | 58 / 33 | 5,5,5,5,5,5,5 | 1,330 | 1,281 |
| 30,916 (js2) | 2^16 | 270 | 266 | 38 / 28 | 6,6,6,5,5,5,5 | 1,424 | 1,145 |
| 34,525 (orc) | 2^16 | 242 | 294 | 38 / 28 | same | 1,424 | 1,173 |
| 51,931 (sap) | 2^16 | 106 | 430 | 38 / 28 | same | 1,424 | 1,309 |
| 62,280 (pay1) | 2^16 | 25 | 511 | 38 / 28 | same | 1,424 | 1,390 |
| 69,332 (k69) | 2^17 | 482 | 566 | 38 / 28 | 6,6,6,6,6,5,5 | 1,940 | 1,449 |
| 100,656 (p100) | 2^17 | 237 | 811 | 38 / 28 | same | 1,940 | 1,694 |
| 114,581 (ksv) | 2^17 | 128 | 920 | 38 / 28 | same | 1,940 | 1,803 |

nc rows = 2 (header) + 2 sum s_f (DEEP pairs) + 2 (pins) + 16 Q0 + nb + 8 Q1. "generic" = nc - (kb - 24) - Q1 - s_6.
Level-0 positions p < R0 = 2^(kappa+7) / 2^18 / 2^19 (N = 2^13 / 2^16 / 2^17), level-1 positions q < R1 = 2^13 / 2^17 / 2^18.

Novel basis: X_n = prod_{b in bits(n)} S_b, S_b the normalised subspace polynomial of span(1, x, .., x^(b-1)).
Facts used (PROVED from the definition; checked by `km selftest` and `km consts`):
* (B1) deg X_n = n; X_0, .., X_{2^t - 1} is a basis of the polynomials of degree < 2^t.
* (B2) for alpha = from_bits(q): S_b(alpha) depends only on q >> b; S_b(alpha) = 0 iff q < 2^b;
  S_b(alpha) = 1 if q has length exactly b + 1 (2^b <= q < 2^(b+1)), because S_b is F_2-linear with kernel
  span(1..x^(b-1)) and normalised by S_b(x^b) = 1.
* (B3) X_{m + 2^t n} = X_m X_{2^t n} for m < 2^t (disjoint bits).

Row weights at (l, l', k), as tensors in F^16 (x) F^8 (x) F^nb (table of `cv-rank.md` section 1):

| rows | tensor form | block slice |
|---|---|---|
| header point z (2 points, 1 row each) | h_z (x) X_.(z^16) (x) b, h_z(l) = z^l | b(k) = X_{8k}(z^16) |
| DEEP point z of fold f <= 3, b = 0, 1 | u_{z,b} (x) (lane' part) (x) b_z, u in F^16 | X_{c k}(z) (z^8 for fold 0) |
| level-0 row p, lane l0 | delta_{l0} (x) x_p (x) V'_p, x_p(l') = X_{l'}(alpha_p) | V'_p(k) = X_{8k}(alpha_p) |
| pin point z (2) | e0 (x) X_.(z) (x) b_z | X_{8k}(z) |
| DEEP point z of fold f = 4, 5, 6, b = 0, 1 | e0 (x) v_{z,b} (x) b_z, v in F^8 | X_{2^(6-f) k}(z) |
| final word k0 | e0 (x) e1 (x) delta_{k0} | |
| level-1 row q, lane l'0 | e0 (x) delta_{l'0} (x) V_q | V_q(k) = X_k(beta_q) |

alpha_p = from_bits(p), beta_q = from_bits(q); e0 = eps_0 (x) .. (x) eps_3, e1 = eps_4 (x) eps_5 (x) eps_6,
eps_g = (1 + x_g, x_g). The class of p is c(p) = p >> 3; by (B2) V'_p depends only on c(p) (write V'_c),
and the eight x_p of one class are the evaluations of X_0..X_7 at eight distinct points: a basis of F^8.
**Length** of an integer t: len(t) = number of bits (len(0) = 0). By (B2):

    V_q    = (x)_{b < kappa} (1, S_b(beta_q)),       supported on blocks [0, 2^len(q)),
    V'_c   = (x)_{b < kappa} (1, S_{3+b}(alpha_p)),  supported on blocks [0, 2^len(c)),

and if L = len <= kappa the factor at bit L - 1 is (1, 1): the vector is (v, v) on [0, 2^(L-1)) u [2^(L-1), 2^L).
A position is **low** if its slice vanishes on every mixed block, in particular if 2^len <= kb; **tiny** if
len <= 4 (support inside blocks [0,16), all pads).

Spaces. rank_U = rank of the restriction to the coordinates of U (equivalently of the tensors restricted
to k in K_U). rank_N = rank on F^N (K_U replaced by [0, nb); no identity (Z)). M(pi, s) := iota(F^A) + G(F^3072),
the span of the honest messages (inside F^U); rank_M <= rank_U <= rank_N.

---------------------------------------------------------------------------------------------------
## 2. The two positional invariants

K := K_U (or [0,nb) for the F^N version). All slices are restricted to K.

* L1(P) := span{ V_q : q in P1 } in F^K,   **r1(P) := dim L1(P)**.
* For e1 with e1[0] != 0 let Fbar := F^8 / F e1 (dimension 7), xbar_p the class of x_p, and

      rx(P; e1) := rank of { xbar_p (x) (V'_p mod L1) : p in P0 }  in  Fbar (x) (F^K / L1),

  **rx(P)** := its generic value (maximum over e1; it is the rank of a Q0 x 7 (|K| - r1) matrix whose
  entries, after multiplying row p by e1[0], are polynomials of degree <= 3 in (x_4, x_5, x_6)).

Deficits: d1 := Q1 - r1, dx := Q0 - rx. Both are computable in milliseconds (`km inv`).

---------------------------------------------------------------------------------------------------
## 3. Theorem K (classification of the identities)

**Theorem K.** Fix a geometry and position sets P (distinct positions within each level). Put
C := 4 + 2 (s_0 + .. + s_5) + s_6 and F(P; e1) := C + 15 Q0 + |K| + 7 r1(P) + rx(P; e1).

(a) (PROVED, every P, every challenge value with e0, e1 without zero entry, i.e. x_g not in {0,1}):
    rank_U(nc) <= F(P; e1) <= F(P) := C + 15 Q0 + |K| + 7 r1(P) + rx(P). The same on F^N with K = [0, nb).
(b) (PROVED, every P, N = 2^16 and N = 2^17, all seven circuits, and F^N): the generic rank over
    F(challenges) of the nc rows on U equals F(P). Hypothesis used: dim P_K + n_pts <= |K|, where
    P_K := span of all slices V'_p, V_q on K (dim <= Q0 + Q1 = 66) and n_pts = 4 + sum s_f = 42 / 44;
    |K| >= 266.
(c) (N = 2^13: PROVED up to the DEEP points of folds 4, 5, 6; COMPUTED equality for every set tried;
    OPEN for general P): there 66 + .. is replaced by 91 + 39 > |K| = 53 and the argument of (b) has no
    room; see 3.3.
(d) The space of relations among the nc rows on U (generic challenges, under (b)) is the direct sum of
    (Z) kb - 24, (L1) Q1, (D6) s_6, (S) 7 d1 and (X) dx relations, described in 3.1. In particular
    rank_U(nc) = generic - 7 d1 - dx.

### 3.1 The identities (proof of (a))

Let R0 := span{ x_p (x) V'_p : p in P0 } in F^8 (x) F^K (word functions on the words of K) and
G1 := F^8 (x) L1 + e1 (x) F^K.

(i) dim R0 = Q0. Proof: restrict to the words a < 64 (blocks [0,8), pads at every geometry). x_p (x) V'_p at
word a = 8k + l' is X_a(alpha_p) by (B3); Q0 <= 64 distinct points and (B1) give an invertible
generalised Vandermonde. QED
(ii) dim G1 = 8 r1 + |K| - r1 = |K| + 7 r1 (the intersection of the two summands is e1 (x) L1).
(iii) dim (R0 n G1) = Q0 - rx(P; e1): the kernel of R0 -> (F^8 (x) F^K) / G1 = Fbar (x) (F^K / L1), by definition of rx.

The span of the positional and final rows on U is W_pos := F^16 (x) R0 + e0 (x) G1:
level-0 rows give delta_l (x) R0 for all 16 lanes; level-1 rows and final rows give e0 (x) (F^8 (x) L1) and
e0 (x) e1 (x) F^K (the final rows of the zero region vanish on U: identity (Z)). The intersection of the
two summands is e0 (x) (R0 n G1). Hence, for all challenge values,

    dim W_pos = 16 Q0 + |K| + 7 r1 - (Q0 - rx) = 15 Q0 + |K| + 7 r1 + rx(P; e1).

The remaining rows are the 4 + 2 sum s_f challenge rows, and for each fold-6 point z:
(1 + x_6)(row b = 0) + x_6 (row b = 1) = e0 (x) e1 (x) b_z in W_pos (identity (D6)). So
rank_U(nc) <= dim W_pos + 4 + 2 sum s_f - s_6 = F(P; e1). QED (a)

Named relations (they span the relation space once (b) holds, by the dimension count above):
* (Z) final word k, 24 <= k < kb, is zero on U.
* (L1) sum_{l'} e1[l'] (level-1 lane l' of q) = sum_k V_q(k) (final word k).
* (D6) as above.
* (S) for every c with sum_q c_q V_q = 0 on K and every lane l': sum_q c_q (lane l' of q) = 0 on U.
  8 d1 relations, of which d1 combinations (weights e1 over the lanes) lie in the span of (L1): 7 d1 new.
* (X) for every a with sum_p a_p x_p (x) V'_p = sum_q t_q (x) V_q + e1 (x) h (t_q in F^8, h in F^K):
  sum_p a_p sum_l e0[l] (lane l of level-0 row p) = sum_q sum_{l'} t_q[l'] (lane l' of q) + sum_k h(k) (final word k).
  dx relations. Each is an identity for every vector of F^U: it never involves the data.

### 3.2 Completeness for N >= 2^16 (proof of (b))

Lemma 4.4 of `cv-rank.md` (re-proved): let f_k(zeta), k in K, be nonzero polynomials of pairwise distinct
degrees over a field E and W a proper subspace of E'^K, E' an extension of E not containing zeta; then
(f_k(zeta))_k is not in W (x) E'(zeta). Proof: a nonzero functional lam vanishing on W gives
sum_k lam_k f_k(zeta), a nonzero polynomial because the f_k are linearly independent over E'. QED

Step 1 (room). The block slices of the n_pts challenge points are X_{c_i k}(zeta_i) with c_i >= 1 and
zeta_i = z_i, z_i^8 or z_i^16; as polynomials in z_i their degrees are pairwise distinct in k. The points
are independent transcendentals. Adding them one at a time to P_K with Lemma 4.4 (the span so far has
dimension <= dim P_K + n_pts - 1 < |K|): generically the n_pts slices b_i are linearly independent modulo P_K.

Step 2. Write every challenge row as u (x) b_i with u in F^128 = F^16 (x) F^8 (section 1). Suppose a
combination of challenge rows lies in W_pos: sum_i U_i (x) b_i in W_pos with U_i in the span of the (one or
two) lane vectors of point i. Let phi be a functional on F^128 with phi(e0 (x) e1) = 0. (phi (x) id) maps
W_pos into P_K (level-0: phi(delta_l (x) x_p) V'_p; level-1: phi(e0 (x) delta_l') V_q; final words: 0). So
sum_i phi(U_i) b_i in P_K, and by step 1 phi(U_i) = 0 for all i and all such phi: U_i in F (e0 (x) e1).

Step 3. For generic challenges, the span of the lane vectors of a point meets F (e0 (x) e1) only in 0,
except at fold 6 where it meets it in the line of (D6):
* header: h_z (x) X_.(z^16) with h_z = (1,z) (x) (1,z^2) (x) (1,z^4) (x) (1,z^8); proportional to e0 (x) .. only if
  z^(2^g) = x_g/(1 + x_g): not for independent z, x_g.
* pins: e0 (x) X_.(z), X_.(z) = (1,S_0(z)) (x) (1,S_1(z)) (x) (1,S_2(z)); proportional to e1 only if
  S_b(z) = x_{4+b}/(1 + x_{4+b}).
* fold f <= 2: the F^16 factor of both rows contains the factor (1, S_j(z)) (or (1, z^(2^j)) for fold 0) on a bit above f; fold 3:
  the F^16 factor is eq_3 (x) (a, b) on bit 3, which can be e0, but then the F^8 factor is X_.(z), not
  proportional to e1; fold 4: F^8 factor (a,b) (x) (1,S_0(z)) (x) (1,S_1(z)); fold 5: eps_4 (x) (a,b) (x) (1,S_0(z)).
  In each case the two rows of a pair have disjoint supports (bit_f = 0 / 1), so they are independent.
* fold 6: F^8 factor eps_4 (x) eps_5 (x) (a, b): equal to a multiple of e1 iff (a,b) is a multiple of eps_6.
So U_i = 0 for the points not of fold 6 and U_i = c_i (D6-combination) for fold 6: the relations among
challenge rows modulo W_pos are exactly (D6). With 3.1: generic rank = dim W_pos + 4 + 2 sum s_f - s_6 at any
point where also rx(P; e1) = rx(P) (two non-empty Zariski-open conditions on an affine space). QED (b)

The same proof on F^N (K = [0,nb), nb >= 512). There r1 = Q1 always ((B1): Q1 <= nb distinct points).

### 3.3 N = 2^13

What survives (PROVED for every P): let phi be a functional on F^16 with phi(e0) = 0. (phi (x) id) kills
every row of the form e0 (x) g and maps F^16 (x) R0 onto R0 (word functions). The 22 challenge points of the
header and folds 0..3 have word slices X_{c' a}(zeta) of pairwise distinct degrees on the 424 words of K, and
dim R0 + 22 = 80 <= 424: by Lemma 4.4 they are independent modulo R0, so in any relation the F^16 parts of
these points are multiples of e0; generically that forces 0 for the header and folds 0, 1, 2 and the
fold-3 combination e0 (x) X_.(z) (word function X_a(z)). The relation then lives in the word space F^8 (x) F^K
modulo R_pos := R0 + G1, dim R_pos = |K| + 7 r1 + rx <= 342; the 5 fold-3 word functions and the 2 pins are
X_a(z), entries of distinct degrees, and are added by Lemma 4.4 (dimension stays < 424).
What is missing: the 30 rows of folds 4, 5, 6 (25 expected independent). A pair of fold 4 is
([a even] X_{a>>1}(z), [a odd] X_{a>>1}(z)): each row has entries of distinct degrees on its support only,
and the dimension count (342 + 7 + 25 = 374 < 424) does not exclude that the span so far contains, e.g., all
vectors supported on even words. I have no argument for every P. **OPEN** (general P, N = 2^13).
COMPUTED: rank_U(nc) = F(P; e1) in every one of the N = 2^13 instances of section 8.2 (random and
adversarial). Since (a) is proved, each such computation certifies equality for its P:
rank at one point <= generic rank <= F(P), and F(P; e1*) <= F(P).
Theorem SZ'' does not use completeness.

---------------------------------------------------------------------------------------------------
## 4. Which sets are special: closed forms and probabilities

### 4.1 Lemma D (decoupling by length; PROVED)

Let T be a family of level-0 classes and level-1 positions, all of length <= 4 (tiny). Any linear relation
sum a_i (slice_i) = 0 on blocks [0,16) splits into one relation per length. Proof: let L be the largest
length present. On the top half [2^(L-1), 2^L) the slices of smaller length vanish, and a slice of length
L is (v, v): the relation restricted to the top half is a relation among the half-vectors v, hence among
the full vectors of length L; subtract and induct. QED. The same holds with coefficients in Fbar (the
Khatri-Rao version). Consequences (tiny positions):
* the level-1 slices of length L are the evaluations of X_0 .. X_{2^(L-1) - 1} at distinct points:
  independent (B1); so tiny level-1 positions never lower r1;
* the class slices of length L are (x)_{b < L-1} (1, S_{3+b}(alpha)); S_{3+b} = S'_b o S_3 for the tower over
  S_3(span), so they are evaluations of a basis at the 2^(L-1) distinct values S_3(alpha_c): independent;
* the two families of length L span the SAME space {(v, v)} when all 2^(L-1) members are present.

### 4.2 Proposition F (tower-bottom families F_L; PROVED for every L <= kappa)

If all 2^(L-1) level-1 positions of length L are opened (L = 0: q = 0; L = 1: q = 1; L = 2: q = 2, 3; ..), then
for every opened level-0 position p whose class has length L (L = 0: p < 8; L = 1: 8 <= p < 16;
L = 2: 16 <= p < 32; ..: 2^(L+2) <= p < 2^(L+3)), V'_p lies in L1(P): xbar_p (x) V'_p = 0 in the quotient, and

    e0-fold of level-0 row p  =  sum_{q of length L} sum_{l'} t_q[l'] (lane l' of row q),   t_q = c_q x_p,

where V'_p = sum_q c_q V_q. One identity (X) per such position; no final word and no data involved.
Proof: V'_c = (v', v') and the 2^(L-1) vectors V_q = (v_q, v_q) with {v_q} a basis of F^(2^(L-1)) (4.1); the
identity holds on all blocks (both sides vanish beyond 2^L), hence on F^N and on F^U. QED
L = 0, 1 is "L4" (V'_0 = delta_0 = V_0, V'_1 = (1,1,0,..) = V_1; constants S_3(x^3) = 1 = S_0(1)).
`km consts`: classes 2, 3 have S_3 = 0x116, 0x117 and S_4 = 1; V_2 = (1, x, 1, x), V_3 = (1, x+1, 1, x+1).

Converse for single coincidences (COMPUTED, exhaustive, `km2 coinc`): for L = 1..4, every subset J of
the level-1 positions of length L and every class c of length L: V'_c is in span(J) only if J is the full
set (2 / 8 / 64 / 2,048 pairs (J, c) tested; 1 / 2 / 4 / 8 hits, all with J full); no relation between two
classes of the same length modulo a proper J (L = 2, 3, 4).

Exact probabilities (uniform distinct positions; `probs.py`, exact rational arithmetic):

| event | N = 2^13 | N = 2^16 | N = 2^17 |
|---|---|---|---|
| F_0 u F_1 (L4) | 2^-11.133 | 2^-20.945 | 2^-22.945 |
| F_2 (q = 2 and 3, some p in [16,32)) | 2^-19.17 | 2^-33.19 | 2^-36.19 |
| F_3 (q = 4..7, some p in [32,64)) | 2^-34.39 | 2^-56.85 | 2^-61.85 |
| F_4 (q = 8..15, some p in [64,128)) | 2^-66.42 | 2^-105.89 | 2^-114.89 |
| some full level-0 octet (union bound) | <= 2^-47.86 | <= 2^-88.16 | <= 2^-95.16 |

These are far above 2^-106: they must be handled, not excluded. They are handled: Theorem K (a) and
Theorem SZ'' hold for every P.

### 4.3 Proposition O (octets and the big part; PROVED under H*)

Split P into the tiny part and the big part (level-1 positions >= 16, level-0 classes >= 16);
K' := K \ [0,16). Hypothesis **H\*(P)**: on K', (1) the big level-1 slices are independent, and (2) the
rank of { xbar_p (x) V'_p : p big } modulo Fbar (x) span{ V_q : q big } is the sum over big classes of
min(n_c, 7) (n_c = number of opened positions of class c). Then, for generic e1,

    r1(P) = Q1,        rx(P) = rx_tiny + sum_{big classes c} min(n_c, 7),

rx_tiny := the invariant of the tiny part computed on the 16 blocks [0,16) (it decouples further by
length, Lemma D). Proof: tiny slices vanish on K'. A relation restricted to K' is a relation of the big
system; the relations sum_{p in c} a_p xbar_p = 0 (per class) are relations, of total dimension
sum (n_c - min(n_c,7)) for generic e1 (the eight x_p of a class are a basis of F^8, and for e1 with all
coordinates nonzero in each of these bases any 7 of the xbar_p are independent); by (2) there are no
others, so sum_{p in c} a_p xbar_p = 0 for each big class, then the level-1 side vanishes on K' and (1)
gives zero coefficients for the big level-1 positions. What remains is a relation of the tiny part,
supported on [0,16). r1: block-triangular (tiny level-1 slices independent by 4.1, supported in [0,16)). QED

So under H*: dx = (number of opened positions in classes of F_L-type, counted by rx_tiny) +
sum over big classes of max(0, n_c - 7): a full octet costs 1.
H* is itself a small exact computation. Its conclusion holds in all 33,000 honest sets of 8.1 (3,000 per
geometry incl. F^N: predicted and computed (r1, rx) agree); in the 1,200,000 honest sets at N = 2^13 the
cruder form "F_0 / F_1 plus octets" explains all but two sets, which are F_2. H* fails for sets with many
low non-tiny positions (family 5 below: all positions below 2^j, j about 6..10; also complete families
F_L with L >= 5): then slices of length 5..log2(kb) see only the 24 pad blocks and
r1, rx are whatever the 24-dimensional computation gives (e.g. d1 = 4, dx = 38 for the 38 + 28 lowest
positions at 30,916: 28 level-1 slices live on the 24 pad blocks, and F_0..F_4 are all complete). For such sets I give no closed form: (r1, rx) are the definition of section 2.
Probability of the first such event: >= 9 level-1 positions below 32: 2^-48.7 / 2^-87.1 / 2^-96.1; >= 25: < 2^-195.

---------------------------------------------------------------------------------------------------
## 5. Running the rank theorem relative to the kernel

### 5.1 Audit of the chain (READ; position-agnostic)

`cv-rank.md` proves, for data 30,916: on the good event, rank(T restricted to Sigma(pi)) = rank_U(T), with T
the row space of the nc rows on U, "whatever rank_U(T) is" (its section 1, last bullet). I re-read where
the position sets enter:
* (A), (A7), Lemma S1: level-0 word slices X_a(alpha_p) on an initial segment of pad words: independent
  for EVERY set of Q0 distinct positions ((B1), as in 3.1 (i)); the challenge columns are added by Lemma 4.4.
  Nonzero polynomial conditions for every P.
* (B*)(S'): the 42 challenge block slices independent modulo P on S', |S'| = 108 >= 66 + 42: Lemma 4.4,
  for every P (the same room as 3.2).
* Theorem M: uses P only through "e in P, e = 0 on K_U \ B, |B| < d_pos  =>  e = 0 on K_U".
* Proposition C, Theorem R+ (scales): statements about a row space of given rank k = rank_U(T); the degree
  bounds use k <= 1,437 only.
None of these uses rank_U(T) = generic, r1 = Q1 or rx = Q0. So the theorem is already "relative to the
kernel": for a special P the conclusion is rank(V_nc G) = rank_U(nc) = F(P) (Theorem K), and with the claim
chain rank(V G) = F(P) + 13. **No new positional lemma is created by the special families**; the only
positional input remains d_pos. (I did not re-prove the chain; this is an audit of its hypotheses.)
COMPUTED support: in every instance of section 8.2, rank(V_nc G) = rank_U(nc) and rank(V_0 G) = rank_U(nc) + 13,
including d1 up to 8 and dx up to 58 (N = 2^13), d1 = 4 and dx = 38 (N = 2^16, 2^17).

### 5.2 Lemma LP (low positions drop out of the positional distance; PROVED)

P := span of all slices on K_U; P_low := span of the low ones (zero on every mixed block); P_big := span of
the others. d_pos(P) := min{ |B| : B mixed blocks, some e in P nonzero on K_U and zero on K_U \ B }.
d_mix(P) := min{ number of mixed blocks where e != 0 : e in P_big, e != 0 somewhere on the mixed blocks }
(the minimum distance of the code P restricted to the mixed blocks; it depends on the big positions only).

**Lemma LP.** (1) d_pos(P) >= d_mix(P) for every P. (2) Exactly:
d_pos(P) = min{ wt_mixed(e) : e in P_big, e != 0 on mixed, e restricted to [0,24) in P_low restricted to [0,24) }.
(3) Theorem M of `cv-rank.md` holds verbatim with t(pi) < min(d_mix, 8) in place of min(d_pos, 8).
Proof. (2): e = e_low + e_big vanishing on K_U \ B (B mixed) vanishes on the pads: e_big = e_low there, and
e = e_big on mixed blocks; if e_big = 0 on mixed then e = 0 on K_U. Conversely such an e_big gives
e := e_big + e_low. (1) follows (drop the pad condition). (3): in the proof of Theorem M, e_psi in P
vanishes on S = K_U \ B with B mixed, |B| <= t < d_mix; its restriction to the mixed blocks is that of an
element of P_big of weight < d_mix, hence 0; with e_psi = 0 on the pads, e_psi = 0 on K_U. QED

Consequences.
* All positions of F_0 .. F_4, all tiny positions, and at each geometry every position with 2^len <= kb
  are low: they do not enter d_mix. Adding them to a position set can lower d_pos (through the pad
  condition in (2)) but never below d_mix of the remaining positions.
* What Theorem M needs is therefore a statement about the big positions alone. This is the SAME open
  statement as in the main line ("d_pos >= 7 for every position set", `cv-rank.md` 5.4), in the slightly
  stronger form d_mix >= d (d_mix <= d_pos). I did not improve it: cross-family independence of the two
  towers on the mixed blocks for high positions is a statement about fixed field constants that I can
  neither prove nor enumerate. **OPEN (main-line gap, not specific to special sets).**
* For the three other data sizes of N = 2^16 (`cv-rank.md` section 8, d_sel) and for N = 2^13 / 2^17 the
  same remark applies to whatever positional quantity the main line uses there: low positions vanish on
  the mixed blocks and enter only through pad blocks.

### 5.3 What the special sets change, summary

rank_U(nc) drops by 7 d1 + dx (Theorem K); K_id gains exactly the identities (S), (X), which are
identities on all of F^U (indeed on F^N) and contain no data; the claim relation is untouched. (CV) is the
statement rank(V_q G) = rank_M(nc) + 13 with the actual rank_M(nc): section 6.

---------------------------------------------------------------------------------------------------
## 6. Statement (O'') and Theorem SZ''

### 6.1 Definitions

V_q: the n x N matrix of all view rows (nc rows, not depending on q, and the 14 coefficient rows) for the
claim vector q in F^A; G = G(pi, s): N x 3072, linear in the scales; iota: F^A -> F^N the data embedding.
An honest view is V_q iota(D) + V_q G r, r uniform.

**(CV)(pi, s, ch, P; q)**: every lam in leftker(V_q G) satisfies lam V_q iota(D) = 0 for all D with <q, D> = 0.
(Equivalently rank(V_q G) = rank[ V_q G | V_q iota B_q ], B_q a basis of the hyperplane <q, .> = 0; for q = 0,
B_0 = identity. Then the view is uniform on a coset determined by the public claim value.)

rank_M(nc)(pi, s, ch, P) := rank[ V_nc G | V_nc iota ] = rank of the nc rows on M(pi, s).
rho_M(pi, P) := its generic value over F(s, ch). rho_U(P) := generic rank_U(nc) (= F(P) under Theorem K (b)).
rho_M <= rho_U <= F(P).

INHERITED (claim chain, `cv-rank.md` section 1 / `r3k-rederive.md` 5.1; valid for all challenge values and
all q): there is lam_claim with coefficient 1 on the coefficient row c0_6, supported on the 14 coefficient
rows and nc rows, with lam_claim V_q = c_ext ext_s(q) on F^N, ext_s(q) G = 0 and ext_s(q) iota(D) = <q, D>.
INHERITED (`clearview.md` 5.3, READ in `beep/mod.rs`): V_q = V_0 + gamma_0 (matrix depending on q, s, ch), in
the coefficient rows only; V_0 does not involve gamma_0; every entry of V_q G is a polynomial in (s, ch);
every minor of V_q G has total degree <= D = 216,676 / 1,828,066 / 3,678,448 (N = 2^13 / 2^16 / 2^17).

### 6.2 Lemma U (pointwise; PROVED given the claim chain)

For all (pi, s, ch, P, q):
(1) rank(V_q G) <= rank(V_nc G) + 13 <= rank_M(nc) + 13.
(2) If rank(V_q G) = rank_M(nc) + 13 then (CV) holds.
Proof. K' := { lam supported on nc rows : lam V_nc G = 0 } and K_M := { lam on nc rows : lam V_nc = 0 on M },
K_M in K', dim K' = n_nc - rank(V_nc G), dim K_M = n_nc - rank_M(nc). lam_claim is in leftker(V_q G) and not
in K' (coefficient 1 on c0_6), so dim leftker(V_q G) >= dim K' + 1, i.e. rank(V_q G) <= (n_nc + 14) -
(n_nc - rank(V_nc G)) - 1 = rank(V_nc G) + 13; and rank(V_nc G) <= rank_M(nc) (G(F^3072) in M). (2): equality
forces rank(V_nc G) = rank_M(nc), so K' = K_M, and leftker(V_q G) = K_M (+) F lam_claim. For lam in K_M:
lam V_q iota(D) = lam V_nc iota(D) = 0. For lam_claim: c_ext <q, D>, zero when <q, D> = 0. QED

Remark. No "one more 2^-128 event" is needed: lam_claim is independent of the nc-only relations because of
its coefficient on c0_6, for all challenge values (the (D + 1) of `clearview.md` 5.3 is conservative).

### 6.3 The statement

**(O'')(pi, P)**: the generic rank over F(s, ch) of V_0 G equals rho_M(pi, P) + 13.

**(O'')** (the obstruction): for the mixer of `Layout::visit` with a uniform seed and the position sets
of the transcript, (O'')(pi, P) holds outside probability eps_O''.

Explicit form. By Lemma U and rho_M <= rho_U <= F(P): generic rank(V_0 G) <= F(P) + 13 always, and

    generic rank(V_0 G) = F(P) + 13 = C + 15 Q0 + |K_U| + 7 r1(P) + rx(P) + 13      (O''-explicit)

implies (O'')(pi, P) (and rho_M = rho_U = F(P)). (O''-explicit) is what the chain of `cv-rank.md` proves on
its good event and what every computation of section 8 shows. For general-position P it reads n - k*.
The difference to (O') of `clearview.md` 5.4: the same sentence, now with rho_M given as an explicit
function of the position pattern for every P (Theorem K), a proof of the general form (6.4) with the
exact definition of (CV), and certificates (6.5).

### 6.4 Theorem SZ''

**Theorem SZ''.** Fix a geometry, pi and P (arbitrary position sets). Assume (O'')(pi, P). Then for EVERY
q in F^A, with the scales uniform on F \ {0} and the opening's challenges uniform on F (x_0 on F \ {0}),
independent of each other and of (pi, P, q):

    Pr_{s, ch}[ (CV)(pi, s, ch, P; q) fails ] <= D / (2^128 - 1)
    (D as in 6.1: about 2^-110.3 / 2^-107.2 / 2^-106.2 for N = 2^13 / 2^16 / 2^17).

Proof. rho := rho_M + 13. By (O'')(pi, P) some rho x rho minor of V_0 G, rows R, columns C, is a nonzero
polynomial Phi_0(s, ch); it does not involve gamma_0. Let Phi_q be the minor of V_q G on the same R, C: a
polynomial in (s, ch) of total degree <= D, and Phi_q restricted to gamma_0 = 0 equals Phi_0 (V_q = V_0 at
gamma_0 = 0, identically in the other variables). So Phi_q is not the zero polynomial. At every point with
Phi_q != 0: rank(V_q G) >= rho_M + 13 >= rank_M(nc) + 13 (a rank at a point is at most the generic rank:
rank_M(nc) is the rank of a matrix with polynomial entries); with Lemma U (1), rank(V_q G) = rank_M(nc) + 13,
and Lemma U (2) gives (CV). Schwartz-Zippel on sets of size >= 2^128 - 1: Pr[Phi_q = 0] <= D/(2^128 - 1). QED

Hypotheses, named: (H-lin) the view is the stated linear map; the claim chain (INHERITED); the degree
bound D (INHERITED; a rho-minor has degree at most the row-degree sum bounding the (n - k*)-minor since
rho <= n - k*); product experiment: scales and opening challenges uniform and independent of (pi, P, q)
(INHERITED Proposition IND, (H-noread)). Policy parameters: PAD_WORDS = 3072; Q0 / Q1 and s_f of section 1.

Corollary. eps_CV <= eps_O'' + D/(2^128 - 1) for every q, with eps_O'' := Pr_{pi, P}[not (O'')(pi, P)]. No set
of positions is excluded; the L4 sets (probability 2^-11.1 / 2^-20.9 / 2^-22.9) satisfy (O'')(pi, P)
whenever the chain applies, with rho_M = generic - dx.

Partial converse (PROVED): if generic rank(V_nc G) < rho_M (the first way (O'')(pi, P) can fail), then for
generic (s, ch) there is lam on nc rows with lam V_nc G = 0 and lam V_nc iota != 0: for q = 0 (and for every q
not proportional to that functional) (CV) fails. So (O'') cannot be weakened on the nc part.

### 6.5 Certificates

**Proposition C1 (deterministic, one-sided; PROVED).** If at ONE point (s*, ch*) (x_g not in {0,1})
rank(V_0 G) = F(P; e1*) + 13 and F(P; e1*) = F(P), then (O''-explicit) and hence (O'')(pi, P) hold.
Proof: rank at a point <= generic rank(V_0 G) <= rho_M + 13 <= F(P) + 13. QED
F(P; e1*) = F(P) is automatic when rx(P; e1*) equals a proved upper bound of rx(P): e.g. rx = Q0 (then also
general position), or Q0 minus the number of positions in the identities of Proposition F.

**Proposition C2 (Monte Carlo; PROVED).** Choose (s°, ch°) uniformly and compute a := rank(V_0 G) and
b := rank[ V_nc G | V_nc iota ] (or b := F(P; e1°)) at that point. If (O'')(pi, P) is false, then
Pr[a = b + 13] <= D/(2^128 - 1). Proof: if (O'') is false, a <= generic rank(V_0 G) <= rho_M + 12, so a = b + 13
needs b < rho_M (b < F(P) resp.), i.e. a fixed nonzero minor of degree <= D vanishes at the point. QED
This answers "how to certify the hypothesis for a non-general (pi, P)" (`clearview.md` 5.3, last sentence).

---------------------------------------------------------------------------------------------------
## 7. Exact constants (`km consts`, COMPUTED)

class 0: S_3 = 0 (V'_0 = delta_0); class 1: S_3 = 1; classes 2, 3: S_3 = 0x116, 0x117, S_4 = 1;
classes 4..7: S_3 = 0x1177c, 0x1177d, 0x1166a, 0x1166b, S_4 = 0x10116, 0x10117 (pairs), S_5 = 1.
Level 1: beta_q = from_bits(q), S_0(beta) = beta, S_1(beta) = beta^2 + beta, ..
Self-test of the field code: 5,000 products against a bit-serial reference, inverses, x^128 = 0x87,
S_i(x^i) = 1, S_i = 0 on span(1..x^(i-1)): 0 failures (re-run after every change of the elimination code).

---------------------------------------------------------------------------------------------------
## 8. Computations

Model `km.c` (own row model from the table of section 1; exact elimination over GF(2^128), pclmul / AVX-512).
`km inv`: (r1, rx) for a position set (random e1). `km full`: all nc rows on U (rank on a column sketch, see below), then V_0 G on all 3,072 pad columns for an **ideal mixer** (per final lane a uniform
injection of its mixed positions into the pads not congruent to the lane; uniform nonzero scales; this is
NOT `Layout::visit`), nc rows and the 14 coefficient rows from the weight recursion with q = 0.
"K = OK" means rank_U(nc) = F(P; e1) (Theorem K); "O = OK" means rank(V_nc G) = rank_U(nc) and
rank(V_0 G) = rank_U(nc) + 13 ((O''-explicit) at that point for that ideal pi).
rank_U(nc) is computed on a column sketch (the first 1,024 coordinates of U exactly plus nnc + 192 random
bucket sums of the others): a sketch can only lose rank, and (a) bounds from above, so "K = OK" is exact.

### 8.1 Invariants (r1, rx)

`km inv ks13 0 {11,12,13} 400000` (honest, N = 2^13, 1,200,000 sets):

| (d1, dx) | sets |
|---|---|
| (0, 0) | 1,199,440 |
| (0, 1) | 551 |
| (0, 2) | 9 |

560 non-generic = 2^-11.06 (predicted 2^-11.133 + 2^-19.17: 536.5 expected, sigma 23). 558 of them are
exactly F_0 / F_1 (dx = number of level-0 positions in the complete families); the other 2 are F_2
(positions 21 and 31 with q = 2, 3 both opened; 2.0 expected). No other deficit; d1 = 0 always.

`km2 inv <geom> <fam> 31 <count>` for the 8 circuits and full13 / full16 / full17, families 0..16
(3,000 honest + 200 per adversarial family, 2 for the deterministic families 7 and 10: 5,804 sets per
geometry, 63,844 in all). Honest: 2^16 and 2^17 circuits and F^N: 3,000 / 3,000 generic everywhere; ks13 and
full13: 2,999 (one F_0 / F_1 set each). The decoupled prediction of Proposition O (rx_tiny computed on 16
blocks, big classes min(n_c, 7), r1 = Q1) agrees with the directly computed (r1, rx) in every set of
families 0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 15, 16 at every geometry (0 exceptions), and disagrees only
in families 5 (all positions below a small power of two: 0 to 162 of 200 sets, depending on the geometry),
7 and 10 (lowest positions; 10 also on full13), where H* fails: slices of length >= 5 confined to the 24 pad
blocks, or complete families F_L with L >= 5 (not tiny). Lowest positions (family 7): (d1, dx) = (8, 58) at ks13,
(4, 38) at 30,916 / 34,525 / 51,931 / 69,332 / 100,656 / 114,581, (0, 38) at 62,280 (kb = 25) and on F^N.
Summary: `logs/invc_summary.txt`.

### 8.2 Full model: rank_U(nc), rank(V_nc G), rank(V_0 G)

`km full <geom> <fam> <seed> <count> 1`, **213 instances, all "K = OK" and "O = OK"**: in every one
rank_U(nc) = F(P; e1) = rank(V_nc G) and rank(V_0 G) = F(P; e1) + 13.

| geometry | instances | non-generic | max d1 | max dx | lowest F(P) (generic) | families |
|---|---|---|---|---|---|---|
| ks13 (2^13, 3,692) | 99 | 39 | 8 | 58 | 1,167 (1,281) | 0-9, 11-16 |
| js2 (2^16, 30,916) | 38 | 23 | 4 | 38 | 1,079 (1,145) | 0, 1, 3-9, 11, 12, 14 |
| orc (2^16, 34,525) | 8 | 5 | 0 | 6 | 1,167 (1,173) | 0, 3, 4 |
| sap (2^16, 51,931) | 8 | 5 | 0 | 5 | 1,304 (1,309) | 0, 3, 4 |
| pay1 (2^16, 62,280) | 22 | 10 | 0 | 38 | 1,352 (1,390) | 0, 3, 4, 5, 7, 8, 9 |
| k69 (2^17, 69,332) | 5 | 3 | 4 | 38 | 1,383 (1,449) | 0, 3, 7 |
| p100 (2^17, 100,656) | 4 | 2 | 0 | 2 | 1,692 (1,694) | 0, 3 |
| ksv (2^17, 114,581) | 9 | 6 | 4 | 38 | 1,737 (1,803) | 0, 1, 3, 4, 7 |
| full13 (F^N, 2^13) | 13 | 9 | 0 | 7 | 1,285 (1,292) | 0, 3, 4 |
| full16 (F^N, 2^16) | 5 | 3 | 0 | 4 | 1,387 (1,391) | 0, 4 |
| full17 (F^N, 2^17) | 2 | 2 | 0 | 5 | 1,902 (1,907) | 4 |

This is 213 exact full-rank verifications of Theorem K, not thousands: an instance costs 6 s (2^13) to
about 100 s (2^17) on the shared machine, and a first battery of 240 jobs was cut down. The thousands
are in 8.1 (invariants only). All lines: `logs/full_all.txt`.
An earlier run with a sketched pad matrix (`padexact = 0`) lost rank at ksv (1,677 instead of 1,803) because
the sketch had too few columns; all results above use the exact 3,072 pad columns.

### 8.3 Families (position generators; the rest of each set is uniform)

0 honest (uniform distinct). 1: one p < 8 and q = 0. 2: one p in [8,16) and q = 1. 3: several of F_0, F_1.
4: half of the positions uniform below a random power of two. 5: all positions below 2^j, j near
log2(Q) + {0..4}. 6: 1..4 full level-0 octets. 7: the Q0 + Q1 lowest positions. 8: up to 12 level-0
positions < 128 and up to 8 level-1 positions < 16. 9: random numbers of positions with class < nb, q < nb.
10: p = 8 i, q = i. 11: a full 32-coset of level-0 classes and q = 0..15. 12: classes 2 and 3 with q in
{2, 3}. 13: all level-0 positions < 128 and 16 level-1 positions < 16. 14: partial octets in low
classes, low level-1. 15: all level-1 positions < nb. 16: all level-0 classes < nb.
Geometries full13 / full16 / full17: kb = 24 (no zero region), i.e. the kernel on F^N.

### 8.4 Agreement with the executing prover (numbers of `cv-geoms.md` 4.2, 4.3; not re-run by me)

The executing prover's exact ranks rank(V G) for forced position sets (`cv-geoms.md` 4.2 / 4.3, real
`Layout::visit` mixer, five geometries) against F(P) + 13 from my invariants:

| variant there | ks13 | js2 | pay16 | k69 | ksv17 | my (d1, dx) | F(P) + 13 |
|---|---|---|---|---|---|---|---|
| honest | 1,294 | 1,158 | 1,403 | 1,462 | 1,816 | (0, 0) | same five numbers |
| low (both levels lowest) | 1,180 | 1,092 | 1,365 | 1,396 | 1,750 | (8,58) / (4,38) / (0,38) / (4,38) / (4,38) | 1,180 / 1,092 / 1,365 / 1,396 / 1,750 (also rank(V_0 G) of my full model, family 7) |
| low0 (level 0 lowest) | 1,287 | 1,154 | 1,399 | 1,458 | 1,812 | (0, 7) / (0, 4) x 4 (family 17: 7 resp. 4 full octets) | 1,287 / 1,154 / 1,399 / 1,458 / 1,812 |
| rnd7of8 + l1 (level 1 lowest) | 1,238 | 1,130 | 1,403 | 1,434 | 1,788 | (8, 0) / (4, 0) / (0, 0) / (4, 0) / (4, 0) (family 18) | 1,238 / 1,130 / 1,403 / 1,434 / 1,788 |

Every published number that I can map to a position set of mine is reproduced by generic - 7 d1 - dx + 13.
(At ks13 family 18 with uniform level-0 positions also shows dx = 1, 4 in two of three samples: tiny
level-0 positions meeting the complete families F_0..F_4; the variant of `cv-geoms.md` fixes level 0
differently.) The variants alias0, alias1, coset, fibre, block, octet, lo15of16 are not reproduced
here (I did not reconstruct their exact position sets).

---------------------------------------------------------------------------------------------------
## 9. Gaps

G1. Theorem K (b) at N = 2^13 for general P: OPEN (3.3). Proved: (a) for all P; completeness up to the
    30 rows of folds 4..6; equality certified for every computed P. Not needed by Theorem SZ''.
G2. Closed form of (r1, rx): PROVED only under H* (4.3) plus Proposition F; otherwise (r1, rx) are exact
    small computations. "F_L are the only tiny coincidences" is COMPUTED for single classes and pairs
    (L <= 4), not proved for arbitrary multi-class Khatri-Rao relations; Theorem K does not need it.
G3. eps_O'': nothing new proved. (O'')(pi, P) follows from the chain of `cv-rank.md` on its good event;
    the positional hypothesis is d_pos >= d, for which Lemma LP gives d_pos >= d_mix(big positions); a lower
    bound on d_mix / d_pos for EVERY position set remains the open main-line gap (fixed tower constants,
    cross-family independence on the mixed blocks). No probability bound for {d_pos < 7} either.
G4. The chain of `cv-rank.md` was audited for where P enters (5.1), not re-proved. It is written for
    data 30,916 (and section 8 there for the other N = 2^16 sizes); N = 2^13 and 2^17 are outside it.
G5. My model uses an ideal mixer and synthetic challenges, not `Layout::visit` and not the executing
    prover. Real-prover runs with forced F_L positions were not made by me (a harness variant was not
    built). Cross-check with the real prover only through the published numbers in 8.4.
G6. Inherited and not re-derived here: the claim chain (lam_claim), the degree bound D, Proposition IND.
G7. rho_M = rho_U is not proved in general (M is a proper subspace of F^U when the data does not fill the
    mixed blocks); it holds whenever (O''-explicit) holds, in particular in every instance of 8.2.

---------------------------------------------------------------------------------------------------
## 10. Files (`/tmp/claude-0/s/819529963963/scratchpad/rs/special/`)

* `gfs.h`: GF(2^128) arithmetic (pclmul), bit-serial reference, RNG.
* `km.c`: the model (modes selftest, consts, inv, full). `km2.c`: same plus the decoupled prediction of 4.3
  (`inv`), the coincidence enumeration (`coinc`) and families 17 (level 0 lowest), 18 (level 1 lowest). Build: `gcc -O3 -march=native -w -o km km.c -lm`.
* `probs.py`: exact probabilities of 4.2 / 4.3 (`logs/probs.log`).
* `mkjobs.py`, `jobs.txt`, `jobs2.txt`, `runjob.sh`, `invq.sh`: batteries.
* `logs/inv_ks13_honest_{11,12,13}.log` (3 x 400,000 honest sets, N = 2^13), `logs/invc_<geom>_f<fam>.log`
  and `logs/invc_summary.txt` (invariants, 11 geometries x 17 families), `logs/full_<geom>_f<fam>_s<seed>.log`
  and `logs/full_all.txt` (full model, 213 lines), `logs/coinc.log`, `logs/probs.log`.
