# (K0), proof attempt B: the "freshest source" route

Scope: the Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, the view T_0 at
gamma_0 = 0, ranks of functionals on F^U (notation of `formal/notes/row-condition.md` sections 2, 4, 7).
Not read: attempt A's notes. Nothing in the repo was changed. Scripts and logs:
`/tmp/claude-0/s/819529963963/scratchpad/k0/alt/` (`k0alt.c`, `bat.sh`, `deg.sh`, `bat.log`, `deg.log`,
`fullU.log`).

Status words: PROVED (complete argument below, every structural input cited to the code and checked by
exact computation), CHECKED (exact GF(2^128) computation on listed instances), ASSUMED (inherited
hypothesis).

---------------------------------------------------------------------------------------------------
## 0. Result

**Theorem K0 (PROVED, in the model D_int).** Fix ANY set of opened positions (37 level-0, 28 level-1).
There is an explicit event Bad in the challenges (binding points, DEEP points, fold challenges, batching
scalars), defined by the vanishing of explicit polynomials listed in section 5, such that

* outside Bad the 14 fold-coefficient rows of T_0 have rank >= 13 modulo the nc rows on F^U, hence
  exactly 13 and kappa_0 = 0 whenever the final-check relation of Lemma 4.2 of row-condition.md is
  nontrivial (gamma[0] of the last fold nonzero), and
* if the challenges are uniform field elements, mutually independent and independent of the positions
  (the D_int hypothesis of row-condition section 2; ASSUMED, not derived here), then

      Pr[Bad] <= 116,600 / 2^128 < 2^-111.1.

The bound is uniform over position sets: no position set is excluded.

**Proposition CE (PROVED; a counterexample to "(K0) for all challenges").** For every position set and
all batching scalars with gamma[0] of the last fold nonzero: if the two header binding points satisfy z_1 = z_2 or
z_1 z_2 = 1, then kappa_0 >= 1. So 2^-127 <= Pr[kappa_0 > 0] (about) and (K0) cannot be a statement
about positions alone. CHECKED: kappa_0 = 1 in both cases (`deg.log`, `fullU.log`).

So: 2^-127 (approx.) <= Pr[not K0] < 2^-111.1. With Corollary 6.2 of row-condition.md this makes the
"about 2^-98" level-0 bound unconditional in (K0) (the other hypotheses of that corollary are untouched
and not re-audited here).

Route: neither triangular in the message space nor a per-fold test-message construction. It is
(ii)+(i) of the task: Schwartz-Zippel in the batching scalars with an explicit witness specialisation,
which reduces (K0) to the linear independence modulo nc of 13 explicit "odd-half" functionals O_s; that
independence is proved dually by a two-stage slice argument (lanes, then blocks) of the lane-lemma type.

---------------------------------------------------------------------------------------------------
## 1. Rows, from the code

All line numbers are `crates/hinoki/src/pcs/beep/mod.rs` unless stated.

Notation. m_0 in F^N, N = 2^15; m_{f+1}[i] = (1+x_f) m_f[2i] + x_f m_f[2i+1] (`bind_low` l.742-747,
`interpolate` binary_field.rs l.373), f = 0..6; folds 0..3 are level 0, folds 4..6 level 1. Index of
m_0: j = 128k + 16l' + l (l in [16), l' in [8), k in [256)), word a = 8k + l'. eps_g := (1+x_g, x_g) in
F^2, never the zero vector. e0 := eps_0 (x) eps_1 (x) eps_2 (x) eps_3 in F^16 (bit g of l paired with x_g,
`equality_table` binary_field.rs l.377), e1 := eps_4 (x) eps_5 (x) eps_6 in F^8. A functional w on m_f
pulls back to m_0 as w[j >> f] * eq_f(j mod 2^f). X_i = novel basis polynomial (commitment.rs l.263-304):
X_i = prod of S_b over the set bits b of i, deg S_b = 2^b, so deg X_i = i, X_{u+v} = X_u X_v for disjoint
bit sets, X_1(z) = z, X_2(z) = z(z+1)/n_1.

nc rows (1,150 in the 8-lane form; the wire view has the same span, hall-review-algebra 2.2):

| row | code | weight on m_0 at (l, l', k) |
|---|---|---|
| header pin, point z (2) | l.265-271, 499-528, 797 | z^l * X_a(z^16) |
| DEEP fold 0, point z (6), even/odd | l.830, 837-850 | [l mod 2 = b] z^(l>>1) * X_a(z^8) |
| DEEP fold f = 1,2,3, point z (6,5,5), b = 0/1 | l.832, 837-850 | eq_f(l mod 2^f) [bit_f(l) = b] X_{l >> (f+1)}(z) * X_{2^(3-f) a}(z) |
| opened level-0 row p, lane l0 (37 x 16) | commitment.rs l.207-219 | [l = l0] X_a(alpha_p), alpha_p = from_bits(p) |
| level-1 pin, point z (2) | l.915-923 | e0(l) X_a(z) |
| DEEP fold f = 4,5,6 (5,5,5), b = 0/1 | l.832 | e0(l) eq_{f-4}(l' mod 2^(f-4)) [bit_{f-4}(l') = b] X_{l' >> (f-3)}(z) * X_{2^(6-f) k}(z) |
| opened level-1 row q, lane l'0 (28 x 8) | commitment.rs l.207-219 | e0(l) [l' = l'0] X_k(beta_q) |
| final word k0 (256) | l.900-901 | e0(l) e1(l') [k = k0] |

Weights w_f (l.782-810, 880-896, 983-997, with gamma[0] of l.801 set to 0): a *source* is a vector u_s
on m_{lvl(s)} that is added to the weights with its own batching scalar d_s:

| lvl | sources | u_s | number |
|---|---|---|---|
| 0 | header pins | X_i(z^16) z^j on 16i + j | 2 |
| 1 | DEEP points of fold 0 | X_i(z^8) z^j on 8i + j | 6 |
| 2, 3 | DEEP points of folds 1, 2 | basis.at(z) | 6, 5 |
| 4 | DEEP points of fold 3; level-1 pins; opened level-0 positions | basis.at(11, point) | 5; 2; 37 |
| 5, 6 | DEEP points of folds 4, 5 | basis.at(z) | 5, 5 |

(DEEP points of fold 6 enter only w_7.) With G_f := gamma[0] of l.880 for fold f (times gamma[0] of
l.983 for f = 3) and u_s^(f) := fold_{x_{f-1}} ... fold_{x_lvl} u_s,

    (1.1)   w_f = sum_{s : lvl(s) <= f} C_{s,f} u_s^(f),     C_{s,f} = d_s * prod_{lvl(s) <= f' < f} G_{f'}.

CHECKED as an exact vector identity for f = 0..6 in every run ("source decomposition").

Coefficient rows (l.851-859): c0_f = <even m_f, even w_f>, c1_f = <even m_f + odd m_f, even w_f + odd w_f>.

**Every source is an even/odd tensor at every level.** For s and f >= lvl(s): odd(u_s^(f)) = rho_{f,s} *
even(u_s^(f)) with rho = z for the interleaved sources (lvl 0, 1) at their own level and
rho_{f,s} = X_{2^(f-lvl)}(point) for basis.at sources (X_{2i+1} = X_1 X_{2i}; folding multiplies by the
scalar 1 + x + x rho and keeps the even half). Put T = even(u_s^(f)) and

    E_{f,s} = <even m_f, T>,  O_{f,s} = <odd m_f, T>,
    l_{f,s} = <m_f, u_s^(f)> = E + rho O,   kappa_{f,s} = <even m_f + odd m_f, even u + odd u> = (1+rho)(E+O).

Write O_s := O_{lvl(s),s}, rho_s := rho_{lvl(s),s}.

---------------------------------------------------------------------------------------------------
## 2. Reduction to 13 functionals O_s

Q := (functionals on F^U) / span(nc). Note that span(nc) does not depend on any batching scalar.

**Lemma 2.1 (identities; PROVED, and CHECKED as exact equalities of weight vectors on all 32,768
coordinates: 220 identities per run, 0 failures in every run).** For a source s of level f:

* (I0) l_{f,s} is in span(nc): it is the pin row itself (lvl 0; level-1 pins), or
  (1+x_{f-1}) E-row + x_{f-1} O-row of its DEEP point (l.883), or sum_l e0(l) (opened lane l) (l.968-971).
* (I1) l_{f+1,s} = A_s O_s + (1+x_f+x_f rho_s)(1+x_f) l_{f,s},  A_s := rho_s + x_f(1+x_f)(1+rho_s)^2.
* (I2) kappa_{f,s} = B_s O_s + (1+rho_s) l_{f,s},  B_s := (1+rho_s)^2.
* (I3) for f = 5, with rho6 := rho_{6,s} = X_2(z_s), D_s := x_6 + (1+x_6) rho6, c := 1+x_5+x_5 rho_s:
  D_s kappa_{6,s} = (1+rho6) l_{6,s} + c (1+rho6)^2 <m_7, even(even u_s)>; the last term is a
  combination of final words.

Proof. (I1): l_{f+1} = <fold m_f, fold u> = (1+x+x rho)((1+x)E + xO); substitute E = l_f + rho O and use
(1+x+x rho)((1+x) rho + x) = rho + x(1+x)(1+rho)^2. (I2): (1+rho)(E+O) = (1+rho)(l_f + (1+rho)O).
(I3): at level 6 the vector is c*(T6, rho6 T6); (x_6+(1+x_6)rho6)(E6+O6) + (E6 + rho6 O6)
= (1+rho6)((1+x_6)E6 + x_6 O6) = (1+rho6) <m_7, T6>. QED

So in Q: l_{f+1,s} = A_s O_s and kappa_{f,s} = B_s O_s for f = lvl(s), and D_s kappa_{6,s} =
(1+rho6) A_s O_s for lvl(s) = 5.

**Lemma 2.2 (PROVED).** Let L_f := <m_f, w_f>. Then L_0 = 0 in Q and
L_{f+1} = G_f (c0_f + x_f L_f + x_f(x_f+1) c1_f) in Q (l.873, 881-884, 985-987). Hence
span_Q(L_1..L_6, c1_0..c1_6) is contained in span_Q(coefficient rows), with no condition on the scalars.

Proof. h(x) = <fold_x m_f, fold_x w_f> = c0 + x(c1 + L_f) + x^2 c1 by expanding
(m0 + x(m0+m1))(w0 + x(w0+w1)) in characteristic 2; the rows added at l.895 / l.988-997 are nc rows on
m_{f+1}. QED

By (1.1), L_f = sum_s C_{s,f} l_{f,s} and c1_f = sum_s C_{s,f} kappa_{f,s}.

**Chosen sources.** S* = two DEEP sources at each of the levels 1, 2, 3, 4 (DEEP points of folds
0, 1, 2, 3), the two header pins (level 0), and three DEEP sources at level 5 (DEEP points of fold 4):
13 sources. (The model takes the first ones.)

**Proposition 2.3 (PROVED).** Fix positions, pins, DEEP points and fold challenges. Assume
* (O) the 13 functionals O_s, s in S*, are linearly independent in Q;
* (D2) for each level f = 0..4, with s, s' the two chosen sources: (rho_s + rho_s')(1 + rho_s rho_s') != 0;
* (D3) for the three chosen level-5 sources: D_s != 0 and
  det [ A_s D_s ; B_s D_s ; (1+rho6_s) A_s ]_{s} != 0 (3 x 3, columns indexed by s).

Then some minor of the matrix [basis of span_U(nc) ; 14 coefficient rows], using all nc basis rows and 13
coefficient rows, is a nonzero polynomial P_J in the batching scalars, of total degree <= 61. Hence for
uniform independent batching scalars, Pr[rank_U(coef mod nc) < 13] <= 61 / 2^128.

Proof. Witness point: all G_f = 1, d_s = lambda^lvl(s) for s in S*, d_s = 0 otherwise (also for the 37
query sources, the level-1 pins and the level-6 sources). In Q the 13 rows are then polynomials in lambda:

    L_{f+1} = lambda^f Lambda_f + lower,  c1_f = lambda^f K_f + lower   (f = 0..5),   c1_6 = lambda^5 K'_6 + lower,
    Lambda_f = sum_{s in S*, lvl = f} A_s O_s,  K_f = sum B_s O_s,  K'_6 = sum_{s in S*, lvl = 5} kappa_{6,s}

(the level-f sources enter L_{f+1}, c1_f first; l_{f,s} = 0 in Q for lvl(s) = f by (I0); (I1), (I2)).
The coefficient of lambda^35 (35 = 2(0+1+2+3+4) + 3*5) in any 13 x 13 minor of these rows (in coordinates
of Q) is the same minor of the 13 leading forms. The leading forms are independent in Q: for f <= 4,
(Lambda_f, K_f) is obtained from (O_s, O_s') by the matrix [[A_s, A_s'],[B_s, B_s']] of determinant
rho_s B_s' + rho_s' B_s = (rho_s + rho_s')(1 + rho_s rho_s'); for f = 5 by the 3 x 3 matrix of (D3)
divided by D_s columnwise (I3); and the O_s are independent by (O). So for all but <= 35 values of lambda
the 13 rows are independent in Q; |F| > 35, so there is a point gamma* in F^(scalars) at which, by
Lemma 2.2, rank_Q(coef) >= 13. The corresponding minor P_J is therefore not the zero polynomial.
Degree: the entries of w_f have degree <= 1, 2, 3, 4, 6, 7, 8 in the scalars for f = 0..6 (one more
batching per fold, two at the level change), the two rows of fold f are linear in w_f, nc rows are
constant: deg P_J <= 2(1+2+3+4+6+7+8) - 1 = 61. Rank <= 13 always holds when the G_f are nonzero
(Lemma 4.2 of row-condition), so the rank is exactly 13 there. QED

Semicontinuity remark. The subspace span_U(nc) is constant in the batching scalars, so "rank modulo nc"
is an ordinary matrix rank in those variables and is lower semicontinuous in them. Nothing is
specialised in the positions, DEEP points or fold challenges: for those the hypotheses (O), (D2), (D3)
are proved directly (section 3) under explicit non-vanishing conditions.

CHECKED: "leading forms ... rank 13 of 13" and "(K0) rank 13 of 14" in every non-degenerate run.

---------------------------------------------------------------------------------------------------
## 3. Independence of the O_s modulo nc (hypothesis (O))

Tensor forms. Every row is a sum of terms (lane vector in F^16) (x) (slice vector over words a), and the
slice vectors are (lane' vector in F^8) (x) (block-slice vector over k). CHECKED entrywise on all N
coordinates for every row below (207 forms per run, 0 failures). Write (1,t) for the vector (1, t) in F^2,
and sel for (1,0) (even) or (0,1) (odd).

Stage-1 data (lanes l; slice over a):

| point | slice vector v(a) | nc lane space Lambda | lane vector mu of O_s (s = this point's source) |
|---|---|---|---|
| header z (2) | X_a(z^16) | F * (1,z)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8) | (0,1)(x)(1,z^2)(x)(1,z^4)(x)(1,z^8)  [lvl 0] |
| fold-0 z (6) | X_a(z^8) | F^2 (x)(1,z)(x)(1,z^2)(x)(1,z^4) | eps_0 (x)(0,1)(x)(1,z^2)(x)(1,z^4)  [lvl 1] |
| fold-1 z (6) | X_{4a}(z) | eps_0 (x) F^2 (x)(1,X_1)(x)(1,X_2) | eps_0 (x) eps_1 (x)(0,1)(x)(1,X_2)  [lvl 2] |
| fold-2 z (5) | X_{2a}(z) | eps_0 (x) eps_1 (x) F^2 (x)(1,X_1) | eps_0 (x) eps_1 (x) eps_2 (x)(0,1)  [lvl 3] |
| fold-3 z (5) | X_a(z) | eps_0 (x) eps_1 (x) eps_2 (x) F^2  (contains e0) | none at stage 1 |
| opened p (37) | X_a(alpha_p) | all of F^16 | none |

Every other nc row, and O_s for lvl(s) >= 4, is e0 (x) (a functional of m_4).

Stage-2 data (lanes l'; slice over blocks k), for functionals of m_4:

| point | block slice b(k) | nc lane' space Lambda' | lane' vector mu' of O_s |
|---|---|---|---|
| stage-1 slice vectors: header; fold 0; fold 1; fold 2 | X_{8k}(z^16); X_{8k}(z^8); X_{32k}(z); X_{16k}(z) | (only via stage 1) lane' xi = (X_{l'}(z^16)); (X_{l'}(z^8)); (X_{4l'}(z)); (X_{2l'}(z)) | none |
| fold-3 z (5), level-1 pin z (2) | X_{8k}(z) | F * xi, xi = (1,X_1)(x)(1,X_2)(x)(1,X_4) (pin row; or via stage 1) | (0,1)(x)(1,X_2)(x)(1,X_4)  [lvl 4] |
| fold-4 z (5) | X_{4k}(z) | F^2 (x)(1,X_1)(x)(1,X_2) | eps_4 (x)(0,1)(x)(1,X_2)  [lvl 5] |
| fold-5 z (5) | X_{2k}(z) | eps_4 (x) F^2 (x)(1,X_1) | not used |
| fold-6 z (5) | X_k(z) | eps_4 (x) eps_5 (x) F^2 | not used |
| opened p (37); opened level-1 q (28) | X_{8k}(alpha_p); X_k(beta_q) | positional | none |

and the final words give e1 (x) h with h an arbitrary function of k.

That is 24 challenge slice vectors at stage 1 and 41 challenge block slices at stage 2
(24 + 2 pins + 15), matching dim D <= 62 - 1, dim D1 <= 108 - 2 of hall-review-algebra section 1.

Conditions (U has whole words and whole blocks: words A_U = [0,128) u [160,2048), blocks
K_U = [0,16) u [20,256)).

* (A) the 61 vectors (v_i(a))_{a<61} (24 challenge + 37 positional) are linearly independent.
* (B) on K' := the first 106 blocks of K_U (k in [0,16) u [20,110)): the 41 challenge block-slice
  vectors are linearly independent modulo P := span of the positional block slices restricted to K'
  (dim P <= 65, any value allowed).
* (C) for s in S* with point z: lvl 0: x_1 != (1+x_1) z^2;  lvl 1: x_2 != (1+x_2) z^2;
  lvl 2: x_3 != (1+x_3) X_2(z);  lvl 3: x_4 != (1+x_4) X_2(z);  lvl 4: x_5 != (1+x_5) X_2(z);
  lvl 5: x_6 != (1+x_6) X_2(z).

**Proposition 3.1 (PROVED).** Under (A), (B), (C) the 13 functionals O_s, s in S*, are linearly
independent modulo span(nc) on F^U. (The same proof with (C) for every DEEP/pin source of levels 0..5
gives independence of all 31 of them; CHECKED "+18" in every run with distinct points.)

Proof. Let sum_{s in S*} c_s O_s + nu = 0 on F^U with nu in span(nc).

Stage 1. Restrict to words in A_U; all 16 lanes of such a word are in U. Group by slice vector:

    sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) G = 0   on [16] x A_U,

lam_p in F^16, tau_i = lam_i + c_s mu_s with lam_i in Lambda_i (c_s mu_s present only for the source of
that slice, levels 0..3), G = (m_4-functional part of nu) + sum_{lvl(s) >= 4} c_s o_s as a vector over
A_U. By (A) the 61 vectors ev_p, v_i are independent on A_U (already on a < 61). Extend them to a basis of
F^(A_U) and expand G: comparing coefficients gives lam_p = t_p e0, tau_i = t_i e0 and, since e0 != 0,

    (3.1)  G = sum_p t_p ev_p + sum_i t_i v_i   on A_U.

Levels 0, 1, 2. tau_i = lam_i + c_s mu_s = t_i e0.
- lvl 0: lam_i + c mu = (lam(1,z) + c(0,1)) (x) tau', tau' = (1,z^2)(x)(1,z^4)(x)(1,z^8). If t_i != 0 then
  e0 = eps_0 (x) (eps_1 (x) eps_2 (x) eps_3) lies in F^2 (x) tau', which forces eps_1 proportional to (1,z^2),
  excluded by (C). So t_i = 0 and lam(1,z) + c(0,1) = 0, hence c_s = 0.
- lvl 1: lam_i + c mu = (y (x) (1,z) + c eps_0 (x) (0,1)) (x) r, r = (1,z^2)(x)(1,z^4), y in F^2. t_i != 0 forces
  eps_2 (x) eps_3 proportional to r, excluded by (C) (eps_2 not proportional to (1,z^2)). So
  y (x) (1,z) = c eps_0 (x) (0,1); two nonzero rank-one tensors are equal only if the second factors are
  proportional, and (1,z), (0,1) are not: c_s = 0.
- lvl 2: divide by eps_0: (y (x) (1,X_1) + c eps_1 (x) (0,1)) (x) (1,X_2) = t eps_1 (x) eps_2 (x) eps_3; (C) says eps_3
  is not proportional to (1,X_2(z)), so t = 0 and as before c_s = 0.
- lvl 3: no conclusion yet (here e0 always lies in Lambda_i + F mu); keep tau_i = t_i e0.

Stage 2. (3.1) is an identity between functionals of m_4 on the words of A_U, i.e. on [8] x K_U; restrict
to K'. Each v_i and ev_p is (lane' vector) (x) (block slice). Group by block slice and work modulo
F^8 (x) P (all positional terms, including t_p ev_p and the opened level-1 rows, die):

    sum_j tau'_j (x) b_j + e1 (x) h = 0   in F^8 (x) (F^K' / P).

By (B) the b_j are independent modulo P; expanding h as before gives tau'_j in F e1 for each of the 41.
- fold-2 z (lvl-3 source): tau' = t_i (X_{2l'}(z))_{l'} = t_i (1,X_2)(x)(1,X_4)(x)(1,X_8). In F e1 with
  t_i != 0 would force eps_4 proportional to (1, X_2(z)): excluded by (C). So t_i = 0, i.e.
  lam_i + c_s mu_s = 0 with mu_s = eps_0 eps_1 eps_2 (x) (0,1) not in Lambda_i = eps_0 eps_1 (x) F^2 (x) (1,X_1)
  ((0,1) is not proportional to (1,X_1)): c_s = 0.
- fold-3 z (lvl-4 source): tau' = t xi + c_s mu' = (t(1,X_1) + c_s(0,1)) (x) (1,X_2) (x) (1,X_4). A nonzero
  multiple of e1 would force eps_5 proportional to (1,X_2(z)): excluded by (C). So t = c_s = 0.
- fold-4 z (lvl-5 source): tau' = (y (x) (1,X_1) + c_s eps_4 (x) (0,1)) (x) (1,X_2); (C) (eps_6 not proportional to
  (1,X_2(z))) gives multiple 0 and then c_s = 0.
All c_s vanish. QED

Remarks. (1) The proof uses only the coordinates {all 16 lanes of words a < 61} u {one lane l with
e0(l) != 0 of every other word of the blocks K'}: 1,763 coordinates. CHECKED on exactly such a set
(`-cols 2`), on the same with all 252 blocks (`-cols 1`, 2,931 coordinates) and on all of U (`-cols 0`).
(2) Positional degeneracies (octets, aliases, cosets: rank of the positional block slices as low as 28
of 65 in the runs) are harmless because stage 2 works modulo P and stage 1 only needs the 37 opened
points alpha_p to be distinct field elements, which they always are.
(3) (C) is sharp where tested: forcing x_6 = X_2(z)/(1+X_2(z)) for a chosen level-5 point makes its O_s
fall into span(nc + others) ("13 chosen -> 12", `deg.log`, c5fail). For the level-6 sources O_s is always
in span(nc) (two independent nc combinations of E_6, O_6: the DEEP rows and the final message); this is
why three level-5 sources are needed and why K'_6 is read off (I3).

---------------------------------------------------------------------------------------------------
## 4. (A), (B), (C), (D) are generic for every position set

**Lemma 4.1 (PROVED).** Let S be a proper subspace of F^n and b(z) = (p_1(z), ..., p_n(z)) with p_i
polynomials of pairwise distinct degrees <= d < |F|. Then b(z) is not in S for some z in F.
Proof. Take phi != 0 vanishing on S; sum phi_i p_i is a nonzero polynomial of degree <= d. QED

(A). The 37 positional columns (X_a(alpha_p))_{a<61} are independent (deg X_a = a, distinct points:
the block a < 37 is an invertible generalised Vandermonde matrix). Add the 24 challenge columns one at a
time with Lemma 4.1 (entries X_{2^c a}(z^e), a < 61, have distinct degrees e 2^c a; the span so far has
dimension <= 60 < 61). So Delta_A := det of the 61 x 61 matrix is a nonzero polynomial in the 24 points,
of degree <= 2*960 + 6*480 + 6*240 + 5*120 + 5*60 = 7,140
(header z: X_a(z^16), 16*60; fold 0: X_a(z^8), 8*60; fold 1: X_{4a}; fold 2: X_{2a}; fold 3: X_a).

(B). Fix a basis of P (p <= 65 vectors of F^106, depending on positions only). Add the 41 challenge
block slices one at a time with Lemma 4.1 (entries X_{2^c k}(z^e), k in K', distinct degrees; the span
so far has dimension <= 65 + 40 = 105 < 106). So some (p+41)-minor M_B of [basis of P ; 41 challenge rows]
is a nonzero polynomial in the 41 points; each point occurs in one row, so
deg M_B <= sum of the row degrees with max k = 109:
header 2 * 128*109 + fold 0: 6 * 64*109 + level-1 pins 2 * 8*109 + fold 3: 5 * 8*109 + fold 1: 6 * 32*109
+ fold 2: 5 * 16*109 + fold 4: 5 * 4*109 + fold 5: 5 * 2*109 + fold 6: 5 * 109 = 109,327.
Which minor (which p + 41 of the 106 columns) depends on the position set; its existence does not.

(C), (D). 13 conditions (C), each a nonzero polynomial of degree <= 3 (39 in total). (D2): five
polynomials (rho + rho')(1 + rho rho') with rho = z (levels 0, 1) or X_1(z) = z (levels 2..4): degree 3
each (15). (D3): D_s != 0 is the level-5 condition (C); the determinant has degree <= 7 + 5 + 6 = 18 in
(z_1, z_2, z_3, x_5, x_6) and is a nonzero polynomial because it is nonzero at the challenges of every
run (e.g. seed 41: 6b5ce06fa4c496962b4e9655a7346ccf); it does not involve positions.

---------------------------------------------------------------------------------------------------
## 5. Proof of Theorem K0 and the count

Bad := {Delta_A = 0} u {M_B = 0} u {some (C) fails} u {some (D2) fails} u {(D3) det = 0} u {P_J = 0}.
Outside the first five events, Propositions 3.1 and 2.3 give a nonzero polynomial P_J of degree <= 61 in
the batching scalars; outside {P_J = 0} the coefficient rows have rank >= 13 modulo nc on F^U. The
rank is <= 13 by the final-check relation whenever that relation is nontrivial (its coefficient on c0_6
is G_6); this upper bound is Lemma 4.2 of row-condition.md and is not part of what is proved here.
Schwartz-Zippel, first in (pins, DEEP points, fold challenges) for the fixed position set, then in the
batching scalars conditionally on the rest:

    Pr[Bad] <= (7,140 + 109,327 + 39 + 15 + 18 + 61) / 2^128 = 116,600 / 2^128 < 2^-111.1.

Hypotheses used, all of them: (i) the row formulas of section 1 (code-derived, CHECKED entrywise);
(ii) every challenge entering the polynomials is a uniform element of F, they are mutually independent
and independent of the position sets (D_int; x_0, which is conditioned to be nonzero at l.867, does not
occur in any polynomial); (iii) the header binding points, which are H(root, seed) and not transcript
challenges (l.259-263), are treated as uniform and independent like the others, as in row-condition.md.
In the real Fiat-Shamir transcript the positions are sampled after the level-0 challenges and depend on
them through the hash; the statement above is for the idealised model only. NOT covered: (K_x), other
policies (the counts 61 and 106 and the degrees are profile-specific; the method is not), small data
sizes (only the shape of U changes: the proof needs words a < 61 and 106 nonzero blocks in U).

---------------------------------------------------------------------------------------------------
## 6. Proposition CE: where (K0) fails

Level 0 has exactly two sources and nothing below it. By (I0), (I2) and E = l + rho O:
c0_0 = sum_s d_s rho_s O_s and c1_0 = sum_s d_s (1+rho_s)^2 O_s in Q, rho_s = z_s (the header points).
If z_1 = z_2 or z_1 z_2 = 1 then (rho_1, rho_2) and ((1+rho_1)^2, (1+rho_2)^2) are proportional
(determinant (rho_1+rho_2)(1+rho_1 rho_2)), so c0_0 and c1_0 are linearly dependent in Q for all d. This
relation does not involve c0_6, while the final-check relation has coefficient G_6 on c0_6. With G_6 != 0
there are two independent relations among the 14 rows: rank <= 12, kappa_0 >= 1. The event has
probability (2^129 - 2) / 2^256, about 2^-127, for every position set.
CHECKED: z_2 = z_1: rank 12, pattern 10111111111110 (nc rank drops to 1112 as the two pin rows coincide);
z_2 = 1/z_1: rank 12, same pattern, nc rank 1113 (`deg.log`; the second also on all of U, `fullU.log`).

Other degenerate challenge settings tried (`deg.log`) did NOT lower the rank: x_6 in {0,1}, x_3 = 1,
x_0 = 1, each (C) condition violated for one chosen source, and DEEP-point coincidences at one fold
(only 1 or 2 distinct points among the points of fold 0, 1, 2, 3, 4, 5 or 6). In several of these the
hypotheses of section 2-3 fail (leading forms of rank 11 or 12) but the true rank stays 13: for levels
>= 1 the lower-order terms compensate. The conditions of Theorem K0 are sufficient, not necessary; only
the level-0 condition (D2) is shown necessary. No position set with kappa_0 > 0 exists outside Bad
(that is the theorem), and none was found inside it either.

---------------------------------------------------------------------------------------------------
## 7. Exact computations (`k0alt.c`; own row builder from the Rust, field code from `rk.c`)

Per run: nc rank on the column set; the source decomposition (1.1) (7 vector identities); Lemma 2.1
(220 vector identities on all N coordinates); tensor forms of section 3 (207, entrywise on all N
coordinates); (A) and (B) ranks; (C), (D) scalars; rank of the 13 chosen O_s modulo nc, then of the other
18 challenge-source O_s, then of the 37 query-source O_s; rank of the 13 leading forms; rank of the 14
coefficient rows modulo nc.

| runs | columns | result |
|---|---|---|
| 12 random seeds (101..112) | F-set, 2,931 | (K0) 13; chosen O_s 13; other challenge O_s +18; leading forms 13; all identities and tensor forms hold |
| 4 random seeds (201..204) | proof set, 1,763 | same (nc rank 967 on this set) |
| 15 exceptional position sets (the 10 of `batK.sh` plus: 0-36 with level-1 0-27; clustered runs 0-15, 32-47, 64-68 with level-1 0-7, 16-23, 32-43; the top 37 / top 28 positions; multiples of 8 with level-1 0-27; multiples of 2048 with multiples of 256) | F-set | same in all 15; nc rank down to 1076, positional block-slice rank down to 28 of 65; query-source O_s add between 0 and 36 |
| seeds 41, 21; 0-36 with 0-27; 8000-8007 | all of U, 32,256 | same (nc 1113, 1113, 1076, 1112) |
| degenerate challenges (section 6) | F-set; one on all of U | kappa_0 = 1 exactly in the two header-pin cases, 0 otherwise |

Logs: `bat.log` (31 runs), `deg.log` (23 runs), `fullU.log` (5 runs; produced by the binary before the
"tensor forms" and "source decomposition" checks were added, same row builder). The F-set is: all 16
lanes of words a < 61 and one pseudo-random lane of every other nonzero word. A rank computed on a subset
of U is a valid certificate of independence on U (a relation on U restricts), which is the direction
needed; the "in span(nc)" claims are checked as exact vector identities, not by rank.

---------------------------------------------------------------------------------------------------
## 8. What is and is not established

Established: Theorem K0 (kappa_0 = 0 outside an explicit challenge event of probability < 2^-111.1, for
every position set, in D_int); the stronger intermediate fact that the odd-half functionals O_s of all 31
DEEP/pin sources of levels 0..5 are independent modulo nc; Proposition CE (kappa_0 >= 1 on an explicit
event of probability about 2^-127).

Not established / caveats:
1. One author, no adversarial review. The proof is short; the places most worth a second reading are the
   lane tables of section 3 (CHECKED entrywise, but the proof of 3.1 relies on the list of nc row types
   being complete: section 1 table, 1,150 rows, count matches `view_count` + 28) and the leading-form
   argument of 2.3.
2. D_int independence is assumed (section 5, (ii), (iii)).
3. The degree 109,327 for (B) is an upper bound for one admissible minor; it could be lowered, which is
   irrelevant at this level.
4. (K_x), level 1, other profiles and small data are out of scope. The method (two more lanes of x as
   extra slices) looks applicable to (K_x) when ev_x is independent of the other slice vectors, but that
   is positional and was not attempted.
