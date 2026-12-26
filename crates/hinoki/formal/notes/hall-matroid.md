# hall-matroid: proof attempt B (matroid / random partition route) for Pr[not Hall]

Scope: paper mathematics plus exact computations with a modified copy of the earlier C model
(`/tmp/claude-0/s/819529963963/scratchpad/la/rank.c`, exact GF(2^128), exact novel basis, exact fold rule and
mixer structure; local PRNG instead of BLAKE2Xs / Fiat-Shamir). Nothing in the repo was modified.
Code read for this note: `pcs/beep/compact_mask.rs` (all), `pcs/beep/mod.rs` l.40-340 and 495-1005,
`pcs/commitment.rs` l.76-335 (`Code`, `evaluate_rows`, `NovelBasis`), `binary_field.rs` (`interpolate`,
`equality_table`). Prior notes read: `beta-research.md`, `attempt-linear-algebra.md` (in full), the head of the
rank-harness README. I did not re-read `zk-unsalted.md` and `synthesis.md` in full; where I rely on them
(distribution D_int, degree count 2^19.8) it is marked INHERITED.

Status words: **PROVED**, **CHECKED** (exact computation on sampled instances of the model), **OPEN**,
**INHERITED** (taken from an earlier note, not re-derived).

## 0. Bottom line

1. **Pr[not Hall] is still not bounded. I have no explicit bound, not even a weak one.** The attempt did not
   close; section 7 says exactly where and why.
2. What is new and proved:
   - **Theorem A** (certificate form with challenge specialisation). A row x is class H outside a
     Schwartz-Zippel event as soon as the matrix `[V G; R_x G]` has rank >= rho + 1 at *one* point
     (scales, challenges) of our choosing, rho = #view rows - #known identities. Scales may be set to 0, the
     batching scalar gamma_0 may be set to 0 (which removes q), fold challenges may be set to Boolean values.
     This disposes of the "gamma_0 q != 0" complication for the *lower* bound: no scale-free theory is needed.
   - **Theorem B** (support filtration at a Boolean fold point). If the 7 fold challenges are specialised to
     bits, the view becomes block triangular along a chain of 8 coordinate groups; 15 of the 16 level-0 lanes
     see nothing of level 1 or of the final message. All 290 - 252 = 38 surplus rows (the 38 known
     identities' worth) sit in the last block.
   - **Proposition C** (independence across level-0 lanes). The Boolean certificate for level-0 lane mu0 that
     keeps the other 15 lanes on their own pads depends on the pad selection pi only through the 8 final lanes
     congruent to mu0 mod 16. For the 16 choices of mu0 these are independent parts of pi.
   - **Lemma D** (exact form of the missing algebra). n evaluation functionals stay independent on a
     coefficient window with holes iff a small "remainder matrix" (rows = holes below n, columns = surviving
     indices >= n) has full row rank. **Lemma E** (class lemma): a Vandermonde-type separation of the points by
     cosets, and the explicit weight-64 dependency for two adjacent opened positions.
   - **Proposition G** (negative): a certificate that only uses the provable "prefix window" independence
     must keep about 600 prescribed pads away from about 370 pi-random pads, which happens with probability
     about e^-135. So the route "lane trick + windows + random matching" cannot give *any* bound by itself.
3. What is CHECKED (17 sampled (pi, Q) of Recovery size, A = 30,100):
   - at a Boolean fold point the pad-rank is still 1,126 and (2 full runs) every unopened row of both trees
     is still class H (one level-1 row lost one dimension, 6 instead of 7);
   - the rank stays 1,126 when the 15 other level-0 lanes may use **only their own pad coordinates**
     (17/17), and still when those lanes may use only the first 48 pads each, or a random half of their pads;
   - evaluation functionals on windows with 30-50% random holes: 0 failures in 80,000 trials when all
     positions are >= 128; the only failures seen (3 in 35,000) come with an opened position of very low index.
4. **The gap, in one sentence:** every certificate needs the 37 (resp. 28) row evaluations to stay independent
   on coefficient sets that the random pad selection punctures at unpredictable places, and the only
   independence I can prove is on un-punctured prefix windows (degree argument). The numerical evidence says the
   punctured statement is true with large margin; I cannot prove it, and I found no way around it inside the
   transversal/Rado framework.

## 1. Geometry used (Recovery: packed_log 15, lanes 16 / 8, final_lanes L = 128)

Word index j of m; level-0 lane mu = j mod 16, coefficient index i = j div 16 (i < 2048)
(`commitment.rs:211`, `coefficients.chunks_exact(lanes)`). Pads are the words j < 2048, i.e. the coefficients
i < 128 of every level-0 lane (128 pads per lane). After the 4 level-0 folds, m1 has 2,048 words,
level-1 lane lam' = j1 mod 8, coefficient k = j1 div 8 (k < 256); final word k = fold of block k (128 words).
A final lane lam = mu + 16 lam'. Mixed words are the blocks k >= first_block/128 (20 for A = 30,100).

`bind_low` (`mod.rs:742`): `new[i] = (1+x) old[2i] + x old[2i+1]`. Opened rows are evaluations
`sum_i X_i(alpha_p) m[16 i + mu]` at the domain point alpha_p = position p as a field element
(`evaluate_rows`), X_i the novel basis: `X_i = prod_{b in bits(i)} S_b / S_b(x^b)`, S_b vanishing exactly on
positions < 2^b (`commitment.rs:263-304`).

View rows (1,164): 592 level-0 row lanes, 224 level-1 row lanes, 256 final words, 2 header binding rows,
74 DEEP values (6,6,5,5 / 5,5,5 samples, two values each), 14 fold coefficients, 2 level-1 pins.
Known identities: 28 + 4 + 5 + 1 = 38 (attempt-linear-algebra 3.2), plus aliasing when applicable.
rho := 1,164 - 38 = 1,126 (no aliasing).

## 2. Theorem A: one good point suffices, for any q

Fix the combinatorial data c = (layout, pi, Q0, Q1) and q. Let theta = (scales s, gamma's, DEEP/pin/binding
points, fold challenges). Every entry of `V G` and `R_x G` is a polynomial in theta (INHERITED: total degree
of any minor <= 2^19.8, attempt-linear-algebra 3.6; I did not recount it).

**Theorem A. PROVED (given the inherited degree bound and D_int).** Let rho(c) = #rows - #identities that
hold for all theta (identities in m, plus the claim relation, which for q != 0 gives a pad-free functional and
for gamma_0 q = 0 is an identity; either way one more dependency on pad space). Then `rank V G(theta) <= rho`
for **every** theta. If for an unopened row x there is **one** point theta* (entries in F or in any
extension field, scales allowed to be 0, gamma_0 allowed to be 0, fold challenges allowed to be 0 or 1) with

    rank [V G ; R_x G](theta*) >= rho + 1,

then `Pr_theta[x is not class H] <= 2^19.8 / (2^128 - 1)`.
Proof. Some (rho+1)-minor of the extended matrix is a nonzero polynomial (it is nonzero at theta*). Where it
does not vanish, a' >= rho + 1 > rho >= a, i.e. x is class H. Schwartz-Zippel on the product grid. QED.

Consequences.
- `beta <= Pr_c[some non-identity unopened x has no such point] + 2^-90.6` (union over 196,543 rows).
  This is attempt-linear-algebra 3.6 with the freedom in theta* made explicit; relative to beta-research's
  Hall(omega) it trades 2^-99.4 for 2^-90.6 and in exchange lets the certificate choose the challenges.
- **gamma_0 q != 0.** The lower bound never needs the scale-free theory: theta* may put gamma_0 = 0 (then the
  view is scale-free and Theorem T / Rado applies: the best scale choice is a partial transversal), or it may
  keep q and simply evaluate the true matrix at scales that vanish off a transversal. The upper bound is the
  identity count and holds for all q. So q enters only through "no further identities exist", which is what
  rank >= rho + 1 at theta* certifies.
- What is *not* gained: rho must be the true generic view rank. If the view had an unknown extra identity
  for some c, no point theta* would exist for any x; that case is counted in the first term.

## 3. Theorem B: the Boolean fold point

Specialise the fold challenges to bits x_0..x_6 in {0,1} (legitimate for Theorem A; the protocol's
`x_0 != 0` rejection is irrelevant for a specialisation). Put beta_f = sum_{g<f} x_g 2^g, mu0 = beta_4,
lam0 = beta_7 = mu0 + 16 lam'0.

**Theorem B. PROVED.** At a Boolean fold point:
1. `m_f[i] = m[2^f i + beta_f]`: the f-fold message is a sub-sample. So m1 is level-0 lane mu0 verbatim,
   the final message is final lane lam0 verbatim (252 unit functionals and 4 zeros), and the level-1 row
   lanes are evaluations of the 8 sub-sequences k -> m[16(8k+lam') + mu0] of lane mu0.
2. Let U_f = {words = beta_f mod 2^f}, U_0 ⊃ U_1 ⊃ ... ⊃ U_7 = final lane lam0, Gamma_f = U_f \ U_{f+1}
   (f < 7), Gamma_7 = U_7. Gamma_0..Gamma_3 are 8, 4, 2, 1 whole level-0 lanes (all lanes except mu0);
   Gamma_4..Gamma_6 are 4, 2, 1 final lanes inside lane mu0. Every view row is supported in some U_f:
   - opened level-0 lane mu: lane mu (in Gamma_f for the f < 4 with mu in Gamma_f; U_4 for mu = mu0);
   - header binding rows: U_0;
   - DEEP values of fold f: the value with parity b is supported on words = beta_f + b 2^f mod 2^(f+1):
     the "wrong" one (b != x_f) inside Gamma_f, the "right" one inside U_{f+1};
   - fold coefficients of fold f: c0 on the even half of m_f, c1 on all of m_f, so both inside U_f;
   - level-1 pins and level-1 row lanes: U_4; final words: U_7.
3. Hence, with rows grouped by the largest f with support in U_f, the matrix is block triangular: rows of
   group f vanish on Gamma_g for g < f, and for every coordinate set Sigma

       rank(V|Sigma) >= sum_f rank( group-f rows restricted to Sigma ∩ Gamma_f ).

   Row counts by group for x = 0 (other bit patterns move one fold coefficient per fold):
   305, 162, 87, 49 (lane groups), 163, 68, 40 (final-lane groups inside lane mu0), 290 (final lane lam0).
   Sum 1,164. Group 7 has 290 rows on 252 nonzero coordinates: surplus 38 = the number of known identities.
Proof. Item 1 is `bind_low` at x in {0,1}. Item 2 is the pull-back of a functional of m_f (read off
`mod.rs:818-859` for DEEP and fold coefficients, 915-923 pins, 899-903 final, `evaluate_rows` for rows).
Item 3 is the rank inequality for block-triangular matrices. QED.

Caveat (found by hand, not machine-checked): the diagonal blocks need not have full row rank even when the
total does. With gamma_0 q = 0, c1 of fold 0 restricted to the wrong-parity lanes equals
`gamma_1 (1 + 1/z_1) pin_1 + gamma_2 (1 + 1/z_2) pin_2` restricted there (the header weights satisfy
`pin[2i+1] = z pin[2i]`), so one row of group 0 drops into group 1 after row reduction; similar proportionality
holds between c1 of fold f and the "right" DEEP values of fold f-1. The inequality in item 3 is therefore not
an equality row-count by row-count. I did not tabulate the reduced counts.

CHECKED (`rank2.c -boolx`): seed 100 / x = 0 / q = 0: pad-rank 1,126, every unopened level-0 row rank 2 of
T = 2 kernel samples, every unopened level-1 row d = 7. Seed 101 / x = 77 / q random: pad-rank 1,126, all
level-0 rows as before, level-1: 65,507 rows d = 7 and position 0 with d = 6 (an artefact of the Boolean
point at the all-pads row; still class H). So the Boolean point loses no view rank in these instances and is a
valid theta* for all rows simultaneously.

What Theorem B buys. The 15 lanes other than mu0 carry only their own 37 row evaluations and at most
about 50 dense rows in total, and they can do so on **pad coordinates only**, where every coordinate is its own
cluster. Everything pi-dependent is concentrated on lane mu0, which must supply the remaining rank
(CHECKED on one instance, q = 0: deleting all pads of the other lanes leaves rank 541 = 1,126 - 585, so the
other lanes carry 585 = 15 x 37 + 30 and lane mu0 can carry 541).

CHECKED restricted families (each is a lower bound on the best transversal, hence a valid certificate):

| restriction (seed 100, x = 0 unless said) | pad-rank |
|---|---|
| other 15 lanes: pads only, their mixed words unused (`-smode 1`), 17 instances (seeds 100, 300-315, 16 different Boolean points) | 1,126 in 17/17 |
| same, full row check (seed 100) | all unopened rows H (level 0: 2 of 2; level 1: d = 7) |
| other lanes: only pads i < 64, i < 48 | 1,126, 1,126 |
| other lanes: only pads i < 40 | 1,081 |
| other lanes: each pad kept with probability 0.7, 0.5, 0.4, 0.35 | 1,126, 1,126, 1,122, 1,097 |
| other lanes: pads i < 48, **and** lane mu0 may not use a cluster whose pad lies in such a window (`-smode 3`) | 1,045 |

The last line is the point of section 6: lane mu0 *must* take clusters inside the other lanes' windows (about
80 of them), so those lanes end up with punctured windows, and they still reach full rank (lines 3-5).
Windows of 48 are needed rather than 38-46 precisely because of the punctures.

## 4. Proposition C: 16 independent attempts in pi

Define Cert(mu0) for the data c: there are bits with beta_4 = mu0 such that at the Boolean point, with the
scales of all mixed words outside level-0 lane mu0 set to 0 and the remaining variables generic, the rank is
>= rho + 1 for every non-identity unopened x.

**Proposition C. PROVED (for pi uniform under the two mixer rules, final lanes independent).**
Cert(mu0) depends on pi only through its restriction to the words of level-0 lane mu0, i.e. to the 8 final
lanes = mu0 mod 16. `Layout::visit` draws the pads lane by lane (`compact_mask.rs:59-78`, a fresh partial
Fisher-Yates per final lane from consecutive XOF output), so for an ideal XOF these 16 restrictions are
independent, and

    Pr_pi[ no mu0 has Cert(mu0) | Q0, Q1, layout ]  =  prod_{mu0 < 16} Pr_pi[ not Cert(mu0) | Q0, Q1, layout ].

Proof. With those scales at 0 the matrix does not contain pi(pos) for any word outside lane mu0. QED.
(The `% remaining` reduction of a 64-bit value has bias < 2^-52 per draw; not otherwise accounted.)

Use. If one could prove `Pr_pi[not Cert(mu0) | Q] <= eps` for all Q outside an exceptional set E_Q, then
`Pr[not Hall-type certificate] <= Pr[E_Q] + eps^16`. Only the pi-part is amplified; a degeneracy of the opened
positions is common to all 16 attempts. **I could not prove any eps < 1.** Empirically 17/17 attempts
succeeded, which statistically only says eps < about 0.16 at 95% confidence. No bound is claimed.

## 5. The missing algebra, stated exactly

On a level-0 lane the 128 pad coefficients are the prefix window i < 128; the other lanes need their
n = 37 (38 with the row x) evaluations, plus a few dense rows, to be independent on the pads that remain after
lane mu0 has taken its clusters. So the question is: for distinct domain points alpha_1..alpha_n and a hole
set D ⊂ [0, W), are the functionals `ev_p = (X_i(alpha_p))_i` independent on I = [0, W) \ D ?

**Prefix lemma (known). PROVED.** rank on I >= |I ∩ [0, n)|. (X_i has degree i.)

**Lemma D (remainder matrix). PROVED.** Let g = prod_p (X - alpha_p), and for j >= n let
`R[., j]` in F^n be the novel-basis coefficients of `X_j mod g`. Put D_lo = D ∩ [0, n),
J = [n, W) \ D. Then the ev_p are independent on I iff the |D_lo| x |J| matrix R[D_lo, J] has full row rank.
In particular holes at indices >= n never matter, and a single hole at i < n is repaired iff the functional
"coefficient i of (f mod g)" is nonzero on some surviving X_j, j >= n. Moreover `R[i, n] = g_i / g_n`
(g_i the novel-basis coefficients of g), and g_i is a nonzero polynomial of degree <= 1 in each alpha_p.
Proof. The ev_p are independent on V_I = span{X_i : i in I} iff V_I + K = V_[0,W), K = {f : g | f,
deg f < W}. K meets span{X_i : i < n} trivially and dim K = W - n, so K is the graph of the map
u -> remainder, i.e. K = {(R u, u)}. V_I + K is everything iff the coefficient map K -> F^D is onto iff
`u -> ((R u)|_{D_lo}, u|_{D ∩ [n,W)})` is onto iff R[D_lo, J] has full row rank. `X_n mod g = X_n - g/g_n`.
g_i = sum_{k >= i} c_{k,i} e_{n-k}(alpha) with c_{i,i} != 0 and the elementary symmetric polynomials linearly
independent. QED.

So with about 4 holes below 37 and about 80 surviving indices above it, what is needed is that 4 rows of a
37 x 91 matrix stay independent on 80 of its columns: a hugely over-determined condition, which fails only if
some combination of the hole rows is supported inside the holes above n. What is missing is any lower bound
> 1 on the weight of a row combination of R. The degree argument gives exactly one guaranteed nonzero entry
per aligned prefix window (e.g. somewhere in [64, 101)), and that entry may be a hole.

**Lemma E (class lemma). PROVED.** Write i = i_lo + 2^b h (i_lo < 2^b, h < 2^t). Then
`X_i(alpha) = X_{i_lo}(alpha) chi_h(alpha)`, where chi_h(alpha) = X_{2^b h}(alpha) depends only on the class of
alpha modulo W_b = {positions < 2^b}, is a polynomial of degree h in S_b(alpha), and S_b is injective on
classes. Consequently, if the points lie in at most 2^t classes c, a combination v = sum_p a_p ev_p
vanishes on the whole block {i_lo} x [0, 2^t) iff `w_c[i_lo] := sum_{p in c} a_p X_{i_lo}(alpha_p) = 0` for
every class c.
Proof. `S_{b+e} = S'_e ∘ S_b` for a subspace polynomial S'_e of degree 2^e, so chi_h is a polynomial of
degree exactly h in S_b(alpha); the block is `sum_c w_c[i_lo] (chi_h(c))_h`, and the vectors (chi_h(c))_h for
<= 2^t distinct classes are independent (triangular change of basis from a Vandermonde matrix). QED.

The lemma explains the exceptional configurations (lead 2) but does not bound weights in general: with 37
points and W = 128 it can be applied with t = 6 (classes = pairs {alpha, alpha+1}) and then only reduces the
problem to two copies of itself at half the size.

**Explicit dependencies (PROVED), so no unconditional "MDS-like" statement is true.**
- Position p < 2^b: ev_p is supported on [0, 2^b). Position 0 is the single coordinate 0.
- Two opened positions alpha, alpha + 1: `ev_alpha + ev_{alpha+1}` is supported on the odd indices
  (y_0 differs by 1, all S_b with b >= 1 agree). So on I = even indices the two functionals coincide: a
  rank drop on a set of half the window, for every such pair. More generally 2^c opened positions in one
  coset of W_c give a combination of weight W / 2^c.
  Probability that Q0 contains an adjacent pair: about 37^2 / 2^18 = 0.5%.
These are dependencies of the *restricted* functionals; for the holes that actually occur (random, density
about 0.1-0.3) they would matter only if all of a weight-64 support were deleted.

CHECKED (`lemx.c`, n evaluations at random distinct positions < 2^17, each index of [0,128) a hole with
probability rho, exact rank):

| n | rho | positions | trials | rank-deficient |
|---|---|---|---|---|
| 37 | 0.116, 0.3, 0.5 | uniform | 3,000 each | 0, 0, 0 |
| 37 | 0.3 | uniform | 30,000 | 2 |
| 53 | 0.3 | uniform | 2,000 | 1 |
| 37 | 0.3 | adjacent pairs forced | 2,000 | 0 |
| 37 | 0.3 | full 4-cosets forced | 2,000 | 1 |
| 37 | 0.3, 0.5 | all positions >= 128 | 30,000 each | 0, 0 |
| 46 | 0.5 | all positions >= 128 | 20,000 | 0 |

The failure rate with uniform positions (about 1e-4) matches "position 0 or 1 opened and its 1-2 supporting
indices are holes" (37/2^17 x (0.3 + 0.09) = 1.1e-4); I did not dump the failing instances to confirm this
attribution. With positions >= 128 no failure was seen. This is evidence for, not a proof of:

**Conjecture X (what would have to be proved).** For Q0 outside an explicit set of small probability (low
positions, small-coset clusters), every nonzero combination of the 37 evaluation vectors has weight at least
about 60 on [0, 128) (an MDS code would give 92). Given that, a support-counting union bound (at most
C(128, 36) minimal supports, each inside the holes with probability rho^weight) bounds the per-lane failure
by about 2^105 rho^60, which is below 2^-80 for rho <= 0.11. With weight >= 40 only, the same count gives
nothing. An analogous statement is needed on lane mu0, where the 28-point level-1 evaluations (8 sub-lanes)
and the 37 level-0 evaluations (the same sub-lanes, but through the twisted points
(S_3(alpha), ..., S_10(alpha))) act together; I have no independence statement there beyond prefixes either.

## 6. Proposition G: why windows plus matching cannot work

A certificate that uses only provable independence must give every lane other than mu0 an un-punctured
prefix [0, n_mu) of its pads, n_mu >= 38 plus its share of the dense rows: at least 585 + 15 = 600 prescribed
pads. The other lanes have only about 585 independent rows of their own (section 3, one instance), so the
clusters reached from lane mu0 must carry at least 1,126 - 585 = 541 of the rank; lane mu0 has 128 pads, so at
least 413 of its mixed words are used, and at a Boolean point 236 of them are forced (all mixed
words of final lane lam0, each a unit row of the final message); with prefix-only independence the level-1
evaluations force about 7 x 20 more (indices 20..39 of each other sub-lane). Each forced word has an
essentially uniform pad among 2,032, so

    Pr[ no forced word hits a prescribed pad ]  ~  (1 - 600/2032)^376  ~  e^-131.

(Heuristic computation, not a theorem; the exact exponent depends on bookkeeping I did not pin down. The
`-smode 3` line of the table in section 3 is this effect measured: rank 1,045 instead of 1,126.)
Non-Boolean level-1 challenges give each final word 8 candidate coordinates, which removes the 236 but not
the 140, and couples the sub-lanes. So **the pi-randomness always punctures the windows; a proof must control
independence on punctured sets.** The 16-fold amplification of Proposition C does not help: e^-131 per
attempt is not a success probability one can amplify.

The same obstruction in the dual (T(I)) language, for completeness. Hall fails iff some pad set I has
dim T'(I) > |I|. A union bound over I needs `d_r(T') > max_{|I| = r-1} |C(I)|` (generalised Hamming weights
against cluster sizes). The right-hand side is controllable (clusters are sums of 128 independent
indicators; a Chernoff plus union bound gives |C(I)| <= about 30 |I| for |I| around 100 and about 25 |I| near
|I| = 1,000; rough figures, not carried out carefully). The left-hand side is the same missing weight bound:
a combination of row evaluations on one lane can have weight 1 (position 0), 64 x 16 (adjacent pair) and
in general an unknown weight. So "enumerate small configurations" reduces to Conjecture X again.

## 7. Where exactly the proof stops, and what would close it

Closed: reduction to one good point (A); decoupling of 15 lanes and localisation of all pi-dependence on one
level-0 lane (B); independence of the 16 attempts (C); exact reformulation of the punctured-window question (D).

Open, in order:
1. **Conjecture X on the pad window of a level-0 lane** (weight / punctured independence for 37-38 domain
   evaluations on [0,128), outside an explicit exceptional set of Q0). Purely algebraic, pi-free, data-free.
   Lemma D reduces it to a few rows of a remainder matrix; Lemma E handles coset-separated configurations.
2. **The lane-mu0 system**: 37 level-0 evaluations, 8 x 28 level-1 evaluations, 252 unit rows, about 44 dense
   rows on the 2,016 coordinates of one level-0 lane, with clusters shared with the other lanes' pads. Needs
   the analogue of X for two interleaved evaluation families, then a matching argument over the 8 final lanes
   of mu0. I have no partial result here beyond Proposition F of beta-research (final lane alone).
3. **Dense rows.** 92 rows with fresh generic points. A clean statement ("a row whose family spans the
   coordinate space of its support adds one to the rank whenever there is room") is true for independent
   generic points, but the fold-coefficient rows reuse the points of earlier rows (caveat in section 3), so
   the bookkeeping is not done.
4. Only then: `Pr_pi[not Cert(mu0) | Q] <= eps`, amplified to eps^16 by Proposition C.

What would be a realistic outcome if 1-3 were done: an error dominated by Pr[E_Q] (opened low positions and
small-coset clusters), i.e. of the order of the known 2^-70..2^-80 exceptional events where rows are class S
anyway, plus 2^-90.6 from Theorem A. That is a guess about the shape, not a result.

## 8. Checks, files, caveats

Files in `/tmp/claude-0/s/819529963963/scratchpad/hall/matroid/`:
- `rank2.c` (binaries `rank2`, `rank2b`, `rank2c`, `rank2d` are successive builds of it): the earlier model
  plus `-boolx M` (fold challenge f = bit f of M), `-g0z` (all `gamma[0]` batching scalars 0), `-nocheck`,
  `-smode 1..6` (coordinate restrictions; a deleted pad coordinate stays available as a cluster for mixed
  words), `-wpre`, `-keep`, env `W0..W3` for `-smode 6`.
- `lemx.c`: the punctured-window experiment of section 5.
- `batch1.sh`, `batch1.log`: the 16 `-smode 1` instances, the `-smode 4/5` lines and the full row check.

Caveats.
- The model is the reading-phase C model, not the crate: local PRNG for pi, scales, challenges and
  positions; q random or 0; sample counts 6,6,5,5 / 5,5,5 as in that model. I did not rerun the Rust harness.
- Two early `-smode 4/5/6` runs were made with a bug (every pad of the other lanes deleted, rank 546); they
  were discarded and rerun after the fix. `-smode 5` (rank 1,118-1,122) deletes more than a transversal
  requires and is not evidence of anything; it is not used above.
- `-q0 -g0z` gives pad-rank 1,125 at the Boolean point (one more dependency when *all* batching scalars
  vanish); the certificate in Theorem A should therefore keep the later gamma[0] generic and zero only the
  first one (or none). Runs with only q = 0 give 1,126.
- Theorem A inherits D_int (challenges, positions, scales, pi independent and uniform after the game hops)
  and the 2^19.8 degree count; neither was re-derived here.
- Row counts by group in Theorem B are support counts before row reduction (see the caveat there).
- Conjecture X's numbers (weight 60, 2^105) are the arithmetic of a hypothetical union bound, not results.
