# k0-review: adversarial review of the three (K0) notes

Reviewed: `/tmp/claude-0/s/819529963963/scratchpad/notes/k0-tri.md` (triangular route),
`/tmp/claude-0/s/819529963963/scratchpad/notes/k0-alt.md` (freshest-source route),
`/tmp/claude-0/s/819529963963/scratchpad/notes/k0-lab.md` (numeric lab).
Profile: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only. View: T_0 (gamma_0 = 0), ranks of
functionals on F^U.

Code read for this review: `crates/hinoki/src/pcs/beep/mod.rs` l.20-204, 230-430, 490-1005;
`pcs/commitment.rs` l.150-340; `pcs/beep/compact_mask.rs` l.40-110; `binary_field.rs` l.245-250, 360-388;
`transcript/mod.rs` l.25-143. Nothing in the repo was changed. The Rust was read, not run.

Reviewer's own material (shares no code with `rk.c`, `rk2.c`, `tri.c`, `k0alt.c`, `k0lab.c`, `ident.py`, `coef65.py`):
`/tmp/claude-0/s/819529963963/scratchpad/k0/review/` : `kr.c` (own field arithmetic, own row builder written from the
Rust, own elimination), `policy.py`, `coef65r.py`, `d3.py`, logs `run_full_seed1.log`, `bat1.log`, `bat2.log`,
`bat3.log`, `tri_full_seed50.log`, `policy.log`, `coef65r.log`, `d3.log`.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**I could not break either proof. (K0) is proved, twice and by independent arguments, for every position set, outside
a challenge event of probability < 2^-106.6 (k0-tri) resp. < 2^-111.1 (k0-alt), under one hypothesis that neither
note derives: the challenges are uniform, mutually independent and independent of the opened positions (H-ind /
D_int).** The lab note's proved statements are correct and its measurements are reproduced by my model wherever I
re-ran them.

No theorem is WRONG. Four statements need small repairs (section 5); none changes a bound.

| note | claim | verdict |
|---|---|---|
| tri | Lemma 2.1 (block-triangular) | CORRECT |
| tri | Lemma G (generic independence) | CORRECT |
| tri | tensor structure of sources; Facts 4.1, 4.2, 4.3 | CORRECT (4.3 is only sketched in the note; complete argument in 2.4 below; not used by Theorem C) |
| tri | Lemma 5.1 (three families) | CORRECT |
| tri | Theorem A (folds 1..6 have rank 2 on W_f, generic) | CORRECT |
| tri | Theorem B (five rows of folds 0,1,2 independent on W_2, generic) | CORRECT (Step 1 re-certified with my own matrix) |
| tri | Theorem C (minor Delta, degree <= 2,689,786) | CORRECT |
| tri | Corollary 8.1 (Pr < 2^-106.6 under H-ind) | CORRECT WITH REPAIR R1 |
| tri | Corollary 8.2 ((K_x) for a fixed row; union 2^-90.6) | CORRECT WITH REPAIR R2 |
| alt | Lemma 2.1 (I0)-(I3), Lemma 2.2 | CORRECT |
| alt | Proposition 2.3 (witness point, P_J, degree <= 61) | CORRECT |
| alt | Proposition 3.1 (13 chosen O_s independent mod nc under (A),(B),(C)) | CORRECT |
| alt | "all 31 sources" variant | plausible by the same proof; NOT re-checked by me |
| alt | Section 4 ((A), (B) generic for every position set; degrees 7,140 and 109,327) | CORRECT |
| alt | Theorem K0 (Pr[Bad] <= 116,600 / 2^128 under D_int) | CORRECT WITH REPAIR R3 (wording only) |
| alt | Proposition CE | CORRECT WITH REPAIR R3 (a hypothesis is unnecessary) |
| lab | 3.1 rank(coef mod nc) <= 13 unconditionally | CORRECT |
| lab | 3.2 fold-0 reduction; C1, C2, C3, C4 force kappa_0 >= 1 | CORRECT |
| lab | tensor lemma; block-triangular inequality; exactness of the S-to-U method | CORRECT |
| lab | "C1..C5 is the complete list" | NOT a theorem (the note says so); not needed by either proof |

What is still not established (section 6): H-ind itself; agreement of any model with the executing Rust; the
inherited inputs of `row-condition.md` (E_D, Theorem R, matching bound).

---------------------------------------------------------------------------------------------------
## 1. Row model against the code

I re-derived every row from the Rust and built it independently in `kr.c`.

* Fold: `bind_low` l.742-747 with `interpolate` `binary_field.rs` l.373: m_{f+1}[i] = (1+x) m_f[2i] + x m_f[2i+1].
  `kr.c` pulls functionals back by the transpose of this map, not by an equality table.
* Header pins: `binding_weights` l.265-272 calls `interleaved_evaluation_weights(basis, 15, 4, z)`, l.499-528:
  weight X_i(z^16) z^j on 16i + j. Two of them (`BINDING_SAMPLES` l.28).
* DEEP rows l.818-850: fold 0 `interleaved_evaluation_weights(basis, 14, 3, z)` = X_i(z^8) z^j on pair 8i + j; other
  folds `basis.at(log, z)` on the pair index; two rows per point (pair[0], pair[1]).
* Coefficient rows l.851-859: c0 = sum f0 w0, c1 = sum (f0+f1)(w0+w1).
* Weight update l.873-896: weights <- gamma[0] bind(weights) + sum gamma[i] deep_i; at the level switch l.983-997:
  weights <- gamma[0] weights + pins + sum coeff basis.at(11, from_bits(i)).
* Level-1 pins l.915-923 on m_4; opened level-0 rows `evaluate_rows` commitment.rs l.204-219 (16 lanes,
  `basis.at(11, from_bits(p))`); final words l.900-901; opened level-1 rows on m_4 with 8 lanes.
* Novel basis commitment.rs l.266-304: X_n = product of normalised subspace polynomials over the set bits of n.
* Zero region: `compact_mask.rs` l.47-50, 83-96: start = 2,668, first_block = 2,560, so U = [0,2048) u [2560,N).
  All three notes use this U. Words 128..159 and blocks 16..19 are the zero region; tri's P_0, P_1 and alt's A_U,
  K_U, K' use exactly these.

**Sample counts (gap named in tri and alt, now closed).** `policy.py` ports `Policy::security`, `johnson`,
`default_johnson`, `distinct_queries`, `fold_samples`, `binding_samples` (l.293-331, 339-430, 557-572) and gives:
fold samples 6,6,5,5 / 5,5,5; queries 37 / 28; level-1 pins 2; header binding samples 2; `view_count` 1,136
(`policy.log`). These are the values all three notes took from earlier models.

**Wire view against the 8-lane view.** `final_rows` l.634-672 omits the first lane whose `fold_basis` weight is
nonzero and reconstructs it from `expected(i)`, a combination of final words. So span(wire nc rows) = span(8-lane
nc rows) for every challenge value, and "rank modulo nc" is the same in both. All three notes work modulo the span,
and none of their arguments specialises fold challenges to a point where a fixed omitted lane would matter (tri
works over the function field and converts with a minor that contains a generic basis of the subspace; alt proves
independence modulo span(nc) directly at each point). No wire/8-lane error found.

**Agreement of four independent builders.** My model gives rank_U(nc) = 1,113 (random positions), 1,076 (0-36 with
0-27), 1,109, 1,112 for the configurations the notes report with the same numbers, rank(nc on V_f) = 304, 464, 549,
596, 757, 823, 861 (the lab's sequence), and coefficient rank 13 of 14 with c0_6 the dependent row.

---------------------------------------------------------------------------------------------------
## 2. k0-tri, step by step

### 2.1 Lemma 2.1 - CORRECT
Rank modulo span(nc) is rank of the restrictions to ker(nc). Rows of folds g > f depend on m only through m_g, so
they vanish on V_f. Restricting a relation to W_2, then W_3, .. kills the later blocks in turn. No genericity.

### 2.2 Lemma G - CORRECT
Re-derived. In step i, K has codimension <= C in V (x) L_{i-1}; (S (x) L_{i-1}) n K has codimension <= C in S, the
kernel of phi_{i,j} has codimension > C in S, so some v_j in K n S_{i,j} has phi_{i,j}(v_j) != 0. (tri) makes the
matrix (phi_{i,j'}(v_j)) lower triangular; its determinant is a nonzero polynomial in Y over L_{i-1} and Y_i is
transcendental over L_{i-1}. The lemma needs the maps and the subspaces to be defined over L_0; in both uses they
are (K', K'_2 are cut out by rows free of the group variables: checked row by row, including that K'_2 omits the
two rows of the DEEP sample z).

### 2.3 Tensor structure, (4.1), (4.2) - CORRECT
Checked by hand: header pin has factors Y^(2^b) (b < 4), S_b(Y^16) after; fold-0 DEEP Y^(2^b) (b < 3), S_b(Y^8)
after; `basis.at` has S_b(Y). bind(w, x) = (1 + x + x t_0) w' and w^o = t_0 w^e follow. deg t_b = 2^b in all three
cases, so u -> sum_n u[n] prod_{b in n} t_{b+s}(Y) is injective (distinct degrees 2^s n).

### 2.4 Facts 4.1, 4.2, 4.3 - CORRECT
* 4.2 (header sources only give at most 12). Confirmed exactly on all of U: rank 12, pattern 11111111111100, for
  random positions and for 0-36 / 0-27 (`bat1.log`, seeds 11, 12). This is also the lab's C5.
* 4.3 is stated with a one-line reason. Complete argument: on W_1, pin_k = 0 gives q_k = p_k / zeta_k; m_2 = 0 gives
  q'_k = c_1 p'_k; (1+x_0) p_k + x_0 q_k = p'_k + zeta_k^2 q'_k then makes p_k a multiple of p'_k = a_k; the fold-0
  DEEP sources die by 4.1. So all four rows lie in span(a_1, a_2). Exact on all V_1 columns, seed 50: 2 of 4.
* "0 of 2" on W_0: exact on all V_0 columns, seed 50.
None of the three is used in Theorem C.

### 2.5 Lemma 5.1 - CORRECT
(a), (b): bind^f(e_0 + c_f e_{2^f}) = prod_{b<f}(1+x_b) (e_0 + c_f e_1), and one more bind gives
(1+x_f) + x_f c_f = 0. m_4 = 0, so level-1 rows vanish; P_0 kills the opened level-0 lanes and the zero region.
(c): m = e_0 (x) m_4 / prod(1+x_b) has only lane 0 nonzero, equal to m_4 / prod; the opened level-0 lane 0 gives the
q0 conditions lambda_p(mu (x)_1 c) = 0; level-1 lane l' is mu_{l'} lambda'_p(c) = 0; the zero region of m_4 is
k in [16,20). Dimension >= 252 - q1 - q0. This was the place the author flagged; it is right.

### 2.6 Theorem A - CORRECT
* Specialising private scalars is legitimate: W_f does not depend on any batching scalar, so the rank of two rows
  on the fixed space W_f is lower semicontinuous in the scalars.
* On Phi n V_f the nc rows that survive are exactly: 2 header pins, 74 DEEP rows, 2 level-1 pins (final words
  vanish because m_7 = 0). 76 is right.
* S_pi = K' n family (a): phi_a = 0 there because m_f = 0 for f >= 1; phi_pi injective on F^N. S_a = K' n family
  (b)/(c): phi_a injective. Dimensions 2016 - 37 - 76 and 187 - 76, both > 2.
* 2 x 2 determinant G^2 g_1 g_2 e_1 e_2 (1 + c_f)(tau_1 + tau_2) != 0 over L.
Independent numerics (`bat2.log`, mode `hdronly` = Theorem A's specialisation): own rank 2 of 2 for f = 1..6 in 10
configurations with random and structured evaluation positions and with q1 = 136, among them four in which the 37 opened level-0 "rows" were replaced by functionals that are not
evaluations at all (unit functionals on words 0..36; 37 random functionals; unit functionals on words 160..196;
the same random functional 37 times) and one with 145 random functionals. This tests the claim "no property of the
evaluation points is used"; it held.
Hypothesis is not decorative: with q1 = 216 (252 - 216 - 37 < 0) the two fold-4 rows had rank 0 on the sampled
columns of W_4 (lower-bound measurement, `bat2.log` seed 43), matching the author's data-size-3072 observation.

### 2.7 Theorem B - CORRECT
* All identities re-derived by hand (pin_k, the two fold-through identities, c0_0, c1_0, c0_1, c1_1, the fold-2
  rows, a_k and a_* on W_2).
* Step 1. I rebuilt the 6 x 5 matrix from my own derivation (`coef65r.py`): rank 5, and rank 5 for rows 1..5, at 6
  random points of GF(2^128). A rank at a point where all denominators are nonzero is a lower bound for the rank
  over the function field, and the matrix does not involve positions, so this certificate is legitimate. (At
  zeta_2 = zeta_1 the rank is 3, at zeta_1 zeta_2 = 1, g_* = 0 or z = zeta_1^2 it is 4: the lab's C1-C3 show up
  already in this matrix.)
* Step 2. 32 rows cut K'_2 out of Phi n V_2 (10 + 12 + 10): right. bind^2(e_i) = k_i e_0 and
  bind^2(e_{i+4}) = k_i e_1 with the same k_i: right, so lam_i (x) P_0 is in Phi n V_2. The parity table for
  lam_0..lam_3 is right, and with it (tri) holds in both orders (pin, p', q') and (e, o, d_e).
Independent numerics (mode `hdr1deep` = Theorem B's specialisation): "five rows J_2: 5 of 5" in 10 configurations,
including the four non-evaluation functional sets and the 145-functional one.

### 2.8 Theorem C - CORRECT
The direction is the safe one: Delta_f(y) != 0 gives rank[N_f(y); J_f(y)] >= |I_f| + |J_f| and
rank N_f(y) <= rank_L N_f = |I_f|, hence J_f(y) is independent modulo the row space of N_f(y), i.e. on W_f(y).
Lemma 2.1(b) then holds at y with no genericity. Existence of I_f and of the columns follows from independence
over L. The nonzero-ness of Delta is proved over the function field, not by evaluation at a suspicious point.
Degree: I recounted the nc rows (446,734, same), the m_{f+1} rows (29,988) and the targets (426,117): total
2,689,775 with my bookkeeping, against the note's 2,689,786. Both are < 2^21.4; the bound stands. The bound sums
over all rows of N_f, which is an upper bound for any admissible I_f.

---------------------------------------------------------------------------------------------------
## 3. k0-alt, step by step

### 3.1 Lemma 2.1, Lemma 2.2 - CORRECT
(I1): (1+x+x rho)((1+x) rho + x) = rho + x(1+x)(1+rho)^2 in characteristic 2 (expanded by hand; also `d3.py`).
(I2), (I3) expanded by hand. (I0) holds for each source type (pin row; (1+x) even + x odd DEEP row; e0-combination
of the opened lanes). Lemma 2.2 is h(x) = c0 + x(c1 + L) + x^2 c1.
Independent check: for the 13 chosen sources the 26 functionals l_{f+1,s} + A_s O_s and kappa_{f,s} + B_s O_s
reduce to zero against the nc rows on all 32,256 U coordinates, in 11 full-U runs (`run_full_seed1.log`,
`bat1.log` seeds 2, 3, 4, 14-20). Zero on all of U is exact, not a subset artefact.

### 3.2 Proposition 2.3 - CORRECT
In Q the level-(f+1) terms of L_{f+1} vanish by (I0), so L_{f+1} and c1_f have lambda-degree f with leading forms
Lambda_f, K_f; c1_6 has degree 5 because no level-6 source is switched on. The lambda^35 coefficient of a 13 x 13
minor is the minor of the leading forms. Level-0 determinant: A_s B_s' + A_s' B_s = (rho+rho')(1+rho rho') (the
x-terms cancel; checked in `d3.py`). Semicontinuity is used only in the batching scalars, in which span(nc) is
constant: legitimate. Degree 61 = 2(1+2+3+4+6+7+8) - 1: right (two batchings at the level switch).
Independent check: at the witness point (all G = 1, d_s = lambda^lvl on the 13 sources, everything else 0, lambda
random) the rank is 13 of 14 on all of U, for random positions and for 0-36 / 0-27 (`bat1.log` seeds 14, 15).

### 3.3 Proposition 3.1 - CORRECT
I re-derived both lane tables from the code (pair index of m_f is 2^(3-f) a + (l >> (f+1)) at level 0 and
2^(6-f) k + (l' >> (f-3)) at level 1, and X_{u+v} = X_u X_v for disjoint bit sets) and re-did the proof:
* Stage 1: with the 61 slice vectors independent on A_U, expanding G in a basis extending them forces every lane
  coefficient to be a multiple of e0. The four case analyses are right; in particular at level 3 no conclusion is
  drawn at stage 1, as the note says, and that case is closed at stage 2 by the lane' vector (X_{2l'}(z)).
* Stage 2 works modulo F^8 (x) P; t_p ev_p and the opened level-1 rows lie in F^8 (x) P. Unchosen sources have
  c_s = 0 and their t_i are not needed.
* The list of nc row types is complete: 2 + 74 + 592 + 2 + 224 + 256 = 1,150.
Independent check: chosen O_s have rank 13 of 13 modulo nc on all of U in 9 full-U runs (random; 0-36 / 0-27; an
octet; multiples of 2048 / 256; the witness scalars twice; (C) violated; inverse DEEP points; all x_1..x_6 = 1),
and on column subsets for x_1..x_6 = 0 and clustered positions.
With (C) violated for header source 0 (x_1 = z^2/(1+z^2)) the 13 O_s are still independent (seed 16): (C) is
sufficient, not necessary, as the note says. With the two chosen points of each level equal, the O_s rank drops to
8 and the true coefficient rank stays 13 (seed 17): consistent with the note's remark that only the level-0 part
of (D2) is necessary.

### 3.4 Section 4 - CORRECT
Lemma 4.1 is used over the function field of the earlier points (a functional vanishing on the span gives a
nonzero polynomial in the new point because the degrees are distinct). (A): 37 positional columns are independent
because from_bits is injective on [0, 2^17) and deg X_a = a. Degrees recomputed: 1920 + 2880 + 1440 + 600 + 300 =
7,140; 109 * 1003 = 109,327. P is constant in the challenges, so "independent modulo P" is an ordinary minor
condition. (D3): my own evaluation of the 3 x 3 determinant at 5 random points is nonzero (`d3.log`), so it is a
nonzero polynomial; degree <= 18 is right.

### 3.5 Theorem K0 and Proposition CE - CORRECT (repair R3)
116,600 = 7,140 + 109,327 + 39 + 15 + 18 + 61. CE: confirmed exactly on all of U: z_2 = z_1 gives rank 12 with
nc 1,112; z_2 = 1/z_1 gives rank 12 with nc 1,113 (`bat1.log` seeds 5, 6).

---------------------------------------------------------------------------------------------------
## 4. k0-lab

* 3.1 re-derived: H_f = c0_f + x_f(C_f + (x_f + 1) c1_f); C_{f+1} = fg_f H_f + nc; H_6 is a functional of m_7.
  The coefficient of c0_6 in H_6 is 1. So rank(coef mod nc) <= 13 for all challenge values. This is stronger than
  what tri and alt quote (they need a nonzero scalar). Confirmed: with gamma[0] of the last fold set to 0 the rank
  is still 13 (seed 10), and CE still gives 12 (seed 6, `ce2,fg6z`).
* 3.2, C1-C4: re-derived; confirmed exactly on all of U, one run each (seeds 7, 5, 6, 8, 9): rank 12.
  C3 also lowers rank(nc) to 1,112, as the lab reports. All fg = 0: 12 (seed 13).
* Tensor lemma and the block inequality: correct. Exactness argument (relations found on S verified on U):
  correct as logic; I did not re-run the lab's binaries.
* The measured pattern 0,2,2,2,2,2,2 / cumulative 0,2,5,7,9,11,13 is reproduced exactly on all columns of every
  V_f (seed 50, `tri_full_seed50.log`) and as lower bounds on column subsets in 4 further generic-scalar runs
  (`bat2.log` seeds 31, 34).
* C1-C4 lie inside both proofs' excluded events, as they must: C1, C4 in {P_J = 0}; C2 is alt's (D2) at level 0;
  C3 makes two of alt's 61 slice vectors equal, so Delta_A = 0. No inconsistency between the three notes.

---------------------------------------------------------------------------------------------------
## 5. Repairs

**R1 (tri, Corollary 8.1 and the abstract).** The upper bound "rank <= 13" is attributed to Lemma 4.2 of
`row-condition.md`, and the corollary excludes the event "a batching scalar is 0". Lemma 4.2 is a statement about
the pad rank a_gen(V) under nonzero scalars; what (K0) needs is rank_U(coef mod nc) <= 13, which is k0-lab 3.1 and
holds for all challenge values. Repair: cite k0-lab 3.1 and delete the extra event. The bound 2^-106.6 is
unchanged. (The x_0 != 0 conditioning changes 2^128 to 2^128 - 1, as the note says.)

**R2 (tri, Corollary 8.2).** "The same degree" is slightly off: the lanes of x add rows to N_f (degree 0 for a
level-0 row, 4 each for a level-1 row), at most 5 * 32 = 160 over the five blocks. (D + 160) 2^16 / 2^128 is still
< 2^-90.6. The proof itself carries over because Sections 5-7 use only the counts q0, q1; my run with 38 / 29
opened rows gives 13 (`bat3.log`, seed 23). The statement is per fixed x; the union over x is over rows, not over
position sets.

**R3 (alt, Theorem K0 and Proposition CE).** "Exactly 13 whenever gamma[0] of the last fold is nonzero" and CE's
hypothesis "gamma[0] of the last fold nonzero" are unnecessary: by k0-lab 3.1 the relation H_6 = 0 mod nc has
coefficient 1 on c0_6 for all challenge values. CE holds for all batching scalars. Verified (seed 6 with fg_6 = 0).

**R4 (all three, lower bound on the failure probability).** alt states 2^-127 <= Pr[not K0]. The lab's C1-C4 are
17 hypersurfaces of probability 2^-128 each with pairwise intersections of probability 2^-256, so
Pr[not K0] >= 17/2^128 - 136/2^256, about 2^-123.9. The window is 2^-123.9 <= Pr[not K0] < 2^-111.1.

---------------------------------------------------------------------------------------------------
## 6. Things I looked for and did not find; what remains open

**Hidden generic position.** tri: none. P_0, P_1 are defined by arbitrary linear conditions; the proof never uses
alpha_p or beta_p. I tested this by replacing the opened level-0 rows with non-evaluation functionals (2.6, 2.7).
alt: uses only that the 37 points from_bits(p) are distinct (always true) and works modulo the positional block
span P of any dimension.

**Semicontinuity.** tri converts function-field independence to a point statement with a minor that contains a
generic basis of N_f (2.8). alt specialises only batching scalars, in which span(nc) is constant, and proves the
point/fold-challenge conditions directly. The lab says explicitly that Boolean fold points are not yet a
legitimate certificate. No error.

**Probabilities without a degree count.** None in tri or alt. The lab's 17/2^128 is a count of excluded
hypersurfaces only and is presented as such.

**H-ind / D_int (assumed in all three; this is the one real hypothesis).** What I checked in the code:
* challenges are 16 XOF bytes mapped by `from_bytes` (`transcript/mod.rs` l.75-91): exactly uniform on F for an
  ideal hash;
* grinding (`grind` / `check_work`, l.93-142) hashes a digest under a separate work domain and only absorbs the
  nonce; it does not condition the bytes of any later challenge;
* header binding points use a different domain string (l.259-263);
* level-0 positions are drawn at l.938, after x_0..x_3, the level-0 DEEP points and the level-1 pin points, and
  before the level-switch scalars and all level-1 challenges; level-1 positions are drawn last;
* x_0 = 0 is rejected (l.867).
In the random-oracle model with an honest prover these are outputs of distinct oracle queries, so lazy sampling
gives joint independence up to query collisions. That is an argument sketch, not a proof, and it is not in any of
the notes. Both theorems are per fixed (Q0, Q1); without independence of positions and challenges there is no
bound, because no union over position sets is available (tri says this; alt says it less prominently).
The header points are the same for every opening of one commitment, so across several openings the events in
zeta_1, zeta_2 are shared, not independent; a union bound over openings still applies.

**Model against the executing Rust.** Four independent readings of the Rust now agree numerically. Nobody has
instrumented the prover. This remains a gap.

**Not re-audited.** E_D, Theorem R, the matching bound and Corollary 6.2 of `row-condition.md`. The "about 2^-98"
level-0 figure inherits them. alt's "31 sources" variant. The lab's 693 runs (I re-ran about 25 configurations in
my own model, not theirs). Other profiles and data sizes: tri's dimension hypothesis 252 - q1 - q0 >= 79 and alt's
counts 61 and 106 are profile-specific.

---------------------------------------------------------------------------------------------------
## 7. Reviewer's computations

`kr.c`: GF(2^128) with reduction x^128 = x^7 + x^2 + x + 1 (self-tests for the reduction, inverse, basis values);
rows built on all 32,768 coordinates; elimination in a fixed row order (nc first), so "k of 14" is the rank of the
coefficient rows modulo nc. `-cols n` takes a random column subset: the restriction map on functionals modulo nc
is onto, so a subset rank is a rigorous LOWER bound for the rank modulo nc on U (or on W_f); upper-side statements
below are from full-column runs only. `-tri` restricts every functional to V_f by eliminating coordinate 0 of each
group of 2^(f+1) coordinates.

| log | runs | columns | content |
|---|---|---|---|
| `run_full_seed1.log`, `bat1.log` | 21 | all 32,256 | rank(nc); rank(coef mod nc); alt identities; chosen O_s; CE, C1, C3, C4, C5, fg_6 = 0, all fg = 0; witness point; (C) violated; coinciding DEEP points; x = 1 |
| `bat2.log` | 24 complete | 4,000 of V_f | per-fold and cumulative ranks on W_f, generic and in tri's two specialisations, 3 evaluation position sets + 4 non-evaluation functional sets + q0 = 145 + q1 = 136; q1 = 216 as a negative control (stopped after f = 4). One planned run (1,937 functionals) was not executed: it exceeds the model's row table |
| `tri_full_seed50.log` | 1 | all of V_f, f = 0..6 | own 0,2,2,2,2,2,2; cumulative 0,2,5,7,9,11,13; five rows J_2: 5 |
| `bat3.log` | 4 | 6,000-8,000 | x_1..x_6 = 0 (two position sets); 38 / 29 opened rows; clustered positions |
| `coef65r.log` | 6 points | - | Theorem B Step 1: rank 5 and rank 5 of rows 1..5 |
| `d3.log` | 5 points | - | alt (D3) determinant nonzero; (D2), (I1) scalar identities |
| `policy.log` | - | - | sample and query counts from the code's formulas |

In `bat3.log` the two FULL lines of a `-src` run show slightly different rank(nc) (951 / 950, 344 / 355, 781 /
770) because each elimination draws its own random column subset; only the coefficient and O_s counts are used
from those runs. `kr_xzero` is `kr.c` after adding the `xzero` mode; `kr` is the earlier binary of the same file.

No run contradicts any statement of the three notes. These are finitely many transcripts; my verdicts rest on
re-deriving the proofs, and the runs are cross-checks of the row model and of the two specialisations.
