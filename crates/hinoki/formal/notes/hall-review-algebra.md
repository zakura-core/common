# hall-review-algebra: adversarial review of attempts A (specialize), B (matroid), the lab and the exceptional-set theory

Reviewer scope: every algebraic step of hall-specialize.md, hall-matroid.md, hall-exceptional.md and the
certificate logic of hall-lab.md, checked against the code (read in full for this review:
`pcs/beep/compact_mask.rs`, `pcs/beep/mod.rs` l.40-340 and 495-1005, `pcs/commitment.rs` l.200-335,
`binary_field.rs` interpolate / equality_table / reduction polynomial) and against an independent model
written from the Rust for this review (`/tmp/claude-0/s/819529963963/scratchpad/hall/review-algebra/rv.c`,
own field arithmetic, own row builder; shares no code with `la/rank.c` and its derivatives).
The Lean file was not reviewed (out of the assigned scope). Nothing in the repo was modified.

## 0. Verdict

**Pr[not Hall] is not bounded by any of the three attempts, and the row condition is still unproved.**
The authors say so themselves; the review confirms it and finds no hidden overclaim of the main result.
The pieces marked PROVED are correct as linear algebra, with the repairs listed in section 2.
None of the repairs changes a conclusion, but three of them change a *statement*:

1. Route A's hypothesis (a) (prefix injectivity of D) is **not** a consequence of the novel-basis prefix
   property. 11 of the 62 slice vectors are in twisted bases. It fails at explicit field points and is only
   true outside a Schwartz-Zippel event in the level-0 DEEP points of folds 1 and 2 (proof in 2.1).
2. Theorems A/B and every Boolean-fold certificate are valid only for the **redundant 8-lane view**
   (1,164 rows). For the literal 7-lane wire view with a fixed omitted lane, the Boolean point loses 28
   (measured 1,098). All three models happen to use the 8-lane view, so no number is wrong, but the
   theorem statements must say it (2.2).
3. Even a complete proof of the matching step of route A would not give Hall: its hypothesis (H1) is the
   message-space row condition, which is exactly the conditional Theorem E2 of the exceptional-set note
   (hypotheses GC-high and GR unproved). Route A therefore has two independent open parts, not one (2.3).

No use of the non-semicontinuous quantity d_x = a' - a in the wrong direction was found (section 3).

## 1. Model of the view against the code (re-derived, agrees with all three notes)

Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`: N = 2^15; level 0: 16 lanes, 2^11
coefficients, 2^17 rows; level 1: 8 lanes, 2^8 coefficients, 2^16 rows; final 256 words;
start = 2,668, first_block = 2,560 (blocks 16..19 zero, mixed region [2,560, N), filler [2,560, 2,668)).

- `view_count()` gives 1,136 = 2 + (2*22 + 8) + 37*16 + 2 + (2*15 + 6) + 28*7 + 256. The notes' 1,164 is this
  plus the 28 omitted lanes (redundant 8-lane view). Identities then number 28 + 4 + 5 = 37 on the message
  space and 38 on pads. Consistent.
- Fold: `bind_low` gives m_{f+1}[i] = (1+x) m_f[2i] + x m_f[2i+1]; pull-back of a functional on m_f is
  w[2^f i + c] = eq_f(c) w_f[i], bit g of c paired with x_g; this matches `equality_table`.
- DEEP rows: fold 0 uses `interleaved_evaluation_weights(basis, 14, 3, z)`: weight X_i(z^8) z^j on pair
  8i + j. Every other fold uses `basis.at(log, z)` on the pair index. Header pins: X_i(z^16) z^j.
  Level-1 pins: `basis.at(11, z)` on m_4. Fold coefficients: c0 on the even half, c1 = sum (f0+f1)(w0+w1).
- Positions: `positions()` inserts into a BTreeSet until `count` distinct values: a **uniform** random
  37-subset (resp. 28-subset) in the ROM. The exceptional note's caveat "drawn with replacement and
  deduplicated" is unnecessary; its hypergeometric model is exact for an ideal oracle.
- Omitted lane: `final_rows` omits the **first lane with nonzero e1 weight**, not lane 0. Generic challenges:
  lane 0. At a Boolean level-1 point with lam'_0 != 0 the omitted lane is lam'_0. See 2.2.
- Mixer: per final lane a fresh partial Fisher-Yates over the 2,032 pads not congruent to the lane; scale
  by rejection of 0. Matches all models. Modular bias of `u64 % remaining` below 2^-52 per draw.
- Binding pins are H(root, seed), not transcript challenges. Treating them as uniform and independent of
  (pi, scales, positions) is a ROM statement inherited from D_int; not re-audited. Same for grinding.

Slice structure used by route A (derived here, not in the note): with a = j div 16 and l = j mod 16, the
lane slices a -> w[16a + l] of the type-0 rows are all proportional to one of

    X_a(alpha_p) (37 opened rows, + x),  X_a(z^16) (2 header pins),  X_a(z^8) (6, fold 0),  X_a(z) (5, fold 3),
    X_{4a}(z) (6, fold 1),  X_{2a}(z) (5, fold 2),

because pair index t = (16a + l) >> (f+1) = 2^(3-f) a + (l >> (f+1)) and X_{u+v} = X_u X_v for disjoint
bit sets. Fold-coefficient rows at gamma_0 = 0 have weights that are combinations of folded pins and DEEP
rows, so they add no new slice. Hence **dim D <= 62 always**. Likewise the block slices are proportional to
X_{2^c k}(point) for 108 explicit (point, c): c = 0: 28 (+1) level-1 rows and 5 fold-6 points; c = 1: 5;
c = 2: 5; c = 3: 2 level-1 pins, 37 (+1) level-0 positions, 2 header points, 6 + 5 points of folds 0 and 3;
c = 4: 5 (fold 2); c = 5: 6 (fold 1). Hence **dim D1 <= 108 always** (46 + 62, not "54 + 54").
This closes the part of gap G4 that worried about dim D1 > 114. It does not prove equality or injectivity.

## 2. Findings

### 2.1 Route A (hall-specialize.md)

**Theorem F: correct.** Re-derived line by line. The lane-pair differences d_l cancel all type-1/2 parts and
lie in D; (a) gives f = e0 (x) g with g = u + g1, u in D; covered words give g(a) = 0 using e0[l] != 0; the
block slices of g' = u + type-1 part lie in D1 by its definition (which includes block slices of D); (b) and
(c) finish. The only inputs are (N), (a), (b), (c). The theorem is about rank on the **coordinate space
F^U**, which is >= the rank on the message space (the 108 filler words are determined by pads); this is the
right direction for Hall. Corollary F1 is correct given Theorem T.

**Error E1 (justification of (a)).** The note says D is injective on the prefix a < 62 "by the novel-basis
prefix property: slices are evaluation vectors at <= 62 distinct points". That is true for the 51
untwisted vectors only. (X_{2a}(z))_a and (X_{4a}(z))_a are evaluation vectors of *different* degree-graded
bases (polynomials of degree a in S_1(z), resp. S_2(z)); a mixed family is not Vandermonde.
Counterexample in the field itself (`twist.py`): for alpha_p = position 2, 3 or 4 there is z in F with
(X_0, X_2)(z) = (X_0, X_1)(alpha_p), e.g. z = 0xab427352adc7b46fe51aae9c426e560a for position 2; the
equation z^2 + z = n_1 alpha_p was solvable for all 512 positions tested. So (a) can fail for specific
DEEP points.
*Repair (complete proof).* Fix the 51 untwisted points, distinct. Add the twisted points one at a time: the
entries (X_{2^c a}(z))_{a<62} are polynomials in z of pairwise distinct degrees 2^c a, hence linearly
independent over F; a proper subspace S of F^62 cannot contain the vector for all z in F (a nonzero
functional vanishing on S would give a nonzero polynomial of degree <= 244 with 2^128 roots). So the 62 x 62
determinant is a nonzero polynomial in the 11 twisted points, of total degree <= 6*244 + 5*122 = 2,074, and
(a) holds outside an event of probability <= 2,074 / 2^128 over those DEEP points, plus the event that two
of the 51 untwisted points coincide (z^16, z^8 or z hitting another point: below 2^-115).
Consequence: in route A, Hall(omega) is established only outside a *challenge* event; it is not a statement
about (pi, positions) alone. Harmless for the final bound, but the claim "measured in every trial" is the
only support the note gives, and its stated reason is wrong.

**Error E2 (cosmetic).** Header says "zero region [2048,2668), mixed region [2668,N)". The mixer covers whole
blocks: mixed region [2560, N). The note's later text and `hall.c` use 2,560.

**Remark E3.** dim D1 <= 108 and dim D <= 62 are theorems (section 1), so the count 8*108 + 144 = 1,008 <= 1,056
always holds for this policy. With x in one tree only the bounds are 107 / 61.

**Error E4 ((H1) as stated).** "rank_U(T_0 + one lane of x) >= b_up" is sufficient but is the wrong form:
when the view has an identity not on the b_up list (the coset and octet identities, confirmed in 4),
rank_U(T_0) = b_up - 2 and a single lane can never reach b_up, although the row is hidden. Use all lanes:
rank_U(T_0 + lanes of x) >= b_up.

**Structural gap (not in the note's list).** (H1) is the statement "x is not determined by the gamma_0 = 0
view on the message space, with margin". For all positions this is Theorem E2 of the exceptional note,
which is conditional on GC-high and GR. So route A needs *both* G1 (matching) and E2.

**G1 as reported is accurate.** `matchmc.c` read: left vertices and candidates as described; 748 / 100,000
failures, all with a zero-candidate word; (992/2032)^16 * 864 = 0.8 %. The fixed-K1 recipe is not a
negligible-failure argument. No Hall-condition proof exists for the adaptive version. Not established.

### 2.2 Route B (hall-matroid.md)

**Theorem A: correct for the 8-lane view, with the inherited degree count.**
- Upper bound: rank V G(theta) <= rho for every theta follows from semicontinuity (rank at a point <=
  generic rank <= rows - generic identities). The claim relation is independent of the 37 identities (it has
  coefficient 1 on the last fold's c0, which no other identity touches), and is either an identity (q = 0)
  or a pad-free functional with data part (q != 0). Correct.
- Lower bound: a minor that is nonzero at theta* is a nonzero polynomial. Legitimate for scales = 0,
  gamma_0 = 0 and Boolean folds, because Schwartz-Zippel is afterwards applied on the true grid
  (F* for scales and x_0, F otherwise). With gamma_0 = 0 in theta* the certificate is independent of q.
- **Pitfall E5 (omitted lane).** The matrix must be one polynomial family with a fixed row set. The wire
  view omits the first lane with nonzero e1 weight. Taking the generic row set (lanes 1..7) and evaluating
  at a Boolean point with lam'_0 != 0 gives rank 1,098 instead of 1,126 (`rv -seed 3 -bool 77 -lane7 0`):
  lane 0 of the 28 opened level-1 rows is then not in the span. Omitting lane lam'_0 = 4 instead gives 1,126,
  but that is a different row set. The correct formulation is V := the 8-lane view; its span equals the
  wire view's span for every theta (the omitted lane always has nonzero weight), its identity count is 38,
  and Theorem A applies. `rank2.c` and the lab use exactly this (1,164 rows), so the reported ranks are
  right. The theorem text should say so.
- The certificate must be a'(theta*) >= rho + 1, not d(theta*) > 0. The note's CHECKED instances have
  a(theta*) = 1,126 = rho, so d > 0 is equivalent there. It is not equivalent in general (section 4, seed 5:
  a(theta*) = 1,118).
- Degree 2^19.8: sum of row degrees, inherited. I re-derived the two largest families (header 32,767; fold-0
  DEEP 16,383) and the scale/gamma contributions; the rest was not recounted. The union bound 2^-90.6 is as
  good as that count.

**Theorem B: correct** (support chain from `bind_low` at x in {0,1}; block-triangular rank inequality).
The group row counts were not re-tabulated. The caveat in the note (diagonal blocks need not have full row
rank) stands.

**Proposition C: correct** for an ideal XOF: with scales off outside lane mu0 the matrix, including ext_s(q),
contains pi only on lane mu0. It yields no number.

**Lemma D: correct** (K is the graph of the remainder map; V_I + K = everything iff R[D_lo, J] has full row
rank). **Lemma E: correct.** **Proposition G** is a heuristic estimate and is labelled as such.

**Conjecture X and the lane-mu0 system: open.** Nothing to review; no bound follows.

### 2.3 Exceptional-set theory (hall-exceptional.md)

Checked line by line: tensor forms (from `evaluate_rows` and the product form of X_i; W_b(p) depends only
on p >> b, so the block factor of row p is b(p >> 3)); Lemma I; Lagrange formula; shell decomposition;
aliases b(0) = c(0), b(1) = c(1); 3.1; 3.3; (O), (A) as identities. All correct, with:

- **E6 (small gap in 3.1 / 3.3).** Lemma I(c) is quoted for the full 2,048 coordinates, but Spec lives in
  A (x) B (x) C_K. The independence needed is of t(p)|_K. It holds because K contains the pad blocks
  [0,16), i.e. the prefix i < 128, and at most 38 points occur. One line, but it is needed.
- **E7 (scope).** 3.3 is relative to Spec + L_4. The 54 view rows outside L_4 (header binding, DEEP and
  fold coefficients of folds 0..3) are not covered. So "identity-driven class S is impossible for level-0
  rows" (section 6) is unconditional only against special rows and L_4 rows; against the full view it needs
  GR. The summary paragraph is worded correctly; section 6 is not.
- Theorem E2, and every "exactly" in the probability table, are conditional on GC (sampled for shells
  4..7), GC2 (one octet pair), GC-high (unproved, no measure bound) and GR (sketch). **Not established.**
  2^-78.72 is a proved *lower* bound on Pr[some row is class S] given the exhaustively checked shell-1 facts.
- The theory is entirely on the message space. It says nothing about pad-rank versus message-rank, i.e.
  nothing about class B. The note states this.
- Section 8 (capacity formula): upper bound proved, equality numeric. Not re-checked.

### 2.4 Lab (hall-lab.md)

- Certificate logic ("pad-rank + d >= b_up at any specialisation") is the correct direction and is reported
  as min a', which is the right quantity.
- The b_up observation is confirmed (section 4): coset and octet identities are not on the list
  (a),(b),(c),(e). The reduction stays valid because an uncounted identity only makes Hall harder.
- **Caution on the proposed redefinition** "b_up := 1 + dim of the view on message space". If the dimension
  is taken at gamma_0 = 0 or at any specialisation, this is the semicontinuity trap: a rank at a special
  point is a *lower* bound on the generic rank, and b_up must be an *upper* bound on b_gen. The safe
  definition is b_up := rows - (number of independent relations proved for all (s, gamma_0)). Counting more
  proved identities is fine; measuring a rank is not.
- Everything else is evidence on listed instances. Cheapest-event figures are not minima.

## 3. Semicontinuity audit

Needed: an upper bound on the view's generic pad-rank a_gen and a lower bound on the extended a'_gen.
- beta-research (*): a_gen <= b_up - 1 from identities and the claim relation; a'_gen >= rank on a
  transversal at gamma_0 = 0. gamma_0 is treated as a Schwartz-Zippel variable (degree 2,062), which is
  legitimate because it is a uniform oracle output independent of the rest in the ROM. Correct.
- Route A: rank(T|Sigma) <= generic pad-rank <= rank_U(T). Both directions justified. Correct.
- Route B: rho from identities; a'(theta*) >= rho + 1. Correct with E5.
- Lab: a' against b_up. Correct.
No step infers generic hiding from d > 0 at a special point where a(theta*) < rho.

## 4. Independent numerics (`rv.c`, exact GF(2^128), logs `run1.log`, `run2.log`, first run in the shell)

| run | result |
|---|---|
| seed 1, q random, generic | 1,164 rows; pad-rank 1,126; message-space rank 1,127; d = 16 / 7 on pads and on the message space |
| seed 7, gamma_0 = 0 | pad-rank 1,126 = rank on all 32,256 U coordinates = rank on a Theorem-F set Sigma (|Sigma| = 2,022, A0 = prefix 62, K1 = first 120 nonzero blocks); 1,149 with 24 lanes in all three |
| seed 9, gamma_0 = 0, positions 16..19 opened, K1 = first 108 blocks | Sigma rank 1,126 / 1,149; dim D1 = 105 |
| seed 2, all folds Boolean 0 | pad-rank 1,126; d = 16 / 7; 7-lane view omitting lane 0: 1,126 |
| seed 3, Boolean mask 77 (lam'_0 = 4) | 8-lane 1,126; 7-lane omitting lane 0: **1,098**; omitting lane 4: 1,126 |
| seed 4, level-1 rows 2, 3 and level-0 position 17 opened | pad-rank **1,125** (coset identity, not in b_up) |
| seed 6, positions 8000..8007 opened | pad-rank **1,125** (octet identity) |
| seed 5, positions 0..3 opened, x1 = level-1 row 0 | generic: view 1,126, d(x1) = 3. Boolean mask 127: view **1,118**, a'(x1) = 1,121 < 1,127: the Boolean certificate fails for this row, as the lab reported |
| seed 8, positions 0..6 opened, x1 = row 0 | d(x1) = 0 on pads and 0 on the message space (class S) |
| every run | D: 62 slice points (51 untwisted, 5 + 6 twisted), rank 62 on the prefix a < 62; D1 rank 108 generic, 107 / 105 / 104 / 101 in the forced cases |

One seed per line; these reproduce the claims, they are not statistics. `twist.py`: explicit mixed-basis
collisions (E1).

## 5. What is and is not established after review

Established (with the repairs above): Theorem F; Corollary F1 given Theorem T; dim D <= 62, dim D1 <= 108;
Theorem A for the 8-lane view given D_int and the inherited degree count; Theorem B; Proposition C;
Lemmas D, E; Theorem E1 and the identities (O), (A); the lower bound 2^-78.72 for class S.

Not established: any bound on Pr[not Hall]; the matching step (G1, 0.75 % failure for the explicit recipe);
(H1) for all positions (= Theorem E2, conditional); Conjecture X; any per-attempt bound in Proposition C;
GC for shells 4..7, GC2 beyond one octet pair, GC-high, GR; that the cheapest class-S / class-B events found
are minima; the D_int independence claims (pins, grinding) which every route inherits.

Files: `/tmp/claude-0/s/819529963963/scratchpad/hall/review-algebra/{rv.c, twist.py, run1.log, run2.log}`.
