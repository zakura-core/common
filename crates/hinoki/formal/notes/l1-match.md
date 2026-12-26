# l1-match: the matching tail for level-1 rows, a smaller reserve, and the joint bound

Scope: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only; unopened rows of the level-1
tree (8 lanes, 2^16 rows, 28 opened). Task "match": (1) recompute and check the matching table of
`row-condition.md` section 6; (2) a more economical coordinate set Sigma, with its fold-through theorem;
(3) the joint bound sum_r Pr[some level-1 row has d_x^U = r] Pr[t >= r].
Notation is that of `row-condition.md` sections 2-6 and `k0.md` section 1. Nothing in the repository was
changed. Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/l1/match/` (section 9).

Status words: PROVED (complete argument here), PROVED-MOD (complete except for named hypotheses),
INHERITED (taken from the cited note, not re-proved here), MEASURED (exact GF(2^128) ranks or Monte Carlo,
finitely many cases), CONDITIONAL (rests on the unproved classification E2 of `hall-exceptional.md`), LEAD
(idea, not proved).

---------------------------------------------------------------------------------------------------
## 0. Results

| statement | status | number |
|---|---|---|
| matching table of `row-condition.md` section 6 recomputed; leading terms re-derived in exact rationals | PROVED (argument re-audited, section 2); arithmetic confirmed | identical: 2^-5.83, 2^-12.65, ..., 2^-53.10 (t = 7) |
| Monte Carlo, old reserve, t = 1, 2 | MEASURED | 1.714e-2 +- 0.012e-2 (bound 1.763e-2); 1.53e-4 +- 0.11e-4 (bound 1.551e-4) |
| Theorem F' : fold-through with a reserve of 662 pads instead of 992 | PROVED (section 3) | |
| its hypothesis (a') holds for EVERY position set outside a challenge event E'_D | PROVED-MOD H-ind (section 4) | Pr[E'_D] <= 19,216 / (2^128 - 1) < 2^-113.7 |
| (a') is sharp in the number of extra words (14) and needs lanes {0,1,2,4,8} | MEASURED (section 4.5) | 603 of 603 at y = 14; 602 at y = 13 |
| matching tail for the new reserve, Pr[t' >= r for some admissible K1] | PROVED (same union bound, section 5) | 2^-15.15, 2^-31.29, 2^-48.02, 2^-65.17, 2^-82.64, 2^-100.37, 2^-118.33 for r = 1..7 |
| **no unopened level-1 row is class B, with nothing assumed about d_x^U** | PROVED-MOD (D_int, H-ind, inherited results; section 6) | **failure <= 2.76e-5 = 2^-15.1** (was 2^-5.83 with the old reserve, and "no bound" before (K_x) was available) |
| same, under the classification E2 of reduced rows | CONDITIONAL (GC, GC2, GC-high, GR) | about 2^-80.3 (was 2^-51.3); dominant term: an alias row with 6 opened positions in its octet and one dead word |

The cap "near 2^-51" of `row-condition.md` was an artefact of reserving the 62-word prefix. With the
smaller reserve the matching tail is no longer the bottleneck for level 1: under E2 the bound is
2^-80.4 from the matching, next to 2^-90.6 from (K_x). Unconditionally in the positions, the level-1 bound
is the probability of one dead word, 2^-15.1; the main lever from here is a proved lower bound on
d_x^U (each proved unit of d_x^U is worth about 16-18 bits, section 6.3; two smaller leads in section 7).

**Not proved here:** any lower bound on d_x^U for all position sets (the other half of the level-1
problem); H-ind and D_int; the inherited results listed in section 1. No Rust was run.

---------------------------------------------------------------------------------------------------
## 1. Setting, inherited results, named hypotheses

Code facts used (read, not run): `compact_mask.rs` l.47-77 (`Layout::visit`): `final_lanes` = 128; for
each final lane lam in [0,128) the positions 2560 + lam + 128 i (i < 236) receive distinct pads drawn by a
partial Fisher-Yates among the 2,032 pads p with p % 128 != lam; lanes are processed independently with a
fresh `available` list. `mod.rs` l.801-812, 813-896 (header batching, per-fold DEEP rows, coefficient rows
`coefficients[0].add(f[0], w[0])`, `coefficients[1].add(f[1] + f[0], w[1] + w[0])`, `bind_low`,
`batch_weights`). Row formulas: the table of `k0.md` section 1 (derived there from `mod.rs` l.797-947 and
`commitment.rs` l.204-219, 266-304), which I re-read against `mod.rs` l.790-905 and against the model
`rk2.c` used below.

Index j = 128 k + 16 l' + l (k block, l' < 8, l < 16), word a = 8k + l'; final lane of j is 16 l' + l. Hence
the 16 coordinates of a word lie in 16 different final lanes and the 128 coordinates of a block in 128
different final lanes. Pad p = 16 a + l belongs to pad word a < 128.

Named hypotheses.

* **D_int** (`row-condition.md` section 2): (pi), (scales), (positions, challenges) mutually independent; pi
  has the mixer's law (up to the modulo-bias factor 1 + 2^-38).
* **H-ind** (`k0.md` section 2): conditionally on (Q0, Q1) the header binding points, DEEP points, pin
  points, fold challenges (x_0 uniform on F \ {0}) and batching scalars are independent and uniform.
* (N): no fold challenge x_g, g = 0..6, is 0 or 1 (all entries of e0 and e1 nonzero). Under H-ind,
  Pr[not N] <= 14 / (2^128 - 1).

Inherited, not re-proved: Theorem R (scales; 2^-99.4); Lemma L (transversal lower bound); Lemma 4.2 of
`row-condition.md` (a_gen(V) <= dim_U T_0 + kappa_0 when all batching scalars are nonzero); Theorem K0 and
Corollary 5.1 of `k0.md` ((K_x) for a fixed row outside a challenge event of probability < 2^-106.6;
over all 2^16 level-1 rows < 2^-90.6; one proof); the second half of the proof of Theorem F (block stage),
which is reproduced in section 3 for completeness; dim D1 <= 108.

---------------------------------------------------------------------------------------------------
## 2. The matching table of `row-condition.md` section 6, recomputed

### 2.1 The argument (re-audited; PROVED)

Graph M(pi, K1): left = the 66 pad words 62..127 (neighbours: own 16 pads), the 8 words of each K_mix block
(for each of its 16 coordinates c, the pad pi(c) if pi(c) >= 992), one vertex for every other mixed block
(128 coordinates); right = pads [992, 2048). K_mix has at most 92 blocks.

1. Defect Hall: deficiency >= t iff some left set S has |N(S)| <= |S| - t. Take S minimal by inclusion.
   Then |N(S)| = |S| - t (otherwise removing any vertex keeps the inequality), and every y in N(S) has at
   least 2 neighbours in S (if y had one neighbour v, S - v would satisfy the inequality). Checked.
2. Let S have i pad words, j mixed words, h block vertices, T = N(S), |T| = i + j + h - t. T contains the 16 i
   own pads, so |T| >= 16 i. The E = 16 j + 128 h mixed edge slots of S all land in (reserved pads) u T, and at
   least 2|T| - 16 i of them land in T.
3. Probability, for fixed S and T. Coordinates of S in one final lane receive distinct pads, uniformly
   without replacement among 2,032; different lanes are independent. At most 985 reserved pads are allowed
   in a lane (992 minus the 7 or 8 reserved pads congruent to the lane mod 128). Bound A:
   Pr[all slots in reserved u T] <= ((985 + |T|)/2032)^E, since prod_{r<n} (w - r)/(2032 - r) <= (w/2032)^n.
   Bound B: reveal the slots of a lane one by one; at most min(j + h, 236) slots of S lie in one lane, so each
   conditional probability to land in T is <= |T|/D and in the reserve <= 985/D with D = 2032 - min(j+h,236) + 1;
   summing over the set of slots that land in T (T and the reserve are disjoint):
   B = sum_{e >= 2|T| - 16 i} C(E,e) (|T|/D)^e (985/D)^(E-e).
4. Union: C(66,i) C(1888,j) C(236,h) C(1056 - 16 i, |T| - 16 i) min(A, B, 1), summed over i <= 66,
   j <= 736 (words of at most 92 blocks; counted among all 1,888 mixed words), h <= 236 - ceil(j/8). Every left
   set of every admissible K1 is counted, so the result bounds Pr[exists admissible K1 with deficiency >= t]
   and needs no independence between pi and the positions.

I found no error. Two remarks: the bound over-counts (j words are chosen among all 1,888 words regardless of
the 92-block limit), which is in the safe direction; and the sum is evaluated in float64 logarithms, terms
below e^-200 being bounded by A alone (also safe; they contribute below 2^-270).

### 2.2 Numbers

`mb2.py old` (a parametrised copy of `matchbound.py`; log `mb_old.log`) reproduces every entry of the table:

| t | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 12 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| log2 bound | -5.83 | -12.65 | -20.07 | -27.90 | -36.05 | -44.46 | -53.10 | -61.92 | -80.05 | -98.71 | -127.44 |

Fixed K1 with 91 mixed blocks: 6.78e-3, 2.29e-5, 2^-62.78 at t = 1, 2, 7, as stated there.

Term by term (`mbcheck.py`, exact rational arithmetic, written separately from `matchbound.py`): the
partial sums over i <= 1, j <= t + 3, h <= 2 are 1.763405e-2, 1.550696e-4, 9.089683e-7 for t = 1, 2, 3, equal
to the full totals to all printed digits. The leading term is (i,j,h) = (0,t,0), |T| = 0:
C(1888,t) (985/2032)^(16 t) ("t dead words": 1.755e-2, 1.539e-4, 8.990e-7); the next is (0, t+1, 0), |T| = 1
(t + 1 words that share one live pad: 8.5e-5, 1.2e-6, 9.7e-9). The largest term with i > 0 is about
5.9e-15 at (15, 736, 0) for t = 1 and 2.3e-31 at t = 7. These large-set terms are negligible here, and they
are the ones that make the bound vacuous when K_mix is allowed 100 blocks (the note's remark that the
recipe needs dim D1 <= about 108).

### 2.3 Monte Carlo (MEASURED; `mc.c`, logs `mc_old_a.log`, `mc_old_b.log`, `mc_old_fixed.log`)

`mc.c` samples pi by the procedure of `Layout::visit` (per lane, partial Fisher-Yates of 236 draws among
2,032; a splitmix64 generator in place of the XOF, no modulo-bias correction), counts dead words (mixed words all of whose 16 pads are reserved) among all 1,888 mixed words, puts
the blocks with dead words into K_mix (filled up to 92 blocks with the lowest other blocks) and computes
the deficiency by augmenting paths. This is a lower bound for the maximum over admissible K1.

| quantity | Monte Carlo | union bound |
|---|---|---|
| Pr[some dead word] (1,200,000 trials, runs a + b) | 20,569 trials = 1.714e-2 (+- 0.012e-2) | 1.755e-2 (leading term), 1.763e-2 (total) |
| Pr[at least 2 dead words] (1,200,000 trials) | 184 trials = 1.53e-4 (+- 0.11e-4) | 1.539e-4 (leading term), 1.551e-4 (total) |
| Pr[deficiency >= 1], K_mix chosen as above (400,000 trials, run a) | 6,920 trials = 1.730e-2 (+- 0.021e-2) | 1.763e-2 |
| Pr[deficiency >= 2], same | 63 trials = 1.58e-4 (+- 0.20e-4) | 1.551e-4 |
| deficiency without a dead word, same | 2 trials (two words with one common live pad) | term (0,2,0) = 8.5e-5 over all words; about 5e-6 for one K1 |
| fixed K_mix = first 92 mixed blocks (150,000 trials): deficiency >= 1 / >= 2 | 1,090 = 7.27e-3 (+- 0.22e-3) / 5 = 3.3e-5 | 6.853e-3 / 2.343e-5 |

In run a the deficiency equalled the number of dead words in every trial except the 2 listed. The dead-word
frequency is 2.4% below the leading term because all 16 lanes of three quarters of the words (l' <= 5,
final lanes below 96) allow 984, not 985, reserved pads (exact value about 1888 * 9.18e-6 = 1.733e-2 before overlaps); the bound uses 985
throughout. The fixed-K_mix run lies 1.9 sigma above its bound (its dead-word frequency, 9.47e-6 per word,
is 1.1 sigma above the exact 9.18e-6..9.29e-6); with one such comparison among six I read this as a
fluctuation, not as a defect of the bound, whose derivation (2.1) has no free constant. Conclusion: the
union bound is tight at t = 1, 2 (within 3%), so the table cannot be improved by better counting; only a
different Sigma changes it. (`mc_new_b.log`, a second run for the new reserve, was stopped unfinished on
the loaded machine and is empty.)

---------------------------------------------------------------------------------------------------
## 3. Theorem F': fold-through with a smaller reserve (PROVED)

Row types as in `hall-specialize.md` section 1: type 0 (arbitrary weight; lane slices a -> w[16a + l]),
type 1 (w[16a + l] = e0[l] g(a)), type 2 (final words). For a functional f on m and a word a write
f(a, l) := the weight of f at coordinate 16 a + l.

**The class map.** For l = 1..15 put d_l(f)(a) := e0[0] f(a, l) + e0[l] f(a, 0) (characteristic 2).
d(f) := (d_l(f))_{l=1..15}, a vector indexed by (l, a), a in A_U (the words of U). d(f) = 0 iff f = e0 (x) g
on U for some g; in particular d vanishes on type-1 and type-2 functionals.

**The lane functionals psi^g, g = 0..3.** psi^g(f)(a) := x_g f(a, 0) + (1 + x_g) f(a, 2^g). Since
e0[2^g] / e0[0] = x_g / (1 + x_g), psi^g(f)(a) = ((1 + x_g)/e0[0]) d_{2^g}(f)(a) under (N).
Let Fn_g be the functionals that factor through the g-times folded message m_g: weights
eq_g(l mod 2^g) w[2^(4-g) a + (l >> g)]. Then
(P1) psi^g vanishes on Fn_{g+1} (lanes 0 and 2^g have the same quotient l >> (g+1), and the eq-factors are
     pi_g (1 + x_g) and pi_g x_g with pi_g := prod_{i<g} (1 + x_i));
(P2) for f in Fn_g with weight w on m_g: psi^g(f)(a) = pi_g (x_g w[2^(4-g) a] + (1 + x_g) w[2^(4-g) a + 1]).

**The reserve.** Sigma_0 := { (a, l) : a < 37, l < 16 } u { (a, l) : 37 <= a < 51, l in {0, 1, 2, 4, 8} }.
These are pads (words a < 51 are pad words): |Sigma_0| = 592 + 70 = 662. The equation set
S := { (l, a) : a < 37, 1 <= l <= 15 } u { (2^g, a) : 37 <= a < 51, g < 4 }, |S| = 555 + 56 = 611; every
d_l(f)(a) with (l, a) in S is a combination of values of f on Sigma_0. eps(f) := (d_l(f)(a))_{(l,a) in S}.

**Theorem F'.** Let T be a set of functionals of types 0/1/2 whose type-0 members are the type-0 rows of
T_0 (646 rows: 592 lanes of opened level-0 rows, 2 header pins, 44 DEEP rows of folds 0..3, 8 coefficient
rows of folds 0..3 at gamma_0 = 0); for instance T = T_0, or T = T_0 + the 8 lanes of a level-1 row.
D := span of the lane slices of the type-0 rows, D1 := span of the block slices of the type-1 members of T and
of all u in D. Assume (N) and
  (a') for every f in the span of the type-0 rows: eps(f) = 0 implies d(f) = 0 (on all words of U);
  (b) a set K1 of blocks such that every word a = 8k + l', k in K1, is covered (some (a, l) in Sigma), and
      D1 -> F^K1 is injective;
  (c) every nonzero block contains a covered word;
and Sigma contains Sigma_0. Then every f in span(T) that vanishes on Sigma vanishes on U:
rank(T|Sigma) = rank_U(T).

Proof. Write f = f_0 + e0 (x) g_1 with f_0 in the span of the type-0 rows and g_1 a functional on m_1 (type-1
and type-2 parts). f vanishes on Sigma_0, so eps(f) = 0; eps(e0 (x) g_1) = 0, so eps(f_0) = 0; by (a')
d(f_0) = 0, hence d(f) = 0: f(a, l) = e0[l] g(a) on U with g(a) := f(a, 0)/e0[0] = u(a) + g_1(a),
u := f_0(., 0)/e0[0] in D. From here the proof is that of Theorem F: if word a is covered by (a, l) in Sigma
then 0 = f(a, l) = e0[l] g(a), so g(a) = 0. Write g = g' + e1 (x) h, g' = u + (type-1 part), block slices of
g' in D1, h from the final words. d'_{l'} := e1[0] g(., l') + e1[l'] g(., 0) = e1[0] g'(., l') + e1[l'] g'(., 0)
lies in D1 and vanishes on K1, so it is 0 by (b); g = e1 (x) t on the nonzero blocks, t = g(., 0)/e1[0]; by (c)
t(k) = 0 for every nonzero block. So g = 0 on the words of U and f = 0 on U. QED

Compared with Theorem F, only (a) "all 16 lanes of 62 words, D injective there" is replaced by (a').
(a) implies (a') for its own Sigma; (a') is weaker because it only asks injectivity on the classes that
the type-0 rows actually produce (dimension 603, not 15 * 61 = 915).

Remark (scope). For T = T_0 + lanes of a level-0 row x there is a 38th positional slice; the same proof
works with 38 full words and words 38..51 (678 pads). Not needed: level 0 is already at 2^-98.6.

---------------------------------------------------------------------------------------------------
## 4. (a') holds for every position set outside a challenge event (PROVED-MOD H-ind)

**Proposition A'.** Fix any position sets Q0 (37 distinct level-0 positions) and Q1. There is a polynomial
Delta' in the challenges (header points, level-0 DEEP points of folds 0..3, x_0..x_3, the batching scalars
d_1, d_2 and those of folds 0..2), not the zero polynomial, of total degree <= 19,216, such that (a') holds
wherever Delta' != 0 and (N) holds. Under H-ind, Pr[E'_D] := Pr[Delta' = 0] <= 19,216/(2^128 - 1) < 2^-113.7.
E'_D does not depend on the level-1 row x (the type-0 rows of T_0 + lanes(x) are those of T_0), so there is
no union over rows.

### 4.1 Reduction to one minor

Let R0 be the free space on the 646 type-0 rows and delta, eps the linear maps R0 -> (classes d on A_U),
R0 -> F^S induced by d and eps. eps factors through delta (eps is a set of coordinates of d). (a') is
ker eps = ker delta, i.e. rank eps = rank delta.

*Upper bound, all challenge values.* rank delta <= 603. Indeed 43 formally independent combinations of
rows lie in ker delta for every value of the challenges:
(i) 37: sum_l e0[l] (lane l of opened row p) = e0 (x) ev_p;
(ii) 5: (1 + x_3) (even DEEP row) + x_3 (odd DEEP row) of each fold-3 point, which is the functional
    m -> <m_4, basis.at(z)> (type 1);
(iii) 1: c0_3 + x_3 L_3 + x_3 (1 + x_3) c1_3 = <m_4, bind(w_3)> (type 1; `k0.md` section 3), where L_3 = <m_3, w_3>
    is, by the recursion L_0 = d_1 H_1 + d_2 H_2, L_{f+1} = G_f (c0_f + x_f L_f + x_f (1 + x_f) c1_f) + sum_s
    gamma_{f,s} ((1 + x_f) even_{f,s} + x_f odd_{f,s}), a formal combination of the header rows, the DEEP rows
    and the coefficient rows of folds 0..2. It has coefficient 1 on c0_3, which occurs in none of (i), (ii).
So rank delta <= 646 - 43 = 603.

*Lower bound where a minor does not vanish.* The matrix of eps (646 x 611) has entries
e0[0] f(a, l) + e0[l] f(a, 0), polynomials in the challenges. If one 603-minor is nonzero at a challenge value
then 603 <= rank eps <= rank delta <= 603 there, so (a') holds. Delta' := that minor. It remains to show
that some 603-minor is not the zero polynomial, for every Q0; for this it is enough to exhibit one point,
over any extension field of F, where rank eps >= 603 (section 4.3), and to choose the minor on 555 positional
rows and 48 challenge rows there (possible because the positional rows have eps-rank 555 at that point).

*Degree.* Entry degree <= 4 + (degree of the row weight at words a <= 50). Positional rows: 4 each,
555 * 4 = 2,220. Challenge rows (weights from the table of `k0.md` section 1): header z^l X_a(z^16): <= 815;
fold-0 DEEP z^(l>>1) X_a(z^8): <= 407; fold-1 DEEP eq_1 X_{l>>2}(z) X_{4a}(z): <= 204; fold-2: <= 103; fold-3:
<= 53; coefficient rows of fold f <= 3: sources of degree <= 815, at most f + 1 batching scalars, f binds and
eq_f: <= 825. The 48 rows of largest degree among the 54: 8 * 829 + 2 * 819 + 12 * 411 + 12 * 208 + 10 * 107 +
4 * 57 = 16,996. Total <= 19,216. Schwartz-Zippel with x_0 on F \ {0}: <= 19,216/(2^128 - 1).

### 4.2 Sources and the elements used

A *source* s alive at level f (`k0.md` section 1) is a vector u_s^(f) on m_f with odd(u_s^(f)) = rho_{f,s}
even(u_s^(f)); T_{f,s} := even(u_s^(f)), E_{f,s} := <even m_f, T_{f,s}>, O_{f,s} := <odd m_f, T_{f,s}>,
l_{f,s} := <m_f, u_s^(f)> = E_{f,s} + rho_{f,s} O_{f,s}. Folding: u_s^(f+1) = (1 + x_f + x_f rho_{f,s}) T_{f,s}
re-indexed, so
(S1) T_{f,s}(index 2^(3-f) a) = kappa_{f,s} v_s(a) with kappa_{f,s} a product of factors (1 + x_i + x_i rho_{i,s}),
     where v_s is the *slice vector* of s: v_s(a) = X_a(z^16) (header source), X_a(z^8) (fold-0 point),
     X_{4a}(z) (fold-1 point), X_{2a}(z) (fold-2 point), X_a(z) (fold-3 point);
(S2) rho_{f,s} = z^(2^f) (header), z^(2^(f-1)) (fold-0 point, f >= 1); so rho_{2,s} = rho_{1,s}^2 for both kinds;
(S3) by (P2): psi^f(E_{f,s}) = pi_f x_f T', psi^f(O_{f,s}) = pi_f (1 + x_f) T',
     psi^f(l_{f,s}) = pi_f (x_f + (1 + x_f) rho_{f,s}) T', where T'(a) := T_{f,s}(2^(3-f) a) = kappa_{f,s} v_s(a).
Rows in these terms: header row H_s = l_{0,s}; the even DEEP row of a fold-f point z is the functional of
m_f with weight [index even] u(index >> 1), u the source it becomes at level f + 1, so by (P2)
psi^f(even DEEP row)(a) = pi_f x_f v(a) with v its slice vector; (1 + x_f) even + x_f odd = l_{f+1,s};
c0_f = sum_s C_{s,f} E_{f,s}, c1_f = sum_s C_{s,f} (1 + rho_{f,s}) (E_{f,s} + O_{f,s}), sums over the sources of
level <= f with C_{s,f} the product of batching scalars of (1.1) in `k0.md`.

### 4.3 The witness point

Work over K := F(all challenge variables), i.e. all challenges are independent transcendentals, except
that the following batching scalars are specialised: G_0 = G_1 = G_2 = 1; the fold-0 batching scalars of the
DEEP points 2..6 of fold 0 are 0; all batching scalars of the DEEP points of folds 1 and 2 are 0. (A minor
that is nonzero after specialisation is a nonzero polynomial.) Three sources are then switched on in the
coefficient rows of folds 0..3: the two header sources h_1, h_2 (coefficients d_1, d_2) and the first fold-0
point phi (coefficient g). Write r_s := rho_{1,s}: r = z_1^2, z_2^2, z_phi, three independent transcendentals.

*Step 1 (positional block).* On the columns (l, a), a < 37, the rows "lane l' of opened row p", l' = 1..15,
form the matrix e0[0] (I_15 (x) V), V = (X_a(alpha_p))_{a<37, p in Q0}, invertible: deg X_a = a and the 37
points are distinct. So the positional rows have eps-rank 555 on these columns.

*Step 2 (functionals that kill the positional rows).* P := span{ev_p restricted to words [0,51)} has
dimension 37 (step 1). Let Phi := the 14-dimensional space of functionals on F^51 vanishing on P; it is
defined over F. For phi in Phi and g < 4, (phi (x) psi^g)(f) := phi((psi^g(f)(a))_{a<51}) is a combination of
the coordinates of eps (psi^g uses lanes 0 and 2^g of words a < 51, all in Sigma_0), and it vanishes on every
positional row (psi^g of a lane of row p is a multiple of ev_p). Therefore
rank eps >= 555 + rank C, where C: (span of the 54 challenge rows) =: RR -> (K^14)^4,
C = (C_0, .., C_3), C_g(f) := (phi_j(psi^g(f)))_{j<14}. Identify K^14 with Y := K^51 / P.

*Step 3 (triangular lower bound).* RR_g := RR n Fn_g. By (P1), C_{g'} vanishes on RR_g for g' < g. Hence if
B_g, g = 0..3, are subsets of RR_g such that C_g(B_g) is linearly independent in Y, then C is injective on
the span of the union: rank C >= sum |B_g|.

*Step 4 (independence in Y).* **Lemma 4.4** (`k0.md`): if S is a proper subspace of K_0^n and b(z) a vector
of polynomials over F of pairwise distinct degrees, z transcendental over K_0, then b(z) is not in S.
All five kinds of slice vector have entries of pairwise distinct degrees on the words a < 51 (16a, 8a, 4a,
2a, a). So for any family of at most 14 slice vectors at distinct (independent transcendental) points,
their images in Y are linearly independent: add them one at a time to P (dimension 37, defined over F);
the span so far has dimension < 51.

The sets (all scalars written are nonzero elements of K):

* B_0 (8 elements of RR): H_1, H_2 and the even DEEP rows of the 6 fold-0 points.
  C_0-images: (x_0 + (1 + x_0) z_s) v_{h_s}; x_0 v_i. 8 slice vectors at 8 distinct points: independent
  (37 + 8 <= 51).
* B_1 (14 elements of RR_1): l_{1,h_1}, l_{1,h_2}; l_{1,i} for the 6 fold-0 points ((1 + x_0) even + x_0 odd of
  their DEEP rows); the even DEEP rows of the 6 fold-1 points.
  l_{1,h_s} is in RR: H_s = E_{0,s} + z_s O_{0,s}, c0_0 = d_1 E_{0,1} + d_2 E_{0,2},
  c1_0 = sum d_s (1 + z_s)(E_{0,s} + O_{0,s}); the 4 x 4 coefficient matrix has determinant
  d_1 d_2 (z_1 + z_2)(1 + z_1 z_2) up to sign (`k0.md` section 6), nonzero in K, so E_{0,s}, O_{0,s} are in RR and
  l_{1,h_s} = (1 + x_0 + x_0 z_s)((1 + x_0) E_{0,s} + x_0 O_{0,s}).
  C_1-images by (S3): nonzero multiples of v_{h_1}, v_{h_2}, v_i (6 fold-0 points), v'_i (6 fold-1 points):
  14 slice vectors at 14 distinct points, 37 + 14 = 51: independent. (This is where 14 extra words are needed.)
* B_2 (14 elements of RR_2): l_{2,i} for the 6 fold-1 points; the even DEEP rows of the 5 fold-2 points; and
  Xi, c0_2, c1_2, where
  Xi := sum_{s in {h_1,h_2,phi}} C_s (r_s / A_s) l_{2,s},  A_s := r_s + x_1 (1 + x_1)(1 + r_s)^2,  C_s = d_1, d_2, g.
  Xi is in RR: l_{1,s} is in RR for the three sources; c0_1 + sum_s C_s l_{1,s} = sum_s C_s r_s O_{1,s} =: Omega is in
  RR (c0_1 = sum C_s E_{1,s}, E = l + r O); and l_{2,s} = (1 + x_1 + x_1 r_s)((1 + x_1) E_{1,s} + x_1 O_{1,s})
  = (1 + x_1 + x_1 r_s)(1 + x_1) l_{1,s} + A_s O_{1,s}, so Xi = Omega + (a combination of the l_{1,s}).
  With the specialisation, c0_2 = sum_s C_s E_{2,s} and c1_2 = sum_s C_s (1 + r_s^2)(E_{2,s} + O_{2,s}) over the
  same three sources. C_2-images by (S3), (S2): the 11 DEEP elements give nonzero multiples of v'_i and v''_i;
  the other three give sum_s C_s kappa_{2,s} pi_2 c_s v_s with coefficient rows
  c_s = r_s (x_2 + (1 + x_2) r_s^2)/A_s (Xi),  x_2 (c0_2),  1 + r_s^2 (c1_2).
  The 14 slice vectors v'_i (6), v''_i (5), v_{h_1}, v_{h_2}, v_phi are independent in Y (37 + 14 = 51), and the
  3 x 3 matrix (c_s) is invertible: its rows are f(r_s), x_2, 1 + r_s^2 with
  f(r) = r (x_2 + (1 + x_2) r^2)/(r + c (1 + r^2)), c = x_1 (1 + x_1) != 0. The functions f, 1, r^2 are linearly
  independent over F(x_1, x_2): if f = alpha + beta r^2 then r x_2 + (1 + x_2) r^3 = (alpha + beta r^2)(c + r + c r^2),
  whose r^4 coefficient gives beta c = 0, and then the r^3 coefficient gives 1 + x_2 = 0. For linearly
  independent rational functions and independent transcendental arguments r_s the alternant det(f_i(r_s)) is
  nonzero. So the 14 images are independent.
* B_3 (12 elements of RR_3): l_{3,i} for the 5 fold-2 points; the even DEEP rows of the 5 fold-3 points; c0_3,
  c1_3. With the specialisation c0_3 = sum_s C_s E_{3,s}, c1_3 = sum_s C_s (1 + rho_{3,s})(E_{3,s} + O_{3,s}).
  C_3-images: nonzero multiples of v''_i, v'''_i, and sum_s C_s kappa_{3,s} pi_3 c_s v_s with c_s = x_3 (c0_3),
  1 + rho_{3,s} (c1_3). The 13 slice vectors are independent in Y (37 + 13 = 50), and the 2 x 3 matrix (c_s) has
  rank 2 because the rho_{3,s} are not all equal. So the 12 images are independent.

rank C >= 8 + 14 + 14 + 12 = 48 and rank eps >= 603 at the witness point. This proves Proposition A'.

What the proof uses about positions: the 37 opened points alpha_p are distinct (they are: `BTreeSet`,
`from_bits` injective) so that V is invertible; otherwise P is an arbitrary 37-dimensional subspace
defined over F. No "generic position" is used.

### 4.4 Why these numbers

The classes of the 54 challenge rows have dimension 48 and a filtration by folding depth with graded
dimensions (8, 14, 14, 12) (the sets B_g above are bases of the graded pieces). The last piece lives in a
one-dimensional lane space, so at least 12 words beyond the 37 are necessary for any reserve made of a
prefix; with one lane functional per piece, max(8, 14, 14, 12) = 14 words are needed, and 5 lanes
{0, 1, 2, 4, 8} carry the four functionals psi^g. 16 lanes on 12 extra words (784 pads) would also do, and is
worse. A lower bound for this framework: at least 592 + 48 + 12 = 652 reserved pads; the construction uses 662.

### 4.5 Exact computations (MEASURED; `rs.c` = `consolidate/rk2.c` plus the checks `-D`, `-S`, `-smin`, `-wit`)

Direct check of (a'): rank of delta on the 128 pad words and rank of eps on S, gamma_0 = 0, all batching
scalars random (`batD.log`):

| quantity | value, identical in all 11 position sets |
|---|---|
| rank of delta on the 128 pad words | 603 |
| rank of eps on S (Sigma_0: 37 full words, 14 words with lanes {0,1,2,4,8}) | **603** |
| same with 13 extra words | 602 |
| same with lanes {0,1,2,4} or {0,1,2,8} on the 14 words | 591 |
| lanes {0,5,10,15} on the 14 words | 597 |
| all 16 lanes on 12 / on 11 extra words | 603 / 602 |
| 36 full words and 15 extra words | 592 |
| old reserve (62 full words) | 603 |

Position sets: random (seeds 41, 42, 43); p0 = 0..36; p0 = 0..6; p0 = 8000..8007; p0 = 17..23 with p1 = 3;
p1 = 0..27; p0 = 32..38, 40..46 with p1 = 4, 5; p0 = 131035..131071; p0 = {0..16, 32, 64, .., 65536}.

So rank delta = 603 and (a') holds in 11 of 11, and each parameter of Sigma_0 is sharp: 13 extra words lose 1,
dropping lane 4 or 8 loses 12, 36 full words lose 11.
Witness point of 4.3 (`wit44.log`, seed 44, only h_1, h_2, phi switched on): delta 603, eps 603, 602 with 13 words.

End to end (`smin41.log`, `batS.log`): rank of T_0 + lanes(x1) on the minimal set of Theorem F'
(Sigma_0, one random coordinate of each pad word 51..127, of each word of the first 92 mixed blocks, and of one
word of each other block; 1,619 coordinates; D1 has full rank on this K1 in every case) against the old
Theorem-F set with the same K1 (1,938 coordinates), which equals rank_U by Theorem F:

| position set | nc | coef | + lanes x1 | new = old |
|---|---|---|---|---|
| seeds 41, 42, 43 | 1113 | 13 | 7 | yes (1133) |
| p0 = 0..36, x1 = 1 | 1109 | 13 | 0 | yes (1122) |
| p0 = 0..6, x1 = 0 | 1113 | 13 | 0 | yes (1126) |
| p0 = 0..3, x1 = 0 | 1113 | 13 | 3 | yes (1129) |
| p0 = 17..23, p1 = 3, x1 = 2 | 1113 | 13 | 0 | yes (1126) |
| p0 = 8000..8007 | 1112 | 13 | 7 | yes (1132) |
| p0 = 32..38, 40..46, p1 = 4, 5, x1 = 6 | 1113 | 13 | 0 | yes (1126) |
| p1 = 0..27, x1 = 28 | 1113 | 13 | 0 | yes (1126) |

Seed 41 on a larger set (Sigma_0 plus one coordinate of every other nonzero word, 2,627 coordinates): 1133.
A full-U run (32,256 coordinates) was started twice and abandoned on the shared machine; the comparison
above is against the old Theorem-F set, not against all of U. (In these end-to-end sets 13 or 12 extra
words still give full rank: the covering coordinates add equations; (a') is sufficient, not necessary, for
the conclusion of Theorem F'.)

---------------------------------------------------------------------------------------------------
## 5. The matching for the new reserve (PROVED; `mb2.py new`, log `mb_new.log`)

R := the 662 pads of Sigma_0. Graph M'(pi, K1), K1 = the 16 pad blocks + K_mix:
left = the 77 pad words 51..127 (neighbours: own 16 pads, none reserved); the 8 words of each K_mix block
(neighbours pi(c) not in R, c its 16 coordinates); one vertex per other mixed block (128 coordinates).
Right = the 1,386 pads outside R. Pad words 0..50 are covered by Sigma_0 itself. K_mix completes the pad
blocks to an information set of D1: D1 restricted to the pad blocks has rank 16 (28 + 1 untwisted points,
prefix k < 16, Vandermonde; `row-condition.md` section 3), so |K_mix| = dim D1 - 16 <= 92 (91 for a level-1 row).
Left size <= 77 + 736 + 144 = 957 <= 1,386.

Sigma* := Sigma_0 + one coordinate for each left vertex (the matched one where the vertex is matched).
Sigma* satisfies (b), (c) and contains Sigma_0. Sigma := Sigma* minus the coordinates of the t' unmatched
vertices is a partial transversal of the pad clusters (the pads of Sigma_0 are their own clusters and
are not neighbours of any left vertex; matched pads are distinct).

Union bound: the argument of 2.1 word for word, with 992 -> R, 985 -> 658, 1056 -> 1386, 66 -> 77.
The constant 658: R meets every residue class mod 128 in at least 4 pads (blocks 0..3 lie in R), so at most
662 - 4 = 658 reserved pads are allowed in a lane.

| r | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| Pr[t' >= r for some admissible K1] <= | 2.760e-5 | 3.806e-10 | 3.497e-15 | 2.409e-20 | 1.327e-25 | 6.085e-31 | 2.391e-36 | 8.219e-42 |
| log2 | -15.15 | -31.29 | -48.02 | -65.17 | -82.64 | -100.37 | -118.33 | -136.48 |
| old reserve, log2 | -5.83 | -12.65 | -20.07 | -27.90 | -36.05 | -44.46 | -53.10 | -61.92 |

Leading term C(1888, r) (658/2032)^(16 r): a mixed word is dead with probability <= 1.46e-8 instead of
9.3e-6. Exact rational recomputation of the leading terms (`mbcheck.py`): 2.759604e-5, 3.805655e-10,
3.496966e-15. Monte Carlo (`mc.c -mode 1`, `mc_new_a.log`): 10 trials with a dead word in 400,000
(expected from the bound: 11.0); no trial with two.
Multiply by 1 + 2^-38 for the modulo bias of the mixer.

---------------------------------------------------------------------------------------------------
## 6. Level-1 rows: theorem and joint bound

### 6.1 Theorem 5.2' (PROVED-MOD the inherited results)

Assume (N), all batching scalars nonzero, not E'_D. For every unopened level-1 row x and every admissible
K1,  d_x^gen >= d_x^U - kappa_0 - t'(pi, K1).

Proof. As Theorem 5.1/5.2 of `row-condition.md` with Theorem F' in place of Theorem F: T' := T_0 + lanes(x);
rank(T'|Sigma*) = rank_U(T') (Theorem F' with Proposition A'); removing t' coordinates,
rank(T'|Sigma) >= rank_U(T') - t'; Lemma L and gamma_0 = 0: a'_gen >= rank_U(T') - t' = dim_U T_0 + d_x^U - t';
Lemma 4.2: a_gen <= dim_U T_0 + kappa_0. QED

Consequence, as in `row-condition.md`: if (K_x) holds (then kappa_0 = 0), x can be gen-B only if
1 <= d_x^U <= t'; d_x^U = 0 gives class S; and d_x^U <= 7 always (the e1-combination of the 8 lanes is a
combination of final words).

### 6.2 The joint bound (PROVED-MOD D_int, H-ind, inherited results)

Let t'_max(pi) := max over K_mix with at most 92 blocks of t'(pi, K1); it is a function of pi alone, and
p_r := Pr[t'_max >= r] is bounded by the table of section 5. Let
E_r := {some unopened level-1 row has d_x^U = r}, r = 1..7, an event in (positions, challenges) only
(d_x^U is free of pi and of the scales). Then

    Pr[some unopened level-1 row is class B]
      <= sum_{r=1}^{7} Pr[E_r and t'_max >= r] + Pr[E'_D] + Pr[not N] + Pr[a batching scalar is 0]
         + Pr[(K_x) fails for some x] + Pr[Theorem R's event]
      <= sum_{r=1}^{7} Pr[E_r] p_r (1 + 2^-38) + 2^-113.7 + 2^-124 + 2^-121 + 2^-90.6 + 2^-99.4.

Independence used: **only "pi is independent of (positions, challenges)"** (part of D_int), to factor
Pr[E_r and t'_max >= r] = Pr[E_r] Pr[t'_max >= r]. Because the matching bound is uniform over K1, no further
independence between pi and the choice of K1 (which depends on positions, challenges and x) is needed.
H-ind is used for E'_D, (N), (K_x); D_int's independence of the scales for Theorem R. If only cumulative
bounds Q_r >= Pr[some unopened level-1 row has 1 <= d_x^U <= r] are known, the same argument gives
sum_r (Q_r - Q_{r-1}) p_r = sum_{r=1}^{7} Q_r (p_r - p_{r+1}) (p_8 := 0, Q_7 <= 1).

### 6.3 Numbers (`joint.py`, log `joint.log`)

**Unconditional in the positions (nothing known about d_x^U beyond d_x^U >= 1 for a gen-B candidate).**
E_r is bounded by 1 and the events {t'_max >= r} are nested, so

    Pr[some unopened level-1 row is class B] <= p_1 (1 + 2^-38) + 2^-90.6 + 2^-99.4 + ... <= 2.76e-5 = 2^-15.1.

Status PROVED-MOD: D_int (law of pi, scales), H-ind, and the inherited Theorem R, Lemma L, Lemma 4.2, (K_x)
for all level-1 rows (`k0.md` Corollary 5.1), dim D1 <= 108. With the old reserve the same statement gives
2^-5.83. This is the explicit proved level-1 bound of this note.

**What a proved lower bound on d_x^U would buy.** If it is proved that, outside an event of probability
q, every unopened level-1 row has d_x^U = 0 or d_x^U >= r_0, the bound becomes p_{r_0} + q:

| r_0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| p_{r_0} | 2^-15.1 | 2^-31.3 | 2^-48.0 | 2^-65.2 | 2^-82.6 | 2^-100.4 | 2^-118.3 |

**Conditional on E2** (`hall-exceptional.md` Theorem E2: hypotheses GC, GC2, GC-high, GR; positions uniform
subsets, independent between the trees). Under E2: rows 0, 1 have d = 7 - min(7, n_P); rows 2, 3 follow the
shell-1 formulas; a row of shell c >= 2 with j opened rows in the shell has
7 - d <= (number of opened level-0 positions of the shell outside its 2^c - j - 1 fullest octets), hence
d <= r forces n_c >= l + (2^c - j - 1) ceil(l/(j + 1)), l = 7 - r; rows >= 256 are never reduced. Exact
hypergeometric evaluation:

| r | Pr[E_r], rows 0..3 (exact under E2) | shells >= 2 (upper bound for d <= r) | p_r new | product new | p_r old | product old |
|---|---|---|---|---|---|---|
| 7 | <= 1 | | 2^-118.33 | 2^-118.33 | 2^-53.10 | 2^-53.10 |
| 6 | 2^-7.79 | 2^-31.19 | 2^-100.37 | 2^-108.17 | 2^-44.46 | 2^-52.26 |
| 5 | 2^-17.81 | 2^-41.03 | 2^-82.64 | 2^-100.45 | 2^-36.05 | 2^-53.86 |
| 4 | 2^-28.68 | 2^-51.94 | 2^-65.17 | 2^-93.85 | 2^-27.90 | 2^-56.58 |
| 3 | 2^-40.26 | 2^-64.01 | 2^-48.02 | 2^-88.28 | 2^-20.07 | 2^-60.33 |
| 2 | 2^-52.51 | 2^-73.48 | 2^-31.29 | 2^-83.80 | 2^-12.65 | 2^-65.16 |
| 1 | 2^-65.39 | 2^-83.31 | 2^-15.15 | 2^-80.53 | 2^-5.83 | 2^-71.21 |
| sum | | | | **2^-80.38** | | **2^-51.30** |

So under E2: Pr[some unopened level-1 row is class B] <= 2^-80.38 + 2^-90.6 + 2^-99.4 + ... = about 2^-80.3
(CONDITIONAL). The old figure "about 2^-51" is confirmed as 2^-51.30. With the new reserve the order of the
terms is reversed: the generic rows (r = 7) contribute 2^-118 and the worst event is "6 of the 37 opened
level-0 positions in one alias octet ([0,8) or [8,16)), its level-1 row unopened, and one dead word".

Which of these inputs are proved: the p_r (proved); Pr[E_r] as upper bounds: none (E2 is unproved in the
direction needed here, d_x^U >= the stated value). `hall-exceptional.md` proves the opposite direction (the
identities exist, so the stated reductions do occur): the exceptional probabilities of its section 7 are
proved lower bounds for the events "some row is reduced" and conditional upper bounds.

---------------------------------------------------------------------------------------------------
## 7. Leads (not proved)

1. **Movable extra words.** In section 4 the 14 extra words can be any 14 pad words outside [0,37) (Lemma 4.4
   needs only distinct degrees; Phi is the annihilator of P on the chosen 51 words), and the base lane 0 can
   be any lane b with lanes b xor {0,1,2,4,8}. So a word that is dead only because of the 70 extra pads can
   be revived by moving them, for every position set. Only words with all 16 pads in the 592-pad core
   remain: about 1888 (588/2032)^16 = 4.6e-6 = 2^-17.7 instead of 2^-15.1. This needs a matching argument in
   which Sigma_0 depends on pi; not done. Gain about 2.5 bits per unit of t'.
2. **Movable core at a positional price.** Replacing one coordinate (a, l) of the core by (a'', l) and (a'', 0)
   needs the 37 vectors ev_p to be independent on ([0,37) - {a}) u {a''}. For uniform positions this fails
   with probability at most 37 a''/(2^17 - 36) (reveal the positions one at a time: the next ev_p must avoid
   the roots of a nonzero polynomial of degree <= a''), which is a rigorous positional bound of about 1% to
   3.6%, independent of pi under D_int. It would turn "one core-dead word" into "one core-dead word and a
   1%-event": about 2^-23 unconditionally. Not worked out.
3. **Adaptive K1.** A dead word in block k is harmless if K1 can avoid k, i.e. unless D1 has a nonzero element
   supported on the dead blocks. Outside a challenge event this is a statement about the positional part of
   D1 alone, and it is false for some position sets (b(0) = c(0) = delta_0), so it needs the same positional
   analysis as d_x^U.
4. **A structural fact that may help the other half.** If d_x^U < 7 then (lane-lemma argument of
   `row-condition.md` section 10 item 2) c(x) restricted to the nonzero blocks lies in the block-slice span of
   T_0, a space of dimension <= 106 < 252. Its annihilator contains a nonzero polynomial of degree < 256 in the
   novel basis, so for every transcript at most 255 level-1 rows can be reduced. This does not bound the
   probability that one exists.

---------------------------------------------------------------------------------------------------
## 8. Gaps and cautions

1. No proved bound on Pr[E_r] for r <= 6. The unconditional level-1 bound is therefore p_1 = 2^-15.1.
2. H-ind and D_int are assumed. The header binding points and pi are both derived from the mixer seed
   (different hash domains); their independence is part of D_int / the random-oracle idealisation.
3. Proposition A' is a paper proof with one audit (mine). Its numerical support is 11 position sets for
   (a') and 10 for the end-to-end rank, all with rank comparisons against the old Theorem-F set rather than
   against all 32,256 coordinates of U.
4. The model `rs.c` is `rk2.c` (the builder of `rk.c`); it was not compared with the executing prover.
   `kr.c` (the independent builder) was not extended.
5. Inherited and not re-audited: Theorem R, Lemma L, Lemma 4.2, (K_x) (one proof), dim D1 <= 108, the block
   stage of Theorem F (reproduced in section 3, and I checked it).
6. Degree count of Delta' (19,216) uses generous per-row bounds; irrelevant at this level.
7. The union bound of sections 2, 5 is evaluated in floating point (float64 logarithms); leading terms
   were confirmed in exact rationals.
8. One profile, one data size. The counts 37, 14, 48 = 8 + 14 + 14 + 12 and the lanes {0,1,2,4,8} depend on
   the per-fold sample counts 6, 6, 5, 5 and on 4 level-0 folds.

---------------------------------------------------------------------------------------------------
## 9. Files (`/tmp/claude-0/s/819529963963/scratchpad/l1/match/`)

| file | content |
|---|---|
| `mb2.py`, `mb_old.log`, `mb_new.log`, `mb_old.json`, `mb_new.json` | union bound, old and new reserve |
| `mbcheck.py` | exact rational recomputation of the leading terms |
| `mc.c`, `mc_old_a.log`, `mc_old_b.log`, `mc_old_fixed.log`, `mc_new_a.log` (`mc_new_b.log` empty, run stopped) | Monte Carlo of the mixer and the matching |
| `rs.c` (binaries `rs2`, `rs3`), `batD.sh`, `batD.log`, `batS.sh`, `batS.log`, `smin41.log`, `wit44.log` | exact ranks: (a') directly, Theorem F' end to end, witness point |
| `joint.py`, `joint.log` | joint bound |
