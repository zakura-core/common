# The row condition: consolidated account after review

Scope: one corrected account built from `beta-research.md`, `hall-specialize.md` (route A),
`hall-matroid.md` (route B), `hall-exceptional.md`, `hall-lab.md`, `hall-lean-rt.md` and the two reviews
`hall-review-algebra.md`, `hall-review-probability.md`, plus new work done for this note (sections 4-7).
Code read for this note: `crates/hinoki/src/pcs/beep/mod.rs` l.725-1010 (`prove_or_verify`) and
`compact_mask.rs` l.1-110 (`Layout::visit`). NOT read: `docs/zk-unsalted.md`, `formal/notes/synthesis.md`,
`formal/README.md`, `formal/experiments/rank/README.md`; statements attributed to them are second-hand.
Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/hall/consolidate/`. Nothing in the repo was changed.

Status words: PROVED (complete argument here or in the cited note, after the review repairs),
PROVED-MOD (complete except for a named hypothesis), MEASURED (exact rank computations on a structural
model, finitely many transcripts), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**beta is not bounded at a cryptographic level. It is now bounded, by proof, at about 2^-12.6 for one of
the two trees, and the remaining distance to a cryptographic bound is one explicit rank statement.**

Profile: Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only. Model: D_int (pad
selection pi, scales, positions and challenges as independent as the idealised Fiat-Shamir analysis
makes them; section 1).

| statement | rows | status | number |
|---|---|---|---|
| no unopened row is class B | level-0 tree (2^17 rows, 16 lanes) | **PROVED** | **<= 1.56e-4 = 2^-12.65** |
| same | level-0 tree | PROVED-MOD (K0) | <= about 2^-98 (only field-size terms left) |
| same | level-1 tree (2^16 rows, 8 lanes) | PROVED-MOD (K) and E2's hypotheses | about 2^-51 (conditional estimate) |
| same | level-1 tree | unconditional | **no bound** |
| pair clause, other profiles, small data | | not covered | |

(K0) is one pi-free, scale-free rank statement: the 14 fold-coefficient rows have rank 13 modulo the
other view rows. It held in 25 of 25 exact computations, including 10 hand-built exceptional position
sets. It is not proved. Every unit of that rank that gets proved improves the unconditional level-0
bound by roughly 8-9 bits (table in section 6): rank 0 proved gives 2^-12.65 (today), rank 13 gives 2^-127
before field-size terms.

Before this note the proved bound was "none" (route A's recipe failed with probability 0.75% and needed
the unproved rank hypothesis (H1) as well). What changed: (i) a lane lemma that proves the level-0 part
of (H1) outright; (ii) the observation that the specialised argument tolerates a deficient matching, so
that the 1.8% "dead word" event stops being fatal; (iii) a rigorous union bound for the matching.

---------------------------------------------------------------------------------------------------
## 1. What the row condition is, and why it matters (plain account)

Hinoki commits to a message by Merkle trees whose leaves are rows of field elements. Normally each leaf
is hashed together with a random salt, so an unopened leaf hash tells the verifier nothing. The question
is whether the salts can be dropped. Without salts, an unopened leaf hash H(row) is a deterministic
function of the row, and the verifier can test guesses: "if the witness were W, this row would be R;
does H(R) match?". That is harmless exactly when the row still has unpredictable randomness in it after
everything the verifier legitimately saw.

The protocol hides the witness with 2048 random pad words, mixed into every data word with random
scales. The verifier's view (opened rows, DEEP evaluations, sumcheck coefficients, final message) is a
set of linear functionals of the committed message. For an unopened row x, compare ranks before and
after adding the lanes of x to the view, once counting only the pad randomness (a, a') and once counting
pads and data together (b, b'):

* class H (hidden): a' > a. The row contains pad randomness the view does not determine. Its hash is a
  hash of something with >= 128 bits of fresh entropy. Safe.
* class S (simulable): b' = b. The row is a known linear function of things the verifier already has.
  The simulator can recompute it. Safe, but the simulator must actually do so.
* class B (bad): a' = a and b' > b. The row is fully determined by the view plus the witness, and does
  depend on the witness. One hash evaluation then tests a guess about witness data. This is a real leak.

**The row condition** is: no unopened row of either tree is class B. beta is the probability, over the
prover's randomness and the Fiat-Shamir challenges, that it fails. The unsalted ZK theorem has beta as an
additive term in the simulation error.

**The concern.** Three things make this uncomfortable.
1. Experiments cannot settle it. Every sampled transcript had all rows in class H (or S), but sampling
   distinguishes beta = 2^-10 from beta = 0 only after about a thousand independent transcripts and can
   never distinguish 2^-40 from 2^-100. A security claim needs a proof.
2. Class B is not impossible. Explicit position sets with class-B rows exist (probabilities about 2^-4180
   and smaller, section 8), and reduced rows (rows with less hidden randomness than normal) occur with
   probability about 2^-7.5. So the truth is "small", not "zero", and the proof has to control genuinely
   exceptional configurations.
3. The mathematical content is awkward: the pad selection pi is random and unstructured, the code is
   structured, and the question is whether a 1,150-dimensional structured space of functionals keeps its
   rank when 32,256 coordinates are collapsed onto 2,048 pads along pi. That is a matroid-transversal
   (Hall/Rado) condition, which is where the names below come from.

---------------------------------------------------------------------------------------------------
## 2. Setting and notation (corrected)

N = 2^15 words. Pads P = [0,2048). Zero region [2048,2560). Mixed region M = [2560,N) (236 blocks of 128;
filler = [2560,2668) has no data term). (hall-specialize wrote [2048,2668)/[2668,N); that was a typo.)
U = P u M, |U| = 32,256. Message index j = 128k + 16l' + l; word a = 8k + l' (16 coordinates); block k
(8 words). Final lane of j is j mod 128.

`m[j] = r_j` on P; `m[pos] = D[pos] + s(pos) r_{pi(pos)}` on M. Mixer (`Layout::visit`): for each final
lane, a partial Fisher-Yates draw of 236 distinct pads among the 2032 pads with `pad % 128 != lane`,
independently across lanes; scales uniform nonzero. `u64 % remaining` has modulo bias; all probabilities
over pi below carry a factor <= 1 + 2^-38.

View: 1,164 rows in the redundant 8-lane form (1,136 wire rows): 1,150 non-coefficient rows ("nc":
opened rows, DEEP values, binding rows, pins, final words) and 14 fold-coefficient rows (two per fold,
7 folds). Only the coefficient rows depend on gamma_0 and the scales: weights are
`gamma_0 * ext_s(q) + (scale-free)`. V = the view, V' = V + lanes of x, G = the map to pad coordinates.
a_gen etc. are ranks over the function field F(s, gamma_0). T_0 = view at gamma_0 = 0 (scale-free).
rank_U / dim_U = rank as functionals on F^U (all nonzero-region coordinates free).

Measured generic values: rank_U(nc) = 1113 (37 identities), dim_U T_0 = 1126, a = 1126, b = 1127,
d_x = 16 (level 0) / 7 (level 1).

D_int: (pi), (scales), (positions, challenges, q) mutually independent; challenges uniform. Section 6
needs pi only (no independence from positions: the bound is uniform over the position-dependent choice).

---------------------------------------------------------------------------------------------------
## 3. Inherited results, as repaired

**Theorem R (beta-research; PROVED; review: confirmed).** For every fixed omega = (pi, positions,
challenges, q): Pr_s[some unopened row is class B] <= 1[some row is gen-B] + 2^-99.4. So it suffices to
show that every unopened row is gen-H or gen-S.

**Lemma L (transversal lower bound; PROVED, Lean-checked in abstract form).** For a scale-free space T
and a partial transversal Sigma of the pad clusters, a_gen(T) >= rank(T|Sigma). (Theorem T, the exact
Rado formula, is not needed below.)

**Theorem F (fold-through, route A; PROVED; review: proof correct, hypothesis (a) needed repair).**
Rows of types 0/1/2 as in hall-specialize section 1; D = span of lane slices, D1 = span of block slices.
Assume (N): no e0/e1 entry is zero. Let Sigma be a set of U-coordinates with
(a) a set A0 of words, all 16 lanes in Sigma, D -> F^A0 injective;
(b) a set K1 of blocks, every word of K1 covered, D1 -> F^K1 injective;
(c) every nonzero block has a covered word.
Then rank(T|Sigma) = rank_U(T). No transversality is used in this statement.

Repairs to its use:
* dim D <= 62 (38 positional + 24 challenge slice vectors, 11 twisted); dim D1 <= 108
  (67 positional + 41 challenge; the split is 46 + 62, not 54 + 54).
* (a) with A0 = words a < 62: 62 is not a power of two, so injectivity on the prefix is NOT automatic.
  It holds outside a Schwartz-Zippel event E_D in the challenges: <= 2074/2^128 per row x, about 2^-100
  over all level-0 rows, plus point collisions about 2^-107 (figures from hall-review-algebra; I did not
  re-derive the degree). Measured: rank 62 of 62 in 22 of 22 runs, including all exceptional ones.
* (b): I take K1 = all 16 pad blocks + K_mix. Pad blocks are a power-of-two prefix k < 16 of the block
  index, and the 28 opened level-1 rows give untwisted evaluation vectors at 28 distinct points, so D1
  has rank 16 on the pad blocks deterministically (deg X_k = k for the novel basis). Measured 16 in 4 of 4
  (`padblk.log`). Hence K_mix has at most 108 - 16 = 92 mixed blocks.

**Withdrawn or cut back.**
* (H1) of route A ("rank_U(T_0 + one lane) >= b_up") was wrong as stated (must use all lanes) and
  unproved. It is replaced by section 4 (proved, level 0) and (K) (section 5).
* Route B: Theorem A/B and the Boolean-fold certificates are valid only for the redundant 8-lane view;
  certificates must be of the form a'(theta*) >= rho + 1, not d(theta*) > 0; any Boolean-fold route has an
  exceptional set of probability at least 2^-41.28 (>= 4 opened level-0 positions in {0..7}), so the
  "2^-70..2^-80" guess is withdrawn. Conjecture X stays a conjecture; Prop G is heuristic.
* The proposal to redefine b_up by a measured rank is rejected (rank is only lower semicontinuous; a
  measured value at sample points is not a bound).
* Exceptional theory: E1 stands. E2 (the classification of reduced rows) is PROVED-MOD (GC, GC2, GC-high,
  GR); Lemma I(c) is used restricted to K, which is fine because K contains the prefix; its level-0
  ">= 15" claim was only relative to Spec + L_4 and is superseded by the lane lemma below.

---------------------------------------------------------------------------------------------------
## 4. New: the lane lemma and the coefficient-row count (PROVED)

**Lemma 4.1 (lane lemma).** Let T be any span of rows of types 0/1/2 (for instance the nc rows, or T_0),
x an unopened level-0 row, and assume (N) and that ev_x restricted to the prefix a < 62 is not in the
span of the lane slices of T there (implied by not-E_D). Then rank_U(T + lanes of x) >= rank_U(T) + 15.

Proof. Lane l of x is the type-0 functional m -> sum_a m[16a+l] X_a(x): its lane slice l is ev_x, the
others are 0. Let f = sum_l lambda_l lane_l - tau vanish on U, tau in T. Put
d_l = e0[0] f(.,l) - e0[l] f(.,0). Type-1 and type-2 rows have f(.,l) = e0[l] g, so they cancel, and
d_l = (e0[0] lambda_l - e0[l] lambda_0) ev_x - (an element of the slice span of T). d_l = 0 on the
prefix, so e0[0] lambda_l = e0[l] lambda_0 for every l. Hence lambda is proportional to e0: the lanes of
x meet T (on U) in dimension at most 1. QED

Measured: "+x0 lanes" = 15 or 16 in 25 of 25 runs (15 exactly in the O7/alias configurations).

**Lemma 4.2 (coefficient rows cost at most 13).** If all batching scalars are nonzero,
a_gen(V) <= rank_U(nc) + 13.

Proof. The verifier's final check `dot(weights, final) == claim` is an identity
sum_i mu_i R_i = Gamma * ext_s(q) between view rows R_i as functionals of m, where the coefficient of the
first coefficient row of the last fold is a product of batching scalars, hence nonzero. ext_s(q) is
pad-free: ext_s(q) G = 0. So the 14 rows (coef) G are dependent modulo (nc) G, and
rank(VG) <= rank((nc)G) + 13 <= rank_U(nc) + 13. QED

Measured: a = rank_U(nc) + 13 exactly in every paired run (1126 = 1113 + 13; 1125 = 1112 + 13;
1122 = 1109 + 13), at random q and gamma_0.

Define kappa_0 := 13 - rank_U(coef rows of T_0 modulo nc) in [0, 13]. So dim_U T_0 = rank_U(nc) + 13 - kappa_0
and Lemma 4.2 reads a_gen(V) <= dim_U T_0 + kappa_0. **(K0) is the statement kappa_0 = 0.**

---------------------------------------------------------------------------------------------------
## 5. Main theorems

Let t = t(pi, K1) be the deficiency of the matching M(pi, K1) of section 6 (number of left vertices a
maximum matching leaves unmatched).

**Theorem 5.1 (level-0 rows; PROVED).** Assume (N), nonzero batching scalars, not-E_D. For every unopened
level-0 row x and every admissible K1,

    d_x^gen = a'_gen - a_gen  >=  15 - kappa_0 - t  >=  2 - t.

In particular if t <= 1 for every admissible K1, no unopened level-0 row is gen-B; and under (K0) the same
holds whenever t <= 14.

Proof. Take Sigma* = (words a < 62, all lanes) + one coordinate for every left vertex of M(pi,K1), using
the matched coordinate where there is one. Sigma* satisfies (a),(b),(c), so by Theorem F
rank(T'|Sigma*) = rank_U(T') for T' = T_0 + lanes(x). Remove the t unmatched coordinates: Sigma is a
partial transversal and rank(T'|Sigma) >= rank_U(T') - t. Specialising gamma_0 = 0 and Lemma L:
a'_gen >= a_gen(T') >= rank_U(T') - t. By Lemma 4.1 with T = T_0, rank_U(T') >= dim_U T_0 + 15. By
Lemma 4.2, a_gen <= dim_U T_0 + kappa_0. Subtract. QED

**Theorem 5.2 (level-1 rows; PROVED as stated, but its hypotheses are not).** Same assumptions. For an
unopened level-1 row x let d_x^U = rank_U(T_0 + lanes x) - dim_U T_0 (pi-free, scale-free). Then
d_x^gen >= d_x^U - kappa_0 - t. Moreover, under
(K_x): the coefficient rows of T_0 have rank 13 modulo (nc + lanes of x) on F^U,
d_x^U = 0 implies that every lane of x is a combination of nc rows on F^U, an identity valid for all
(s, gamma_0): x is class S.

Proof. First part as in 5.1 without the lane lemma. Second: write lane = n + c with n in span(nc), c a
combination of coefficient rows. (K_x) and kappa_0 = 0 (implied by (K_x)) say the only relation of the
coefficient rows modulo (nc + lanes) is the one already present modulo nc; so c is in span(nc). QED

So for level 1, class B at x is excluded when (K_x) holds and d_x^U is 0 or > t. What is missing is a
proved description of d_x^U: generically 7, but reduced rows (d_x^U in 1..6) exist with probability about
2^-7.8 (an opened level-0 position < 16), and E2, which would classify them, is conditional.

---------------------------------------------------------------------------------------------------
## 6. The matching lemma (PROVED; numbers by `matchbound.py`)

Bipartite graph M(pi, K1), K1 = 16 pad blocks + K_mix, |K_mix| <= 92.
Left: the 66 pad words 62..127 (neighbours: their own 16 pads); each of the 8 words of each K_mix block
(16 coordinates, in 16 different final lanes, each with neighbour pi(coordinate) if that pad is >= 992);
one vertex per other mixed block (128 coordinates). Right: the 1056 spendable pads [992,2048).
Left size <= 66 + 736 + 144 = 946.

Deficiency >= t iff some left set S has |N(S)| <= |S| - t. Take S minimal: then |N(S)| = |S| - t and every
vertex of N(S) has at least 2 neighbours in S. For S with i pad words, j mixed words, h blocks, and a
target set T of size i + j + h - t containing the 16i own pads: all E = 16j + 128h mixed edges land in
reserved pads or T, and at least 2|T| - 16i of them land in T. Two bounds, the smaller is used:
A = ((985+|T|)/2032)^E (hypergeometric <= binomial; at most 985 reserved pads are allowed in a lane), and
B = sum_{e >= 2|T|-16i} C(E,e) (|T|/D)^e (985/D)^(E-e) with D = 2032 - min(j+h,236) + 1 (draws within a lane
are without replacement). Union over (i,j,h), over S, over T, and over ALL K_mix with at most 92 blocks at
once (so the bound covers every x and needs no independence between pi and the positions):

| t | Pr[deficiency >= t for some admissible K1] | dominant cause |
|---|---|---|
| 1 | 1.763e-2 = 2^-5.83 | one "dead" word: all 16 of its pads in the reserved 992 |
| 2 | 1.551e-4 = 2^-12.65 | two dead words |
| 3 | 2^-20.07 | |
| 4 | 2^-27.90 | |
| 5 | 2^-36.05 | |
| 6 | 2^-44.46 | |
| 7 | 2^-53.10 | |
| 8 | 2^-61.92 | |
| 10 | 2^-80.05 | |
| 12 | 2^-98.71 | |
| 15 | 2^-127.44 | |

(For one fixed K1 with 91 mixed blocks: 6.78e-3, 2.29e-5, ..., 2^-62.8 at t = 7; consistent with the
0.75% measured by route A's Monte Carlo.) With 100 mixed blocks in K1 the union bound is vacuous: the
recipe really does need dim D1 <= about 108, as route A noted.

**Corollary 6.1 (level 0, unconditional).**
Pr[some unopened level-0 row is class B] <= 1.551e-4 (1 + 2^-38) + Pr[E_D] + Pr[not N] + Pr[a batching
scalar is 0] + 2^-99.4 <= 1.56e-4 = 2^-12.65.

**Corollary 6.2 (level 0, under (K0)).** <= Pr[not K0] + 2^-127.4 + the same field-size terms, i.e. about
2^-98 + Pr[not K0].

**Partial progress scale.** If rank(coef mod nc) >= r is proved (kappa_0 <= 13 - r), level 0 needs
t >= 2 + r: r = 2 gives 2^-27.9, r = 6 gives 2^-61.9, r = 10 gives 2^-98.7.

**Level 1, conditional estimate.** Under (K) for all x and E2's description of reduced rows
(d_x^U = 7 - n with n opened level-0 rows in the aliased octet), independence of positions and pi gives
about Pr[t >= 7] + Pr[reduced by 1] Pr[t >= 6] = 2^-53.1 + 2^-7.8 * 2^-44.5, about 2^-51. This is an
estimate resting on unproved hypotheses, not a bound.

---------------------------------------------------------------------------------------------------
## 7. The open statement (K), evidence, and a possible proof route

(K0): for the positions and challenges of the transcript, the 14 coefficient rows of T_0 have rank 13
modulo the 1,150 nc rows, as functionals on F^U. (K_x): the same modulo nc + lanes of x.
Both are free of pi and of the scales. Equivalent form: with C_f = <even-part sums of fold f> and O_f the
odd parts, the spaces C_0..C_6, O_1..O_6 are independent modulo nc.

Evidence (exact GF(2^128) ranks, `rk.c`):
* full U (32,256 columns), seeds 11 and 21: nc 1113; +x1 7; +x0 16; coefficient rows 13 modulo all.
* Theorem-F column set (2,946 columns; agrees with full U on seed 21), `batKF.log`, `batKF2.log`:
  8 random position sets and 10 exceptional ones (alias, O7, octet, 37 consecutive level-0 positions,
  all 28 level-1 positions consecutive, coset patterns): (K0) = 13 and (K_x) = 13 in 18 of 18, with nc
  rank dropping to 1112 / 1109 where expected.
* data sizes 30720, 3200, 3328, 4096: 13 / 13. Data size 3072: (K0) = 13 but (K_x1) = 12 with d(x1) = 6.
  So (K_x) can fail for small data; (K0) did not fail anywhere.

Why I do not have a proof. A challenge-genericity argument (specialise to a single DEEP source) fails:
sigma^odd = X_1(z) sigma^even there, and tau(z_{f-1,j}) is forced into the constraint space.
A triangular route: on W_f = {nc = 0, m_{f+1} = 0} all coefficient rows of folds > f vanish, so
rank(coef mod nc) >= sum over any set of folds of rank(fold-f rows on W_f). One run (`tri.log`, seed 41,
with the 24 probe lanes also imposed) gives 0, 2, 2, 2, 2, 2, 2 for f = 0..6: folds 1..6 would give 12 by
exhibiting two test messages per fold, and fold 0 contributes its one dimension non-triangularly (its
rows vanish on W_0 because the pin weights are tensors). This check is exploratory: one seed, and the
parametrisation of {m_{f+1} = 0} was not validated separately. Constructing the test messages needs the
row-by-row weight structure and is not done.

---------------------------------------------------------------------------------------------------
## 8. Exceptional events (model of hall-exceptional: Q0 a uniform 37-subset of 2^17, Q1 a uniform
28-subset of 2^16; positions are exactly uniform subsets, no deduplication caveat)

| event | probability | status |
|---|---|---|
| some opened level-0 position < 16 (level-1 row 0/1 reduced or alias) | 2^-7.79 | arithmetic confirmed |
| some row of either tree reduced, shells <= 1 | 2^-7.54 | exact under GC/GC2 |
| alias identity, each / both | 2^-19.98 / 2^-18.98 | confirmed |
| rows 2,3 both opened; with a position in [16,32) | 2^-22.44; 2^-30.23 | confirmed |
| >= 4 opened level-0 positions in {0..7} (kills Boolean-fold routes) | 2^-41.28 | confirmed |
| some octet with >= 7 / all 8 opened | 2^-66.41 / 2^-81.50 | confirmed (union bounds) |
| some unopened row is class S by identities | >= 2^-78.72 | LOWER bound proved; upper bound needs GC, GC2, GC-high, GR |
| known class-B constructions | 2^-4180; about 2^-86,900 | corrected from 2^-4151 / 2^-64789; search results, not bounds |
| same-tree pairs | 2^33.32 pairs, pair term 2^-83.68 | corrected from 2^33.1 / 2^-83.9 |
| C(128,36) | 2^106 | corrected |
| E_D (prefix injectivity fails) | about 2^-100 | from review-algebra |
| Theorem R (scales) | 2^-99.4 | proved |
| modulo bias of the mixer | factor <= 1 + 2^-38 | proved |
| two dead words (this note's level-0 failure event) | 2^-12.65 | proved bound |

Consequence that must not be lost: class S rows occur with probability at least 2^-78.72, so the
simulator's recomputation of class-S leaves is necessary, not optional.

None of the exceptional position events enters Corollary 6.1: the level-0 theorem holds for every
position set (it needs only not-E_D). They matter for level 1 (reduced rows) and for (K).

---------------------------------------------------------------------------------------------------
## 9. How the computed evidence fits

* Every measured transcript has d = 16 / 7 or the reduced values predicted by the exceptional theory, and
  no class B. Theorem 5.1 explains level 0: 15 of the 16 lanes are new on U (lane lemma), the view can
  absorb at most kappa_0 + t of them.
* The 1.8% / 0.75% matching failures are an artefact of the proof's choice of Sigma (992 pads reserved
  for the prefix), not a sign of real failure: in the paired runs the true pad-rank equals dim_U T_0 in
  every case. The deficiency argument turns that artefact from fatal into a loss of t units of slack.
* The residual 2^-12.65 is likewise an artefact: it is the event "two dead words", against a slack of 2.
  The slack is 2 rather than 15 only because the 13 coefficient rows are, for lack of a proof of (K0),
  counted entirely against the row.

## 10. Open, in order of leverage

1. **(K0)** (section 7). Closes level 0 to about 2^-98. Partial ranks help proportionally.
2. **Level-1 rows unconditionally**: needs (K_x) and a proved lower bound on d_x^U for all position sets
   (the analogue of the lane lemma gives d_x^U >= 7 when ev_x is independent of the other 107 block-slice
   vectors of D1 on the nonzero blocks; that independence is positional and is exactly what E2's
   hypotheses GC, GC-high assert). Even then the reduced rows cap level 1 near 2^-51 with this Sigma.
3. **A more economical Sigma** (fewer reserved pads, or A0 not a fixed prefix) to push the matching tail
   down; this needs positional independence on punctured sets (Conjecture-X type). Heuristic only: a
   flexible A0 would give a dead-word probability near (608/2032)^16 = 4.1e-9 per word.
4. Pair clause; other profiles (e.g. `Policy::new(16,[6,7],18,4,33427,None)`: dim D, dim D1 and the
   reserve/spendable split all change, and the margin 108 vs 114 is profile-specific); small data
   ((K_x) fails at 3072 data words).
5. D_int itself (independence of pi, scales and challenges under Fiat-Shamir) is assumed, not derived.
6. The E_D degree count and the documents listed at the top were not re-derived / not read here.
