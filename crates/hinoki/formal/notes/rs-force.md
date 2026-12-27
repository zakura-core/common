# rs-force: forced-failure experiments and an empirical ceiling for the rank statement (CV)/(O')

Scope: BEEP opening of crate `hinoki`, salted commitment with the compact mask, **3,072 pads only**
(the crate source still has PAD_WORDS = 2,048; everything here is the 3,072-pad scratch build and model),
pinned geometries N = 2^16 (30,916 / 34,525 / 51,931 / 62,280 data words), N = 2^17 (69,332 / 100,656 /
114,581), N = 2^13 (3,692). Honest verifier. Labels: PAPER = argued here in full, RUN = computed by the
tool, CITED = taken from `formal/notes/clearview.md` / `cv-rank.md` without re-derivation.

## 0. Verdict

1. **Nothing the current proof charges ever costs rank.** Dead words relative to the proof's reserve
   (1, 2, 5, 20, a whole block, ALL mixed words), Hall-tight selections of words (j words on j, j-1, 2 or 1
   pads) and of a few blocks (j blocks on j+1 pads, j <= 5 at N = 2^13, j <= 220 at N = 2^16), position sets
   of small positional distance (cosets, aligned towers, lowest positions, fully opened fibres), and
   combinations: in every instance rank_pads(V) = rank_M(nc) + 13, leak dimension 0, (CV) holds (RUN, 8
   geometries; 293 exact forced instances in all, failing ones included). The 2^-15.57 of Theorem CV-rank is an artefact of its fixed
   reserve, not a property of the protocol.
2. **(CV) does fail, with generic challenges, on explicit configurations** - none of them an event the
   proof charges. Simplest true description: a set X of pads on which the view has more independent
   functionals than |X| (Lemma R, PAPER). Realised by (A) "the level-0 positions contain 0..2^b-1 and one
   mixed block has all 128 pads below 16 * 2^b" (Proposition CAP, PAPER, complete; RUN at all 8 geometries),
   and (B) "many whole blocks share few pads" (RUN; e.g. 7 blocks on 8 pads at 3,692 data words, 228 blocks
   on 230 pads at 30,916).
3. **Lower bound on eps_CV (proved, exact probability of the cheapest failure found):**
   2^-453.7 at 3,692 data words, 2^-476.0 .. 2^-475.0 at N = 2^16, 2^-478.8 .. 2^-478.1 at N = 2^17 (two
   Boolean last folds + positions 0..3 (0..7 at 2^13) + a quarter block captured). With generic challenges
   only: 2^-570.0, 2^-660.3 .. 2^-659.3, 2^-675.2 .. 2^-674.4. Minimality of this family is NOT proved.
4. **Random run: no failure.** 3,200 honest samples at N = 2^13, 1,375 at N = 2^16, 210 at N = 2^17, every one
   certified rank(V_0 G) = n - k* except one non-general position set at N = 2^13 (one extra data-free
   identity, leak 0, (O') holds - the known family L4, expected 1.4). **This bounds nothing below about
   1/samples**: 95 % upper bounds 2^-10.1 / 2^-8.8 / 2^-6.1 on the probability of a bad (pad selection,
   position set). It is evidence of absence of a bug-sized failure, not a proof of the rank statement.
5. **This step proves no upper bound on eps_CV.** It says where a proof has to look: an upper bound must
   bound the probability of a Hall violator (Lemma R), not of a dead word; and it cannot be better than
   about 2^-454 .. 2^-479.

## 1. The tool (`force.c`, `gf.h`; C, AVX-512 carry-less multiplication)

Scratch directory: `/tmp/claude-0/s/819529963963/scratchpad/rs/force/`. Nothing under `crates/*/src` was
touched; the crate copy used by the replay harness is the 3,072-pad scratch build of the earlier round
(`/tmp/claude-0/s/819529963963/scratchpad/cv/geoms/tgt/release/hinoki-rank-experiment`).

**Input.** A public datum of one opening: geometry (N = 2^13, 2^16 or 2^17 with the pinned policies:
N = 2^13: 58 level-0 queries among 2^13 rows, 33 level-1 queries among 2^13 rows, 64 final words, DEEP points
5,5,5,5,5,5,5; N = 2^16: 38 among 2^18, 28 among 2^17, 512 final words, 6,6,6,5,5,5,5; N = 2^17: 38 among
2^19, 28 among 2^18, 1,024 final words, 6,6,6,6,6,5,5; first fold 4, second 3, 128 final lanes, 3,072 pads),
any data size; a pad selection pi (sampled with the law of `Layout::visit` under an ideal stream: per final
lane a uniform injection of the mixed blocks into the 3,048 admissible pads; or forced explicitly, always
respecting the two mixer rules, checked by `check_mixer`); scales (uniform nonzero); all field challenges
(uniform, x_0 != 0; optionally fold challenges forced to 0 or 1); both position sets (uniform distinct, as
`Transcript::positions`; or one of 20 structured families); q = 0 or q uniform. It can also read a dump of
the replay harness (format HNKX4: mixer list, q, challenge log, positions, and the prover's matrix).

**Row model.** The n = 1,344 / 1,438 / 1,954 rows of the opening view V (2 header binding values, DEEP
pairs of the 4 level-0 folds, 14 fold coefficients, 2 level-1 pin claims, 16 lanes per opened level-0 row,
DEEP pairs of the 3 level-1 folds, the final words, 8 lanes per opened level-1 row), generalised from the
closed forms of `cv-rank.md` section 1 / `cv/rank/cv.c` (validated there at N = 2^16 only) to the three N;
the coefficient rows by the weight recursion of `prove_or_verify` (`extend_weights`, `batch_interleaved`,
fold loop, level switch).

**What it computes** (exact arithmetic in GF(2^128) = F_2[x]/(x^128 + x^7 + x^2 + x + 1); self-tests of the
field and of the vectorised row operation at every start):

* EXACT path. The matrix [V G | V iota Phi], where Phi is a random bucket sketch of the data coordinates
  (every data coordinate goes to one of ns = 256 or 1,024 columns with an independent uniform nonzero
  coefficient). Gaussian elimination with pivots on the 3,072 pad columns only, rows ordered "the n - 14
  rows nc first, then the 14 coefficient rows". Output: rank_pads(nc) = rank(nc G), rank_pads(V) = rank(V G)
  (both exact); the rows that become zero on the pads are a basis of leftker(V G), and their sketch parts
  span Lambda Phi, Lambda := {c V iota : c V G = 0}. Reported: dim Lambda (as the rank of the sketch),
  the same for nc alone, LEAK := dim(Lambda + F q) - [q != 0], rank_M(V) := rank_pads(V) + dim Lambda,
  rank_M(nc) likewise, the deficit n - k* - rank_pads(V), and the predicate
  (O')-at-the-point: rank_pads(V) = rank_M(nc) + 13.
  Exactness: the pad ranks are exact. The sketch can only lose rank: a reported LEAK > 0 is a rigorous
  failure of (CV) at that datum (for q = 0: of (CV)(q = 0)); a reported dim Lambda = 0 is wrong with
  probability at most 2^-128 per instance (a fixed nonzero functional has a nonzero bucket; the last
  coefficient of that bucket would have to take one value), and a reported dimension d < ns is exact
  except with probability about d 2^-128 (not needed for any conclusion below).
* FAST path (honest runs, q = 0). A bucket sketch of the PAD columns as well: the 3,072 columns are
  summed into n - k* + 24 columns with random nonzero coefficients (random balanced assignment). The rank
  of a linear image is at most rank(V_0 G), and rank(V_0 G) <= n - k* is PROVED for every datum
  (`clearview.md` 5.1: the k* - 1 identities (L1), (D6), (Z) and, for q = 0, the claim chain). So
  "sketch rank = n - k*" is a rigorous certificate that rank(V_0 G) = n - k*, with no error probability.
  By Theorem SZ' (`clearview.md` 5.3) such a (pi, P) is then good for EVERY q: Pr over scales and
  challenges that (CV)(q) fails is at most (D + 1)/(2^128 - 1) (2^-110.27 / 2^-107.19 / 2^-106.18).
  If the sketch rank is below n - k*, the EXACT path is run on the same datum.
  For a non-general (pi, P) (rank below n - k*) the EXACT path is the Monte-Carlo certificate that
  `clearview.md` 5.3 says nobody had implemented: at a uniform point, rank(V_0 G) and rank_M(nc) are the
  generic ranks except with probability at most about D/2^128, and "rank(V_0 G) = rank_M(nc) + 13 at the
  point" then gives the hypothesis of the general form of Theorem SZ'.

k* = (level-1 queries) + (DEEP points of the last fold) + (zero blocks: first_block/128 - 24) + 1.

**Validation against the executing prover** (RUN; logs `logs/harness_dumps.log`, `logs/validate17.log`,
`logs/validate_forced13.log`, and the interactive runs quoted here). The replay harness (`mode=x5-run`,
real `commit_salted`, `bind`, `prove`, `verify` of the 3,072-pad build; every functional of its matrix is
checked by the harness against the value in the real proof) wrote 15 dumps; for each, my rows composed
with my G were compared with the harness matrix on all n x 3,072 entries:

| N | data words | transcripts (q) | entries compared | mismatches | my rank(V G) = harness pad rank |
|---|---|---|---|---|---|
| 2^13 | 3,692 | 4 honest (3 with q = 0, 1 with q random) | 4 x 1,344 x 3,072 | 0 | 1,294 |
| 2^13 | 3,692 | 3 with positions forced THROUGH the prover (`low`, `fibre`, `coset`), q = 0 | 3 x 1,344 x 3,072 | 0 | 1,180 / 1,294 / 1,293 |
| 2^16 | 30,916 | 2 (q = 0, q random) | 2 x 1,438 x 3,072 | 0 | 1,158 |
| 2^16 | 34,525 / 51,931 / 62,280 | 1 each (q = 0 / random / random) | 3 x 1,438 x 3,072 | 0 | 1,186 / 1,322 / 1,403 |
| 2^17 | 69,332 / 100,656 / 114,581 | 1 each (q = 0 / random / random) | 3 x 1,954 x 3,072 | 0 | 1,462 / 1,707 / 1,816 |

So the row model (including the q-dependent coefficient rows, on the pads) is the executing prover's map
at all three N. NOT validated against the prover: the data side V iota of my model (the harness dump has
only the pad matrix); it is the same row code applied to data coordinates, and the positive controls of
section 3 (leaks appear exactly where the algebra predicts) exercise it. The pad selections of the
random run are sampled from the ideal law, not through BLAKE2Xs (the 15 dumps use the real mixer).
The forced fold challenges (0 or 1) and forced pad selections exist only in my model: the real prover
cannot be driven there by the harness.

## 2. What a failure is: the Hall-violator form, and one family that provably fails

Notation: U = pads P = [0, 3072) together with the mixed coordinates [first_block, N); cluster of a pad p:
C_p = {p} u pi^-1(p); C(X) = union of the clusters of X. V_U = the view matrix restricted to U (q = 0 in
this section, so the claim chain is an identity and plays no role), Row = its row space, rho_U = dim Row.
The columns of V_U G are c_p = v_p + sum_{j in pi^-1(p)} s_j v_j (v_c = column c of V_U).

**Lemma R (Rado form; PAPER, complete).** Fix challenges, positions and pi, and let the scales s_j be
independent indeterminates. Then

    rank_{F(s)} (V_U G)  =  min over X subset of P of ( rho_U - T(X) + |X| ),
    T(X) := dim( Row  intersected with  {vectors supported on C(X)} ).

Proof. (i) A k x k minor of V_U G on rows I and pad columns Z is multilinear in the columns:
det = sum over choice functions sigma (sigma(p) in C_p for p in Z) of
(prod_{p: sigma(p) != p} s_{sigma(p)}) det V_U[I, sigma(Z)]. Every s_j belongs to exactly one cluster, so
distinct sigma give distinct monomials; the minor is a nonzero polynomial iff some sigma has
det V_U[I, sigma(Z)] != 0. Hence the generic rank is the largest size of a partial transversal of the
family (C_p)_{p in P} that is independent in the column matroid of V_U. (ii) Rado's theorem in defect form
(Rado 1942; Perfect 1969; Welsh, Matroid Theory, 7.2): that size is min over J subset of P of
r(C(J)) + |P \ J|, r = column rank. (iii) The clusters partition U, so with X = P \ J the columns C(J)
are U \ C(X), and r(U \ C(X)) = rho_U - T(X) by rank-nullity for the restriction Row -> F^{U \ C(X)}. QED

Consequences (PAPER).
* The rank loss through the mixer, at generic scales, is exactly max_X (T(X) - |X|) (X = empty gives 0).
  A set X with T(X) > |X| is a **Hall violator**: more independent functionals of the view are supported
  on the clusters of X than X has pads. Every failure of (CV)(q = 0) at generic scales is witnessed by a
  Hall violator (dim Lambda_0 <= rho_U - rank(V_0 G)); a specific scale vector can do worse than the
  generic one only on a set of measure at most D/2^128 (Schwartz-Zippel, as in Theorem SZ').
* Not every violator leaks: a row-space vector that is supported on pads and on the data-free mixed
  coordinates [first_block, start) and is killed by G is counted by T but sees no data (this is what the
  "extra data-free identities" of the non-general position sets are, when start > first_block).
* The events the proof of Theorem CV-rank charges are NOT of this form. A dead word (all 16 pads of a
  mixed word inside the proof's 973-pad reserve) gives no set X with T(X) > |X|; neither does a short
  positional codeword. They are losses of one particular transversal, as `cv-rank.md` 10.4 already
  observed; section 3 confirms it at scale (up to ALL mixed words dead).

**Proposition CAP (a family that provably fails; PAPER, complete; RUN at b = 0..5).** Let b >= 0 with
2^b <= (number of level-0 queries) and 2^b <= 128. Suppose
 (a) the level-0 position set contains {0, 1, .., 2^b - 1}, and
 (b) some mixed block k that contains data has pi(128 k + lam) < 16 * 2^b for all 128 final lanes lam.
Then for every value of the challenges there is a pad-free combination of view rows whose data part is
D -> sum_{j in block k, j >= start} e(j) D_{j - start}, e(j) = prod_{g < 7} (x_g if bit g of (j mod 128) is
set, else 1 + x_g). It is nonzero whenever no fold challenge is 0 or 1, and it is supported on one block.
So (CV)(omega, q) fails for every q that is not supported inside block k, in particular for every q with
two nonzero entries in different blocks (q_A = 1 always, so any q with a nonzero entry outside the last
block), with probability at least 1 - 13 * 2^-128 over the challenges.

Proof. For p < 2^b, alpha_p = from_bits(p) lies in span(1, x, .., x^(b-1)), so S_i(alpha_p) = 0 for i >= b
and X_a(alpha_p) = 0 for every word a >= 2^b. Row p, lane l of the level-0 opening is therefore
sum_{a < 2^b} X_a(alpha_p) m[16 a + l]. The X_a, a < 2^b, have degree a (X_a is a product of subspace
polynomials S_i of degree 2^i over the bits of a), so they are a basis of the polynomials of degree
< 2^b, and their values at 2^b distinct points form an invertible matrix. Hence every m[16 a + l] = r_{16a+l},
a < 2^b, is a combination of view rows: the 16 * 2^b pads below 16 * 2^b are in the clear. The final word
k is a view row with value sum_j e(j) m[j] = sum_j e(j) (iota(D)[j] + s_j r_{pi(j)}), j over block k, and all
r_{pi(j)} are clear by (b). Subtracting them leaves the stated functional of D. QED

In the language of Lemma R: X = the 16 * 2^b clear pads has T(X) >= |X| + (number of captured blocks).

**Variant BOOL(g, b).** If the last g fold challenges are in {0, 1} (probability 2^-128 for each specific
pattern; x_0 = 0 is rejected), e(j) vanishes outside the 128/2^g final lanes whose top g bits match the
pattern, and (b) is needed for those lanes only. g = 7, b = 0 is the leak L1 of `clearview.md` under the
honest distribution.

**Probability under the honest distribution (exact rationals; `prob.py`, `logs/prob.log`).**
Pr[(a)] = C(P0 - 2^b, Q0 - 2^b)/C(P0, Q0) (uniform Q0-subset of the P0 level-0 rows). For one block,
Pr[(b)] = prod_lam c_lam/3048 with c_lam = 16 * 2^b - #{pads below 16 * 2^b congruent to lam mod 128}
(under `Layout::visit` the pad of one coordinate is uniform on the 3,048 admissible pads, independently
across final lanes; ideal stream). "Some block": Bonferroni lower bound m p - C(m,2) p^2 on m <= B blocks
(the pair probability is at most p^2 because of injectivity within a lane). (a), (b) and the challenges
are independent in the product experiment.

## 3. Forced events (task item 1)

All runs: EXACT path, q = 0 unless "q random" is written, challenges uniform (generic) unless a Boolean
fold is written, positions uniform unless a family is written, pad selection honest except for the forced
coordinates (the two mixer rules always hold). One instance per line unless a count is given; logs
`logs/forceA_*`, `forceD_*`, `forceG_*`, `forceS_*`, `forceM_*`, `forceP_*`, `forceT_*`. "identities" = rank
deficit that is NOT a leak (extra data-free relations); "(O')" = rank_pads(V) = rank_M(nc) + 13 at the point.

### 3.1 The events the proof charges: none of them costs rank

"Dead word" = a mixed word all of whose 16 pads lie in the 973-pad reserve of Theorem CV-rank
(`cv-rank.md` section 3: pads (a, l) with a < 63 and l in {0, 8..15}, or a < 58 and l in 1..7). The reserve
is defined by that proof for 30,916 data words only; the same set was used at the other sizes.

| forced event | 30,916 (2^16) | 3,692 (2^13) | 62,280 (2^16) | 114,581 (2^17) | 34,525 / 51,931 / 69,332 / 100,656 |
|---|---|---|---|---|---|
| 1 dead word | holds, leak 0 | holds | holds | holds | - |
| 2, 5 dead words | holds | holds | - | - | - |
| 20 dead words (random words) | holds (also q random) | holds (also q random) | holds | holds | holds (one instance each) |
| all 8 words of one block dead | holds | holds | holds | holds | - |
| 20 dead words + positions of family 17 (full 32-coset of level-0 classes, level-1 positions 0..15; d_pos = 7 at 30,916) | holds | holds | - | - | - |
| 8 dead words of one block + family 17 | holds | holds | - | - | - |
| 8 dead words of one block + the lowest positions | holds (66 identities) | holds (114 identities) | - | - | - |
| 20 dead words + fully opened fibres (family 19) | holds (4 identities) | holds (7 identities) | holds (4) | - | holds, 4 identities, at each (5 dead words) |
| ALL mixed words dead: every mixed coordinate forced onto the pads [0, 384) (30,916: 1,936 dead words) / [0, 256) (3,692: 232 dead words) | **holds, leak 0** | **holds, leak 0** | - | - | - |

So the event of probability 2^-15.57 that Theorem CV-rank charges (one dead word), and every stronger
version of it up to "all words dead", leaves rank_pads(V) = n - k* (or = rank_M(nc) + 13 with the
position-induced identities): it is an artefact of the fixed reserve, as `cv-rank.md` 10.4 suspected
on 8 instances at one geometry. Here: 5 geometries fully, 4 more by one instance each.

### 3.2 Hall-tight pad selections

| forced selection (generic challenges, random positions) | 30,916 (2^16) | 3,692 (2^13) |
|---|---|---|
| 1 word, all 16 coordinates on ONE pad | holds | holds |
| 2 words of one block on one pad (32 coordinates) | holds (forcing partial: lane rule) | holds |
| the 8 words of one block on 1 pad (127 of 128 coordinates; the 128th is forbidden by pad mod 128 != lane) | holds | holds |
| the 8 words of one block on 2 pads | holds | holds |
| 5 words (same level-1 lane, 5 blocks) on 5 pads; 20 on 20 (forcing partial) | holds | holds |
| 5 random words on 4 pads; 20 random words on 19 pads | holds | holds |
| 20 random words on 2 pads (as far as the lane rule allows) | holds | holds |
| 1 whole block on 2 pads; 2 blocks on 3; 5 blocks on 6 | holds | holds |
| 20 whole blocks on 21 pads | holds (also q random; also at each of the six other sizes) | **FAILS, leak 95** (also q random) |
| 5 blocks on 6 pads + positions p = 8i, q = i | holds (66 identities) | holds (88 identities) |

The failure in the last-but-one line is family TB of section 3.4: it is a counting effect of the small
geometry (29 mixed blocks), not of "tightness" as such.

### 3.3 Structured position sets (honest pad selection, generic challenges): identities only

| family | 30,916 | 3,692 | 62,280 | 114,581 |
|---|---|---|---|---|
| 1: 58 / 38 consecutive positions at both levels | 4 identities, leak 0 | 6, leak 0 | - | - |
| 2: the lowest positions at both levels | 66, leak 0 (also q random) | 114, leak 0 (also q random; also through the executing prover, harness variant `low`: pad rank 1,180 = mine) | 38, leak 0 | 66, leak 0 |
| 3: random low positions | 66, leak 0 | 0 (`forceG2_ks13.log`) | 0 | 0 |
| 4: 7 / 4 full aligned octets at level 0 | 4, leak 0 | 7, leak 0 | - | - |
| 5: p >> 3 = q related | 0 | 0 | - | - |
| 6: cosets (64 / 32) | 0 | 4, leak 0 (`forceG2_ks13.log`) | - | - |
| 7: first positions that see all words / blocks | 4, leak 0 | 58, leak 0 | 4, leak 0 | 4, leak 0 |
| 9: top positions | 4, leak 0 | 7, leak 0 | - | - |
| 10: half lowest, half random | 19, leak 0 | 29, leak 0 | - | - |
| 11: p = 8 i, q = i (towers aligned) | 66, leak 0 | 88, leak 0 | 16, leak 0 | 66, leak 0 |
| 12: 24 lowest level-1 positions | 0 | 1, leak 0 | - | - |
| 17: full 32-coset of level-0 classes, q = 0..15 (d_pos = 7 at 30,916) | 0 | 0 | 0 | 0 |
| 18: the same, level 1 random | 0 | 0 | - | - |
| 19: fibres 8 y + {0..7} fully opened over opened level-1 rows y | 4, leak 0 (also q random) | 7, leak 0 (also q random) | 4, leak 0 | 4, leak 0 |
| 21: a level-0 position below 8 with level-1 position 0 (L4) | 1, leak 0 | 1, leak 0 (also q random) | 1, leak 0 | 1, leak 0 |
| 22: 8..15 with level-1 position 1 (L4) | 1, leak 0 | 1, leak 0 | 1, leak 0 | 1, leak 0 |
| 24: both towers aligned, consecutive (q-range = p-range >> 3) | 4, leak 0 | 7, leak 0 | 4, leak 0 | 4, leak 0 |

In every line (O') held at the point (rank_pads(V) = rank_M(nc) + 13), i.e. the rank deficit is exactly the
number of extra data-free identities. One more identity family, seen here and read off the algebra: every
fully opened ALIGNED octet {8y, .., 8y+7} of level-0 positions gives one identity with the final words
(the 8 x 8 matrix X_{l'}(alpha_{8y+i}) is invertible, which yields sum_k X_{8k}(alpha_{8y}) m_4[8k + l'] for each
level-1 lane l', and their e1-combination is sum_k X_{8k}(alpha_{8y}) (final word k)). That is the "4" of
families 1, 4, 7, 9, 19, 24 (4 full octets among 38 positions; 6 or 7 among 58). Honest probability below
2^-47 (N = 2^13) and 2^-87 (2^16), smaller than L4; harmless.

### 3.4 What does fail with GENERIC challenges (prominent)

Three kinds of configuration violate (CV) with uniform challenges. All are Hall violators in the sense of
Lemma R; none is one of the events the proof charges; all have honest probability below 2^-450.

**(A) CAP(b): clear pads plus a captured final word** (Proposition CAP; needs a position event).

| configuration | 30,916 | 3,692 | 62,280 | 114,581 | others |
|---|---|---|---|---|---|
| level-0 positions 0..2^b-1 opened, nothing else forced, b = 0..4 (b = 0..5 at 3,692) | holds; identities 0,0,0,1,2 (,4) | holds; 0,0,0,1,2,4 | - | - | - |
| + one mixed block with all 128 pads below 16 * 2^b | **FAILS, leak 1**, every b = 0..4 (also q random) | **FAILS, leak 1**, every b = 0..5 (also q random) | **FAILS, leak 1** (b = 2) | **FAILS, leak 1** (b = 2) | FAILS, leak 1, at each (b = 2) |
| the same with 127 of the 128 lanes captured | holds, every b | holds, every b | holds | holds | holds at each (b = 2) |
| block captured, positions random | holds, every b | holds, every b | - | - | - |
| block captured, one of the 2^b positions missing | holds (b = 1..4) | holds (b = 1..5) | holds | holds | - |
| 3 captured blocks (b = 2) | FAILS, leak 3 | FAILS, leak 3 | - | - | - |
| a captured word (16 lanes) or half block (64 lanes), generic challenges | holds | holds | - | - | - |

**(A') BOOL(g, b): the same with Boolean last folds** (probability 2^-128 per forced challenge value).

| configuration | 30,916 | 3,692 | 62,280 | 114,581 |
|---|---|---|---|---|
| x_6 = 0, positions 0..7, half block (64 lanes) captured / 63 lanes | FAILS leak 1 / holds | FAILS leak 1 / holds | - | - |
| x_5 = x_6 = 0, positions 0..3, quarter block (32 lanes) captured / 31 lanes | FAILS leak 1 / holds | FAILS leak 1 / holds | FAILS leak 1 / holds | FAILS leak 1 / holds |
| x_4 = x_5 = x_6 = 0, positions 0, 1, one word (16 lanes) captured / 15 lanes | FAILS leak 1 / holds | FAILS leak 1 / holds | - | - |
| x_3 = .. = x_6 = 0, positions 0, 1, half word (8 lanes) / 7 lanes | - | - | FAILS leak 1 / holds | FAILS leak 1 / holds |
| x_4 = x_5 = x_6 = 0 (or = 1) alone; with a captured word but random positions | holds | holds | - | - |
| all seven folds Boolean, positions random | holds | holds | - | - |
| all seven folds Boolean and level-0 position 0 (L1 of `clearview.md`) | FAILS, leak 3 | holds on the one instance (1 identity; no selected coordinate used a pad below 16, as happens with probability 0.86 at 29 blocks) | - | - |

**(B) TB: many whole blocks on few pads** (pure pad selection; generic positions AND generic challenges).
Measured law at 3,692 data words (17 instances, `logs/forceT_ks13.log`, plus `forceP_ks13.log`): j whole
mixed blocks whose 128 j coordinates use t pads leak exactly max(0, 8 j - 44 - t) dimensions for
6 <= j <= 28:

    (j, t):   (5,6) 0   (6,7) 0   (7,8) 4   (8,9) 11   (9,10) 18   (10,11) 25   (12,13) 39   (16,17) 67
              (24,25) 123   (28,29) 151   (8,12) 8   (8,16) 4   (12,32) 20   (12,48) 4   (20,64) 52
              (20,96) 20   (20,128) 0;   all 29 blocks on [0,t): t = 48: 143, 96: 98, 128: 68, 136: 60,
              144: 53, 152: 45, 160: 38, 192: 8, 256: 0, 512: 0.

Explanation (PAPER, heuristic count; it reproduces the 21 instances 'j blocks on t pads', including four chosen
afterwards to test it: (7,11) leaks 1, (7,12) holds, (10,35) leaks 1, (10,36) holds; the runs 'all blocks on the
contiguous pads [0,t)' leak 3 to 10 dimensions MORE than 232 - 44 - t at 3,692 and 16 to 21 more than
1,936 - 1,590 - t at 30,916: not explained, so the count is a model, not a theorem): at word level (words of the level-1 message,
m_4[w] = sum_l e0[l] m[16 w + l]) the view contains 380 independent functionals of the 424 nonzero words at
N = 2^13 (53 final words, 8 x 33 level-1 lanes minus 33, the level-1 DEEP values, pin claims and
coefficients, and ONE word-level combination per opened level-0 row: 58), so only 44 word-level dimensions
are hidden; j blocks are 8 j words, whose pad parts span at most t dimensions. At 30,916 data words the
hidden word-level dimension is 1,590 by the three failing instances below (all 242 blocks on [0,t): t = 256: leak 106, 288: 76, 304: 61,
320: 46, 336: 31, 384: 0), so by this model nothing below about 228 whole blocks fails (RUN `forceT_js2.log`: 100 blocks on 101 pads, 200 on 202, 220 on 222 hold; 228 on 230 leak 4, 232 on 234 leak 32, 240 on 242 leak 88, i.e. exactly 8 j - t - 1,590);
at 114,581 about 6,100 (RUN `forceP_ksv.log`: all 896 blocks on [0,t): t = 960: leak 103, 1,000: 65, 1,040: 28, 1,100: 0).
Honest probability: the largest union-bound term at 3,692 data words is 2^-7,148 (7 blocks inside 11 pads;
`prob.py`); smaller at every other geometry.

**(C)** = (B) with all blocks: "the mixed coordinates of the whole message use few pads": threshold between 192 and 256 pads
(3,692), between 336 and 384 (30,916), between 1,040 and 1,100 (114,581). The honest selection uses
about 2,150 of the 3,072 pads at 3,692 data words and essentially all of them at the other sizes.

**Simplest true description of the failing configurations (PAPER + RUN).** With generic challenges and
scales, (CV) fails exactly when there is a set X of pads such that the view contains more than |X|
independent functionals supported on X and on the mixed coordinates that use X (Lemma R). In every
failing instance found, the functionals in excess were word-level or block-level ones (final words;
under (B) also level-1 lanes and the word-level combinations of level-0 rows), and X was either a set of
pads the view opens in the clear (A) or a set of pads that many whole blocks share (B). A word, a lane or
a block that merely has unlucky pads (dead, or sharing them with a few others) is never such a set,
because the view has no functional supported on fewer than 128 distinct final lanes of mixed
coordinates unless a fold challenge is Boolean (RUN: captured word, half block: no leak).

## 4. The cheapest honest-verifier failure found, and its exact probability (task item 2)

**Reasoning that guided the search (PAPER, heuristic where marked).** By Lemma R a failure at generic
scales needs a set X of pads carrying more view functionals than |X|. The functionals of the view, sorted
by how few distinct mixed coordinates they touch:

* a final word: 128 coordinates (one block), one per final lane. Within a final lane the pad map is
  injective and pad p never serves lane p mod 128, so j whole blocks always use at least j + 1 pads, while
  they carry only j final words: final words alone never violate. Whole blocks sharing few pads become
  violators only together with the word-level functionals of the two query layers, and only when they
  exhaust the word-level hidden dimension (family TB, section 3.4 (B): at least 7 blocks at 3,692 data
  words, about 228 at 30,916);
* a level-1 opened lane: one coordinate from every 8th block in 16 final lanes: hundreds of coordinates;
* a level-0 opened lane: one coordinate from each word visible from the position. This is the only
  functional that can be supported on PADS ONLY: a position p < 2^b sees only words below 2^b (pads are the words below 192). So positions are the only way to put pads in
  the clear, and 2^b positions inside {0..2^b-1} is the only way found to make a set of pads "tight"
  (T(X) = |X| with X = the pads below 16 * 2^b) under the honest pad selection; then one captured final
  word is the cheapest (+1).
* Missing one of the 2^b positions costs 16 dimensions, to be made up by 17 captured blocks: more expensive
  at every b (RUN: "one position missing" holds).
* A Boolean last fold halves the 128 lanes a final word occupies at the price 2^-128 (BOOL(g, b)).

**The family and its probability.** F(g, b): last g fold challenges equal to 0 (each 2^-128 exactly; the
law of a fold challenge is uniform on F, x_0 excepted), level-0 positions contain {0..2^b-1}, one data-
carrying mixed block has its 128/2^g live lanes on pads below 16 * 2^b. (CV)(q) then fails for every q not
supported in that block (PAPER: Proposition CAP and its variant; RUN at every geometry, section 3.4).
Pr[F(g, b)] is an exact rational (`prob.py`); log2:

| data words (N) | mixed blocks | best overall (g, b) | log2 Pr | best with generic challenges (g = 0) | log2 Pr |
|---|---|---|---|---|---|
| 3,692 (2^13) | 29 | (2, 3) | **-453.72** | b = 5 | **-569.97** (b = 4: -571.6) |
| 30,916 (2^16) | 242 | (2, 2) | **-476.00** | b = 4 | **-660.33** |
| 34,525 (2^16) | 270 | (2, 2) | -475.84 | b = 4 | -660.18 |
| 51,931 (2^16) | 406 | (2, 2) | -475.25 | b = 4 | -659.59 |
| 62,280 (2^16) | 487 | (2, 2) | -474.99 | b = 4 | -659.32 |
| 69,332 (2^17) | 542 | (2, 2) | -478.84 | b = 4 | -675.17 |
| 100,656 (2^17) | 787 | (2, 2) | -478.30 | b = 4 | -674.63 |
| 114,581 (2^17) | 896 | (2, 2) | -478.11 | b = 4 | -674.44 |

(Block counts as computed by the tool from the layout; the full (g, b) grids for g in {0, 2} are in
`logs/prob.log`, g = 0..7 for 3,692.) For comparison: L1 of `clearview.md` (seven Boolean folds and
position 0) is 2^-897 to 2^-904; family TB at most about 2^-7,148.

**Statement (PROVED for the family; lower bound only).** For every q with nonzero entries in at least two
blocks, and in particular on average over any distribution of q that is not concentrated on single-block
vectors,

    eps_CV  >=  Pr[F(g, b) and no fold challenge among the first 7 - g is 0 or 1]
            >=  2^-453.73 (3,692),  2^-476.01 (30,916), ..., 2^-478.12 (114,581),

and with generic challenges only (the event "the view is bad for a set of challenges of probability
at least 1 - 2^-124"):  Pr over (pi, positions) >= 2^-569.97 / 2^-660.33 .. 2^-659.32 / 2^-675.17 .. 2^-674.44.
Hypotheses: honest verifier (positions uniform distinct, challenges uniform), pad selection with the
ideal law of `Layout::visit` (uniform admissible pad per coordinate, independent across final lanes),
3,072 pads, the pinned policies of section 1.

**What this is not.** It is not an upper bound, and minimality is NOT proved: I searched the families
listed in section 3 and reasoned as above; a cheaper violator of a shape I did not think of is not
excluded by anything here. The honest content for the proof: the true eps_CV is NOT zero and not
"negligible in the 2^-900 sense" of L1; the best event known is around 2^-454 .. 2^-479, i.e. 350 bits
below the 2^-100 target and 440 bits below the 2^-15.57 the current proof gives.

## 5. Large random run (task item 3)

Sampling: pad selection with the ideal law of `Layout::visit` (NOT through BLAKE2Xs), scales uniform
nonzero, challenges uniform (x_0 != 0), both position sets uniform distinct, q = 0; one independent sample
per seed (splitmix-seeded xoshiro). FAST certificate first (rigorous when it succeeds), EXACT path
otherwise. Logs `logs/h/h_<n>_<data>_<seed0>.log`, one SUMMARY line per chunk; binary `forceH` (the build
of `force.c` before two later changes to forced-position samplers and forced block selection, which the
honest path does not use).

| N | data words | samples | certified rank(V_0 G) = n - k* by the fast path | exact path | (CV)(q=0) failures | (O')-at-point failures |
|---|---|---|---|---|---|---|
| 2^13 | 3,692 | 3,200 | 3,197 | 3: one true non-general set (below), two false alarms of the sketch (exact rank 1,294) | 0 | 0 |
| 2^16 | 30,916 | 325 | 325 | 0 | 0 | 0 |
| 2^16 | 34,525 | 350 | 350 | 0 | 0 | 0 |
| 2^16 | 51,931 | 350 | 350 | 0 | 0 | 0 |
| 2^16 | 62,280 | 350 | 350 | 0 | 0 | 0 |
| 2^17 | 69,332 | 70 | 70 | 0 | 0 | 0 |
| 2^17 | 100,656 | 70 | 70 | 0 | 0 | 0 |
| 2^17 | 114,581 | 70 | 70 | 0 | 0 | 0 |

Targets were 10^4 / 10^3 / 200; reached 3,200 / 1,375 (all four sizes together) / 210 (three sizes
together) in the time available on a shared 4-core machine. Two earlier partial runs were aborted for
speed changes and are NOT counted (they contained no failure either; the one non-general set, seed
1000413, was first seen there and reproduced in the counted run).

* The non-general sample (N = 2^13, seed 1000413): rank_pads(V) = 1,293 = n - k* - 1, one extra data-free
  identity, dim Lambda = 0, (O') holds at the point, (CV)(q = 0) holds. This is the family L4 of
  `clearview.md` (a level-0 position below 8 with level-1 position 0, or 8..15 with 1); its probability
  at N = 2^13 is 2^-11.13 (`prob.py`), expected 1.43 in 3,200; observed 1. At N = 2^16 / 2^17 it is 2^-20.95 /
  2^-22.95 (expected 0.0007 / 0.00003; observed 0).
* The two sketch false alarms (seeds 6000478, 6000756): the bucket sketch of the pad columns had rank
  1,293 although rank(V_0 G) = 1,294. The sketch is one-sided (it can only lose rank), so the certificate
  is unaffected; the exact path decided those samples.
* **Confidence.** Zero bad samples (rank below rank_M(nc) + 13, or leak) in n samples gives the 95 % upper
  bound 3/n on the probability, over (pad selection, positions), of a bad pair at generic scales and
  challenges: 9.4e-4 = 2^-10.1 (N = 2^13), 2.2e-3 = 2^-8.8 (N = 2^16, the four sizes pooled; 2^-6.8 per size),
  1.4e-2 = 2^-6.1 (N = 2^17 pooled; 2^-4.5 per size). **A random run bounds nothing below about 1/samples;
  these numbers say nothing about 2^-100, and nothing about the 2^-454 event of section 4.** For each
  certified sample Theorem SZ' (CITED) gives: (CV)(q) holds for every q except with probability
  (D + 1)/(2^128 - 1) over scales and challenges.
* Nothing in the random run failed (CV) with generic challenges.

## 6. Consequences for a proof of the rank statement

* The decomposition of Theorem CV-rank (reserve, dead words, positional distance) proves a true statement
  with a loss that is entirely an artefact: every charged event was forced, alone and combined, at up to
  maximal strength, and none reduced the rank. A proof aiming at 2^-100 must replace "no dead word"
  by "no Hall violator": bound Pr[there is X with T(X) > |X|] (Lemma R), where T counts row-space
  vectors supported on the clusters of X.
* The violators found are of two kinds only: pads opened in the clear by low level-0 positions plus a
  captured block, and many whole blocks on few pads exhausting the word-level hidden dimension
  (44 at 3,692 data words, about 1,590 at 30,916, about 6,100 at 114,581: these margins are large, which
  is why the second kind is astronomically unlikely).
* A proof has to treat positions and pad selection jointly: (A) is neither a pure position event
  (positions 0..2^b-1 alone: identities only) nor a pure pad event (captured block with random positions:
  holds).
* The floor: no proof can give eps_CV below 2^-453.7 (3,692) / 2^-476 (N = 2^16) / 2^-478 (N = 2^17) for q
  not supported in a single block. That is far below the 2^-100 target, so the target is not refuted.

## 7. Gaps and caveats

1. No upper bound on eps_CV is proved here. The best proved bound remains 2^-15.57 at 30,916 data words
   (CITED), nothing at the other sizes.
2. Minimality of the family F(g, b) among failures is not proved; the search covered the families of
   section 3 only. The lower bound stands regardless.
3. The data side of the model (V iota) is not validated against the executing prover (the harness dumps
   only the pad matrix); the pad side is (15 transcripts, 0 mismatches). The leak dimensions rest on the
   model's data side, cross-checked only by Proposition CAP (leaks exactly where the algebra predicts, and
   127-lane / missing-position / random-position controls do not leak).
4. Forced pad selections and forced Boolean challenges exist only in the model. Forced positions were run
   through the real prover in three cases at N = 2^13 only.
5. Random run: ideal-law pad selection, not BLAKE2Xs; sample sizes below the 10^4 target at N = 2^13 and per
   size at the other N; q = 0 only (q random relies on Theorem SZ', CITED).
6. Forced experiments are single instances per configuration (one seed), with uniform scales and
   challenges; an exact-path "leak 0" is wrong with probability at most 2^-128, and the ranks are at one
   point (generic except with probability about D/2^128).
7. Some "tight words" forcings were only partial (the lane rule pad mod 128 != lane and injectivity
   within a lane make some targets unreachable; the log lines carry ok=0): 2 or 8 words on 1 pad, 5 on 5,
   20 on 20, 20 on 2.
8. The dead-word reserve is the one defined in `cv-rank.md` for 30,916 data words; at other sizes the same
   pad set was used, although the proof has no reserve there.
9. The word-level count explaining family TB is heuristic and does not reproduce the "all blocks on
   contiguous pads [0,t)" runs exactly (off by 3..21 dimensions).
10. Lemma R is stated for scales as indeterminates and fixed challenges; the passage to uniform scales and
   challenges is the Schwartz-Zippel step of Theorem SZ' (CITED). I use Rado's theorem in defect form
   (standard: Welsh, Matroid Theory, ch. 7; Perfect 1969) without reproving it.
11. Of the earlier notes I read `clearview.md` in full and `cv-rank.md` sections 1 and 10-12; not
   `cv-review.md`, `cv-reduce.md`, `cv-geoms.md`, `cv-redteam.md`, `r3k-rederive.md`.
12. The identity count for fully opened aligned octets (section 3.3) is read off the runs with a short
   algebraic reason, not proved in general.

## 8. Files

All under `/tmp/claude-0/s/819529963963/scratchpad/rs/force/`: `force.c` (= `force3.c`), `gf.h`, binaries
`force2` (current source), `forceH` (honest runs); `prob.py`; `runA.sh`, `runD.sh`, `runG.sh`, `runS.sh`,
`runM.sh`, `runP.sh`, `runT.sh`, `stream.sh`, `summ.sh`; logs in `logs/` (`harness_dumps.log`,
`validate17.log`, `validate_forced13.log`, `forceA_*`, `forceD_*`, `forceG_*`, `forceG2_ks13.log`, `forceS_*`,
`forceM_*`, `forceP_*`, `forceT_*`, `forceT2_ks13.log`, `prob.log`, `h/` honest chunks). `logs/old`,
`logs/old2`: aborted runs, not counted. Build: `gcc -O3 -march=native -o force2 force.c`. Example:
`./force2 n=16 data=30916 exact=1 seed=1 pos=20 posarg=2 capb=2 capn=128` (CAP(2): leak 1);
`./summ.sh logs/forceD_js2.log` for a compact table.
