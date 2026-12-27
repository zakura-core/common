# cv-redteam: red team of clear-view zero knowledge (A4) of the SALTED protocol, PAD_WORDS = 3,072

Scope. Hinoki as it runs today (salted Merkle leaves at both levels), with the one constant
`PAD_WORDS` raised from 2,048 to 3,072 (scratch copies only; the repository is untouched, nothing was
committed). Geometries: the eight pinned circuits of `real3072.md` section 1 (Recovery ladder
`beep-mask-pallas-compact:6-8~14-10`, recursive_k 3, grinding 18, N = 2^16 and 2^17; key-switch
authorization `4-7~12-11`, grinding 13, N = 2^13). Model for "zero knowledge": honest-verifier, one
proof, programmable random oracle, stock prover path, unless a line says otherwise.

Everything of mine is under `/tmp/claude-0/s/819529963963/scratchpad/cv/redteam/`:
`ws/` (copy of the 3,072-pad workspace `r3k/run/ws-fix` plus two test-only additions:
`crates/hinoki/src/proof/tests/cv.rs` and the test `cv_mixer_structure` at the end of
`crates/hinoki/src/pcs/beep/compact_mask.rs`), `battery{1..5}.sh`, `logs/`. The linear-algebra runs use
the existing 3,072-pad build of the rank harness
(`/tmp/claude-0/s/819529963963/scratchpad/r3k/run/tgt-h3072/release/hinoki-rank-experiment`, mode
`r3-inst`: the synthetic-plan lab of `formal/experiments/rank/src/experiment3.rs`, which was validated
against the real prover's transcripts in the earlier round, `mode=r3-validate`).

Status words: BROKEN (distinguisher exhibited), CLOSED (reason given; "by code" = read in the source,
"by proof" = argument in this note, "measured" = exact computation on finitely many instances),
UNRESOLVED (no attack found, no proof).

---------------------------------------------------------------------------------------------------
## 0. Verdict

**No break of honest-verifier zero knowledge of the salted protocol was found.** Every configuration
in which I found a witness-dependent relation among the disclosed values needs at least four fold
challenges equal to 0 or 1, which an honest Fiat-Shamir proof reaches with probability below 2^-500.
This is a search result, not a proof: A4 is still open (below).

**One real break outside the model: the interactive protocol is NOT zero knowledge against a malicious
verifier** (section 5). A verifier that sends the seven fold challenges (1,1,1,1,1,1,1) and opens
level-0 row 0 reads witness words in the clear: the final message is then the last word of every
128-word block, `D[i] + scale * P[pi]`, and row 0 is `P[0..16]` verbatim. Measured at 3,072 pads on the
real geometries: leak dimension >= 1 with one low row, 4 of 4 tested data directions with many low
rows. Under Fiat-Shamir this configuration has probability about 2^-896 (seven challenges each equal to
one of two values) times the probability of the low position, so it is not an attack on the deployed
non-interactive proof; it is the reason the proof of A4 cannot be "for all challenges" and must carry a
challenge-probability term, and it means Hinoki must never be run as an interactive protocol or with
challenges that anyone can influence.

**A4 remains unproved; the exact obstruction is one statement** (section 3.3): for every position set
of both trees and every admissible pad selection, at generic scales and challenges the pad parts of
the view rows have no dependency other than (i) dependencies with zero data part and (ii) the claim.
Everything else of A4 reduces to it:

    A4  <=  (PRE) every pre-BEEP message is a one-time-padded value or a function of pads only
            [closed by code for the items of section 8; statistically tested, section 8.2]
        +   (LF)  "leak-freeness" of the BEEP view: a public-coin, efficiently checkable predicate L of
            (mixer seed, challenges, positions); given L the BEEP view is PERFECTLY simulatable
            (section 3.1); the error of A4 at the BEEP layer is exactly Pr[not L].

Pr[not L]: 0 failures in every honest-distribution instance computed here and in the earlier rounds;
for a fixed (pad selection, position set) at which one evaluation certifies L together with the
symbolic identity count, Pr over scales and challenges of not-L is at most deg / (2^128 - 1) with deg
about 2^22.5 (N = 2^16), 2^23.8 (N = 2^17), 2^19.5 (N = 2^13) (estimate of the degree, section 3.2).
Not bounded: the probability over pad selections and position sets that the generic rank is deficient
in a data-carrying way. No such (selection, position set) was found, including adversarial ones.

Per attack class:

| class | status | one line |
|---|---|---|
| (a) pad reuse / structure of pi | UNRESOLVED as a proof; no leak found | generic challenges: leak dimension 0 in every run incl. all-low positions; leaks only at Boolean fold challenges (prob <= 2^-126 each under FS) |
| (b) zero region, layout, bit-valued data | CLOSED modulo (LF) | public zeros only create data-free identities; low-entropy data is irrelevant once L holds (view is independent of D, not merely uniform) |
| (c) independence of the view from the data | CLOSED modulo (LF) (measured per instance) | the test is exact conditional rank on [V G \| V iota d'], d' orthogonal to the claim weights; 0 leaks at generic challenges |
| (d) final words | CLOSED by proof for the final words alone (Proposition D), modulo a matching condition on the public mixer seed (verified for 320 mixers) and 2^-118 | pad rank of the nonzero final words is 24 + B, never "512" |
| (e) malicious verifier / chosen challenges | **BROKEN outside the model** (interactive, malicious verifier); CLOSED for the non-interactive proof | section 5 |
| (f) several proofs, seed provenance | CLOSED by code (stock path), conditional on the OS generator | every seed is a fresh generator draw; nothing is derived from witness or message |
| (g) device / low-memory path | CLOSED by code for the draw structure; residual documented risk with a failing device generator and a guessable witness | seeds = keyed BLAKE2s(witness-dependent key; draw index, device random) |
| (h) sizes, nonces, grinding | CLOSED by code + measured | proof length = fixed + 32 * (sibling count), sibling count a function of positions only |
| (i) masked sumchecks / BitZ / ring switch | no break found; CLOSED by code for the mask-reuse and range items checked; UNRESOLVED as a complete proof | 2 x 1,000 proofs for two witnesses of one statement: no constant-and-different bit, no bit with a frequency gap beyond chance (394,064 bit positions) |

---------------------------------------------------------------------------------------------------
## 1. Objects (read in the source; `crates/hinoki/src`)

* Message `m in F^N`, F = GF(2^128): `m[0..3072) = P` (pads, `random_fields(PAD_WORDS)`),
  `m[3072..first_block) = 0`, and for `pos >= first_block`: `m[pos] = D'[pos] + s_pos * P[pi(pos)]`
  with `D'[pos] = D[pos - start]` for `pos >= start` and 0 below (`compact_mask.rs` `mask`).
  `start = N - data_words`, `first_block = start - start % 128`.
* Mixer (`Layout::visit`): per final lane `lam in 0..128`, the positions `first_block + lam + 128 c`
  draw pads without replacement from `{k < 3072 : k % 128 != lam}` and a nonzero scale. Rule 1: pads
  are distinct inside a final lane. Rule 2: `pi(pos) % 128 != pos % 128`.
* Folding (`bind_low`): `m'[i] = (1 + x) m[2i] + x m[2i+1]`, low variable first; 4 folds at level 0
  (16 lanes), 3 at level 1 (8 lanes). Final word `f_b = sum_{j<128} e_j(x) m[128 b + j]`,
  `e_j(x) = prod_i (x_i if bit i of j else 1 + x_i)`. The verifier rejects `x_1 = 0` only
  (`beep/mod.rs` l.862-869); `x_1 = 1` and Boolean values of the other six are accepted.
* View V (clear, BEEP): 2 header pins, per fold 2 * fold_samples DEEP values and 2 fold-polynomial
  coefficients, 2 level-1 pins, opened rows of both trees, final words; 1,438 / 1,954 / 1,344 rows
  (N = 2^16 / 2^17 / 2^13, with the reconstructed level-1 lane counted). Each is an F-linear functional
  `v` of `m`. Pad part of `v`: `g(v)[k] = v[k] + sum_{pi(pos) = k} s_pos v[pos]`; data part:
  `v[pos]` for `pos >= start`. `v` is pad-free iff `g(v) = 0`. The claim weights `q_ext`
  (`extend_weights`) are pad-free with data part `q`.

---------------------------------------------------------------------------------------------------
## 2. What "a leak" is, exactly

Fix the public coins omega = (mixer seed, all challenges, both position sets). The BEEP view is
`z = V m = (V G) P + V iota(D)`, G the pad-to-message map. Given D it is uniform on the coset
`V iota(D) + col(V G)` (P uniform, independent of D and of every pre-BEEP message; the pre-BEEP layers
do not read P: `r3k-tier2.md`, and section 8 below).

**Predicate L(omega)** ("leak-free"): every `lambda` with `lambda V G = 0` has
`lambda V iota(d) = 0` for all `d` with `<q, d> = 0`. Equivalently `V iota(d) in col(V G)` for all
such d; equivalently every pad-free combination of view rows has data part in `F q`.

L depends on public data only and is decidable by one Gaussian elimination of a ~1,438 x (3,072 + c)
matrix over GF(2^128). This is what the harness computes: `leak-dim` = number of pivots among
c = 4 extra columns `V iota(d')`, `d'` random with `<q, d'> = 0` (one-sided error 2^-128 per
direction for detecting any leak).

**Lemma 1 (PROVED, elementary).** If L(omega) holds then for any two data vectors D, D~ with
`<q, D> = <q, D~>` the BEEP views given omega are identically distributed. Proof: the cosets
`V iota(D) + col(V G)` and `V iota(D~) + col(V G)` coincide, and both views are uniform on them. QED.
So a simulator that knows omega and the claim value t runs the honest BEEP prover on any D~ with
`<q, D~> = t` and fresh pads. Low entropy or structure of D (bits, zeros, repeated words, the
nonlinear relations c = a b, b = r^2) plays no role once L holds: this answers (b) and (c).

**Consequence.** With honest-verifier coins, the statistical error of the BEEP layer of A4 is at most
Pr[not L(omega)], and a transcript with not-L is a transcript in which a concrete linear functional of
D outside the claim can be computed from the proof by anyone. A4 at the BEEP layer is therefore the
statement "Pr[not L] is negligible". (Fiat-Shamir: omega is a hash of the transcript; Proposition IND
of `t100-indep.md` / `r3k-tier2.md` section 4 is what transfers the product-experiment probability;
INHERITED, not re-derived here.)

Remark (a mitigation that needs no theory). L is checkable by the prover before it releases a proof
(one elimination, seconds). A prover that checks L and restarts on failure would make the BEEP layer's
honest-verifier simulation perfect conditional on the pre-BEEP layers. Not in the code; reported
because it converts the open problem into a runtime check.

---------------------------------------------------------------------------------------------------
## 3. Class (a), (c): pad reuse and cancellations

### 3.1 Structural facts (PROVED / READ)

* Every functional that is not one of the 14 fold-coefficient rows is independent of the scales; the
  fold-coefficient rows depend on them only through `q_ext` on the pad coordinates.
* The two mixer rules are aimed at Boolean fold challenges: with all seven challenges Boolean the
  final word of block b is the single word `m[128 b + j*]`; rule 1 makes the pads of these words
  distinct, rule 2 keeps them out of lane `j*`, whose 24 anchors `P[128 b' + j*]` are the final words
  of the pad blocks. Hence at Boolean challenges the final words ALONE reveal nothing about D, for
  every nonzero scale assignment (Proposition D, case |J| = 1).
* The rules are modulo 128 only. Modulo 16 (the level-0 lane) and modulo 2..64 (intermediate folds)
  nothing is excluded: per mixer about 1/16 of the mixed words use a pad of their own level-0 lane
  (measured 1,704 to 6,311 words per mixer, `logs/a_mixer_structure.log`). This is what the malicious
  verifier of section 5 exploits; for generic challenges it is harmless because each folded word mixes
  16 (level 1) or 128 (final) words with at least 115 distinct pads per block (measured minimum over
  320 mixers).
* Measured pad reuse at 3,072 pads (40 mixer seeds per layout, the crate's `Layout::visit`): maximum
  uses of one pad 26 / 28 / 35 / 39 (N = 2^16, the four circuits), 41 / 54 / 61 (N = 2^17), 9
  (N = 2^13); mean 10 to 37. Same-pad pairs inside one final block: 629 to 2,340 per mixer; inside one
  16-word level-0 fold group: 77 to 283; rule violations 0.

### 3.2 Measurements at 3,072 pads, real geometries, real pad selection (`mode=r3-inst`)

Every line is one instance: the crate's mixer for a fresh seed, scales and challenges uniform unless
specialised, 4 data directions orthogonal to q. Logs: `logs/battery1.log` (q = 0),
`logs/battery2.log` .. `logs/battery6.log` (q random unless the line says zero),
`logs/e_mal_pay16_a.log`; summariser `logs/summ.py`, table generator `logs/mktables.py`. "deficit" = (rows - generic identities) - pad rank; a positive deficit with
leak 0 is a set of further data-free identities (class-S rows of the earlier notes).

Generic challenges (uniform folds, DEEP points, batching scalars, scales). Position syntax of the lab: `a-b*k` = k random positions in [a, b), the rest uniform; `x.y` explicit; `rand` = all uniform.

| data words (N) | q | level-0 positions | level-1 positions | rows | pad rank | deficit | leak | pads in clear | d=0 rows S / B-or-undet. | seed |
|---|---|---|---|---|---|---|---|---|---|---|
| 3,692 (2^13) | random | 0-256*2 | 0-32*1 | 1344 | 1294 | 0 | 0 | 0 | 0 / 0 | 9402 |
| 3,692 (2^13) | random | 0-256*4 | 0-32*2 | 1344 | 1294 | 0 | 0 | 0 | 0 / 0 | 9404 |
| 3,692 (2^13) | random | 0 | 0 | 1344 | 1293 | 1 | 0 | 16 | 0 / 0 | 9814 |
| 3,692 (2^13) | random | 0-32*32 | 0-16*16 | 1344 | 1262 | 32 | 0 | 512 | 0 / 0 | 9815 |
| 30,916 (2^16) | random | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9211 |
| 30,916 (2^16) | random | 0-256*38 | 0-32*28 | 1438 | 1092 | 66 | 0 | 0 | 228 / 0 | 9212 |
| 30,916 (2^16) | random | 0-128*38 | 0-16*16 | 1438 | 1120 | 38 | 0 | 0 | 0 / 0 | 9213 |
| 30,916 (2^16) | random | 0-8*8 | 0.1 | 1438 | 1150 | 8 | 0 | 128 | 0 / 0 | 9214 |
| 30,916 (2^16) | random | 0-1024*38 | 0-128*28 | 1438 | 1092 | 66 | 0 | 0 | 228 / 0 | 9215 |
| 30,916 (2^16) | random | 0 | 0 | 1438 | 1157 | 1 | 0 | 16 | 0 / 0 | 9804 |
| 30,916 (2^16) | random | 0-32*32 | 0-16*16 | 1438 | 1126 | 32 | 0 | 512 | 0 / 0 | 9805 |
| 51,931 (2^16) | random | rand | rand | 1438 | 1322 | 0 | 0 | 0 | 0 / 0 | 9220 |
| 51,931 (2^16) | random | 0-256*38 | 0-32*28 | 1438 | 1256 | 66 | 0 | 0 | 36 / 0 | 9221 |
| 51,931 (2^16) | random | 0-128*38 | 0-16*16 | 1438 | 1284 | 38 | 0 | 0 | 0 / 0 | 9222 |
| 51,931 (2^16) | random | 0-8*8 | 0.1 | 1438 | 1314 | 8 | 0 | 128 | 0 / 0 | 9223 |
| 51,931 (2^16) | random | 0-1024*38 | 0-128*28 | 1438 | 1322 | 0 | 0 | 0 | 0 / 0 | 9224 |
| 62,280 (2^16) | zero | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9101 |
| 62,280 (2^16) | zero | 128-256*38 | 0-32*28 | 1438 | 1386 | 17 | 0 | 0 | 4 / 0 | 9102 |
| 62,280 (2^16) | zero | 0-256*38 | 0-32*28 | 1438 | 1384 | 19 | 0 | 0 | 3 / 0 | 9103 |
| 62,280 (2^16) | zero | 0-128*38 | 0-16*16 | 1438 | 1365 | 38 | 0 | 0 | 0 / 0 | 9104 |
| 62,280 (2^16) | zero | 0-64*38 | 0-32*28 | 1438 | 1377 | 26 | 0 | 32 | 1 / 0 | 9105 |
| 62,280 (2^16) | zero | 256-512*38 | 32-64*28 | 1438 | 1393 | 10 | 0 | 0 | 4 / 0 | 9106 |
| 62,280 (2^16) | zero | 0-8*8 | 0.1 | 1438 | 1395 | 8 | 0 | 128 | 0 / 0 | 9107 |
| 62,280 (2^16) | zero | 16-32*16 | 2.3 | 1438 | 1387 | 16 | 0 | 0 | 0 / 0 | 9108 |
| 62,280 (2^16) | zero | 0-512*38 | 0-64*28 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9109 |
| 62,280 (2^16) | random | 0-256*2 | 0-32*1 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9401 |
| 62,280 (2^16) | random | 0-256*4 | 0-32*2 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9403 |
| 62,280 (2^16) | random | 0-256*8 | 0-32*4 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9405 |
| 62,280 (2^16) | random | 0 | 0 | 1438 | 1402 | 1 | 0 | 16 | 0 / 0 | 9809 |
| 62,280 (2^16) | random | 0-32*32 | 0-16*16 | 1438 | 1371 | 32 | 0 | 512 | 0 / 0 | 9810 |
| 114,581 (2^17) | random | rand | rand | 1954 | 1816 | 0 | 0 | 0 | 0 / 0 | 9229 |
| 114,581 (2^17) | random | 0-256*38 | 0-32*28 | 1954 | 1750 | 66 | 0 | 0 | 100 / 0 | 9230 |
| 114,581 (2^17) | random | 0-128*38 | 0-16*16 | 1954 | 1778 | 38 | 0 | 0 | 0 / 0 | 9231 |
| 114,581 (2^17) | random | 0-8*8 | 0.1 | 1954 | 1808 | 8 | 0 | 128 | 0 / 0 | 9232 |
| 114,581 (2^17) | random | 0-1024*38 | 0-128*28 | 1954 | 1750 | 66 | 0 | 0 | 100 / 0 | 9233 |

Totals: 35 instances with generic challenges, leak 0 in 35 of them; 74 instances with specialised (Boolean) fold challenges, leak > 0 in 17. 14 runs gave no result line (stopped by me when the batteries were re-planned, or killed by the machine memory limit while other jobs ran; not counted; the Boolean-fold runs at N = 2^17 are among them).


Reading: with generic (uniform) challenges no instance leaks, including position sets that no honest
proof will ever produce (all 38 level-0 positions below 256 and all 28 level-1 positions below 32).
All rank deficits there are identities with zero data part.

### 3.3 Why this is not a proof, and the exact obstruction

For fixed (pi, positions), the entries of `[V G | V iota(d)]` are polynomials in the scales, the fold
challenges, the DEEP points, the batching scalars and the binding points. Let I be the space of
symbolic left-kernel vectors known in closed form (the "generic identities": the claim chain, the
last fold's DEEP pairs against the final message, one per public-zero final word; 35 / 280 / ... per
geometry, list in `hall-lab.md` section 6 and README of the rank harness), all with data part in F q.
Then `rank(V G) <= rows - dim I` identically, and

    (*)  if at ONE point  rank(V G) = rows - dim I,  then L holds wherever that rank is attained,
         i.e. outside the zero set of one nonzero minor:  Pr[not L] <= deg / (2^128 - 1).

Degree estimate (NOT verified against the weight code line by line): a scale-free row has degree
<= 1 in the scales after restriction to the pads, a fold-coefficient row <= 2; each row is multilinear
in the fold challenges it depends on (<= 7, fold-coefficient rows <= 14); the 2 * fold_samples DEEP
rows of a fold and the later fold-coefficient rows have degree below the message length in a DEEP
point. Sum over rows: about 90 * 2^16 + 1,348 * 20 ~ 2^22.5 (N = 2^16), 2^23.8 (N = 2^17), 2^19.5
(N = 2^13). So for every (pi, positions) at which the harness measured `pad-rank = rows - generic
identities` (deficit 0, e.g. every random-position line above), L fails with probability at most
about 2^-105.5 / 2^-104.2 / 2^-108.5 over scales and challenges. That is a per-(pi, positions)
statement; pi and the scales come from the same seed (independent in the ideal-XOF model), positions
change per proof.

**Obstruction.** To bound Pr[not L] one needs, for ALL position sets (or all but an explicitly bounded
family) and all but an explicitly bounded family of pad selections: the generic left kernel of `V G`
has zero data part modulo q. For position sets with low positions the kernel is larger than I (the
measured deficits 8 to 83 above), so the certificate (*) does not apply as stated: one needs the
closed form of those extra identities, or a direct argument that they are data-free. Schwartz-Zippel
over the positions is useless (degree in an evaluation point is comparable to the domain size), which
matches the fact that low positions (probability 3.7% per proof for a level-0 position below 256 at
N = 2^16, more than one expected per proof at N = 2^13) do change the rank. Monotonicity helps only
locally: L for a view implies L for every sub-view, so a leak-free super-configuration certifies all
its subsets (used implicitly by the "all positions low" lines), but no small family of supersets
covers all position sets because L must fail once about 3,072 / 16 rows are opened.
Counting cannot exclude a leak either: a pad-free vector in the row space needs 3,072 linear conditions
on a space of dimension <= 1,438, which fails generically but not for fixed field constants.

This is the same kind of statement as Hall(omega) / Theorem L0+ of the tier-1 theory, about the view
itself rather than about an unopened row; I did not check whether the matching technology of
`r3k-rederive.md` transfers.

---------------------------------------------------------------------------------------------------
## 4. Class (d): the final words

**Proposition D (PROVED; scales uniform on (F \ {0}) per mixed word, independent of pi and of the fold
challenges).** Let x be the seven fold challenges, `e = e(x)`, `J = {j : e_j != 0}` (nonempty since
`sum_j e_j = 1`). Let B be the number of mixed blocks (242 / 270 / 406 / 487 for the N = 2^16
circuits, 542 / 787 / 896 for N = 2^17, 29 for N = 2^13). Bipartite graph Gamma_J: left nodes = the B
mixed blocks and the 24 pad blocks; right nodes = the 3,072 pads; a mixed block b is joined to
`pi(128 b + j)`, j in J; a pad block b' to its own pads `128 b' + j`, j in J. If Gamma_J has a
matching that saturates the left side, then

    Pr_scales[ the pad parts of the 24 + B final words of pad and mixed blocks are linearly dependent ]
        <=  B / (2^128 - 1)   (<= 2^-118.1).

When they are independent, these 24 + B final words are jointly uniform on F^(24+B) for every D; the
remaining final words (zero blocks) are the constant 0. So the final message alone discloses no
function of D, and its pad rank is 24 + B (266 / 294 / 430 / 511 of 512; 566 / 811 / 920 of 1,024;
53 of 64), not the number of final words.

Proof. Rows: pad block b': `M[b', k] = e_{k mod 128} [k in block b']`. Mixed block b:
`M[b, k] = sum_{j : pi(128 b + j) = k} s_{b,j} e_j`. Let the matching send b to `k_b = pi(128 b + j_b)`
and b' to `k_{b'}`, all distinct. The minor on these columns is a multilinear polynomial in the
scales of total degree <= B; the variable `s_{b, j_b}` occurs only in entry `(b, k_b)`. The
coefficient of `prod_b s_{b, j_b}` therefore comes from permutations that fix every `(b, k_b)`; the
pad rows must then use the columns `k_{b'}`, and `M[b', k_{b''}] != 0` only if b'' = b'. The
coefficient is `prod_b e_{j_b} * prod_{b'} e_{k_{b'} mod 128} != 0`. Schwartz-Zippel on the grid
(F \ {0})^n. QED.

* Case |J| = 1 (all challenges Boolean, J = {j*}): the matching `b -> pi(128 b + j*)`,
  `b' -> 128 b' + j*` exists for EVERY selection obeying rules 1 and 2, and the minor is a product of
  scales: nonzero for every scale assignment. This is the design rationale of the two rules, proved.
* Case J = all lanes (no challenge in {0, 1}; probability 1 - 14 * 2^-128): the matching was computed
  for the crate's mixer, 40 seeds x 8 pinned layouts: it exists in all 320
  (`logs/a_mixer_structure.log`, column "left nodes without a match" = 0; the minimum number of
  distinct pads in a block was 115). GAP: no bound on the probability over the mixer seed that the
  matching fails (it needs t blocks whose pads number fewer than t; heuristically astronomically
  small; it is a public, efficiently checkable property of the seed). Intermediate J (some challenges
  Boolean) were not enumerated.
* Proposition D is about the final words alone. Joint independence with the rest of the view is (LF).

---------------------------------------------------------------------------------------------------
## 5. Class (e): malicious verifier and non-honest challenges

### 5.1 The interactive protocol is not zero knowledge against a malicious verifier (BROKEN, outside the model)

Attack (any pinned geometry). The verifier answers the seven fold rounds with x = (1,1,1,1,1,1,1)
(accepted by the code; only `x_1 = 0` is rejected) and puts position 0 among its level-0 queries.

* Final message: `f_b = m[128 b + 127]` for every block b; for a mixed block,
  `f_b = D[128 b + 127 - start] + s * P[pi(128 b + 127)]` with s public.
* Level-0 row 0 is the evaluation at the point 0, where only the first novel-basis polynomial is
  nonzero: the row is `m[0..16) = P[0..16)` verbatim (the module comment of `compact_mask.rs` says so).
* For every mixed block b with `pi(128 b + 127) < 16` the verifier outputs
  `D[128 b + 127 - start] = f_b + s * P[pi]`: a full 128-bit data word. Expected number of such blocks:
  16 B / 3,048, i.e. 1.3 (B = 242) to 4.7 (B = 896) per proof; the selection pi is public, so the
  verifier knows in advance whether it wins, and it can use more rows: the 32 rows 0..31 give
  `P[0..512)` (about B/6 words: 40 to 150 words, 5,000 to 19,000 bits), level-1 row 0 gives the seven
  pads `P[16 l + 15]`, l < 7, and so on. For the layout of the first payment key (first_block 3,200)
  the first 840 data words, which are witness bits of the bit grid, sit in level-0 coefficients below
  256 and are reachable with low rows only.

Measured (exact rank over GF(2^128), 3,072 pads, crate mixer; `leak` = how many of 4 random data
directions orthogonal to q become determined by the view):

Fold syntax: one character per fold, `1` / `0` = that Boolean value, `b` = random Boolean, `r` = uniform, `gen` = all uniform. (The lab accepts `0` at the first fold; the real verifier rejects it.)

| data words (N) | q | folds L0 / L1 | level-0 positions | level-1 positions | rows | pad rank | deficit | leak | pads in clear | d=0 rows S / B-or-undet. | seed |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3,692 (2^13) | random | 1111 / 111 | 0 | rand | 1344 | 1293 | 1 | **1** | 40 | 0 / 0 | 9811 |
| 3,692 (2^13) | random | 1111 / 111 | 0-32*32 | rand | 1344 | 1282 | 12 | **4** | 598 | 0 / 4 | 9812 |
| 3,692 (2^13) | random | 1111 / 111 | rand | 0 | 1344 | 1294 | 0 | 0 | 31 | 0 / 0 | 9813 |
| 30,916 (2^16) | random | 1111 / 111 | rand | rand | 1438 | 1157 | 1 | **1** | 31 | 0 / 0 | 9216 |
| 30,916 (2^16) | random | 1111 / 111 | 0-256*38 | 0-32*28 | 1438 | 1083 | 75 | **4** | 425 | 0 / 228 | 9217 |
| 30,916 (2^16) | random | 1111 / gen | rand | 0-32*28 | 1438 | 1130 | 28 | 0 | 192 | 228 / 0 | 9218 |
| 30,916 (2^16) | random | 1111 / 111 | 0-2048*38 | 0-256*28 | 1438 | 1080 | 78 | **4** | 422 | 0 / 228 | 9219 |
| 30,916 (2^16) | random | 1111 / 111 | rand | rand | 1438 | 1158 | 0 | 0 | 24 | 0 / 0 | 9701 |
| 30,916 (2^16) | random | gen / 111 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9702 |
| 30,916 (2^16) | random | 1111 / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9703 |
| 30,916 (2^16) | random | 1rrr / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9704 |
| 30,916 (2^16) | random | r1rr / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9705 |
| 30,916 (2^16) | random | rr1r / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9706 |
| 30,916 (2^16) | random | rrr1 / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9707 |
| 30,916 (2^16) | random | gen / 1rr | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9708 |
| 30,916 (2^16) | random | gen / r1r | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9709 |
| 30,916 (2^16) | random | gen / rr1 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9710 |
| 30,916 (2^16) | random | 0000 / 000 | rand | rand | 1438 | 1158 | 0 | 0 | 25 | 0 / 0 | 9711 |
| 30,916 (2^16) | random | bbbb / bbb | rand | rand | 1438 | 1158 | 0 | 0 | 25 | 0 / 0 | 9712 |
| 30,916 (2^16) | random | gen / rr0 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9713 |
| 30,916 (2^16) | random | gen / 11r | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9714 |
| 30,916 (2^16) | random | gen / r11 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9715 |
| 30,916 (2^16) | random | rr11 / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9716 |
| 30,916 (2^16) | random | 11rr / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9717 |
| 30,916 (2^16) | zero | 1111 / 111 | rand | rand | 1438 | 1158 | 0 | 0 | 24 | 0 / 0 | 9719 |
| 30,916 (2^16) | zero | gen / 111 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9721 |
| 30,916 (2^16) | zero | 1111 / gen | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9723 |
| 30,916 (2^16) | zero | gen / rr1 | rand | rand | 1438 | 1158 | 0 | 0 | 0 | 0 / 0 | 9725 |
| 30,916 (2^16) | random | 1111 / 111 | 0 | rand | 1438 | 1157 | 1 | **1** | 40 | 0 / 0 | 9801 |
| 30,916 (2^16) | random | 1111 / 111 | 0-32*32 | rand | 1438 | 1103 | 55 | **4** | 723 | 0 / 4 | 9802 |
| 30,916 (2^16) | random | 1111 / 111 | rand | 0 | 1438 | 1156 | 2 | **2** | 31 | 0 / 0 | 9803 |
| 51,931 (2^16) | random | 1111 / 111 | rand | rand | 1438 | 1322 | 0 | 0 | 24 | 0 / 0 | 9225 |
| 51,931 (2^16) | random | 1111 / 111 | 0-256*38 | 0-32*28 | 1438 | 1239 | 83 | **4** | 581 | 0 / 36 | 9226 |
| 51,931 (2^16) | random | 1111 / gen | rand | 0-32*28 | 1438 | 1294 | 28 | 0 | 192 | 36 / 0 | 9227 |
| 51,931 (2^16) | random | 1111 / 111 | 0-2048*38 | 0-256*28 | 1438 | 1322 | 0 | 0 | 24 | 0 / 0 | 9228 |
| 62,280 (2^16) | zero | 1111 / 111 | 128-256*38 | 0-32*28 | 1438 | 1347 | 56 | **4** | 675 | 0 / 2 | 9001 |
| 62,280 (2^16) | zero | 1111 / 111 | rand | rand | 1438 | 1403 | 0 | 0 | 24 | 0 / 0 | 9110 |
| 62,280 (2^16) | zero | 1111 / 111 | 128-256*38 | 0-32*28 | 1438 | 1351 | 52 | **4** | 693 | 0 / 4 | 9111 |
| 62,280 (2^16) | zero | 0000 / 000 | rand | rand | 1438 | 1403 | 0 | 0 | 25 | 0 / 0 | 9112 |
| 62,280 (2^16) | zero | 0000 / 000 | 128-256*38 | 0-32*28 | 1438 | 1343 | 60 | **4** | 670 | 0 / 3 | 9113 |
| 62,280 (2^16) | zero | bbbb / bbb | rand | rand | 1438 | 1403 | 0 | 0 | 25 | 0 / 0 | 9114 |
| 62,280 (2^16) | zero | bbbb / bbb | 128-256*38 | 0-32*28 | 1438 | 1354 | 49 | **4** | 696 | 0 / 4 | 9115 |
| 62,280 (2^16) | zero | 1111 / rrr | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9116 |
| 62,280 (2^16) | zero | 1111 / rrr | 128-256*38 | 0-32*28 | 1438 | 1382 | 21 | **4** | 244 | 0 / 4 | 9117 |
| 62,280 (2^16) | zero | rrrr / 111 | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9118 |
| 62,280 (2^16) | zero | rrrr / 111 | 128-256*38 | 0-32*28 | 1438 | 1365 | 38 | 0 | 0 | 0 / 0 | 9119 |
| 62,280 (2^16) | zero | 1rrr / rrr | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9120 |
| 62,280 (2^16) | zero | 1rrr / rrr | 128-256*38 | 0-32*28 | 1438 | 1379 | 24 | 0 | 0 | 3 / 0 | 9121 |
| 62,280 (2^16) | zero | rrr1 / rrr | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9122 |
| 62,280 (2^16) | random | 1111 / gen | rand | 0-32*28 | 1438 | 1403 | 0 | 0 | 64 | 0 / 0 | 9201 |
| 62,280 (2^16) | random | 1111 / gen | 128-256*38 | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9202 |
| 62,280 (2^16) | random | 1111 / gen | rand | 0-32*20 | 1438 | 1403 | 0 | 0 | 8 | 0 / 0 | 9203 |
| 62,280 (2^16) | random | 1111 / gen | rand | 0-32*24 | 1438 | 1403 | 0 | 0 | 32 | 0 / 0 | 9204 |
| 62,280 (2^16) | random | 1111 / gen | rand | 0-32*26 | 1438 | 1403 | 0 | 0 | 64 | 0 / 0 | 9205 |
| 62,280 (2^16) | random | 111r / gen | rand | 0-32*28 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9206 |
| 62,280 (2^16) | random | r111 / gen | rand | 0-32*28 | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9207 |
| 62,280 (2^16) | random | 0111 / gen | rand | 0-32*28 | 1438 | 1403 | 0 | 0 | 32 | 0 / 0 | 9208 |
| 62,280 (2^16) | random | 1111 / gen | rand | 0-64*28 | 1438 | 1403 | 0 | 0 | 8 | 0 / 0 | 9209 |
| 62,280 (2^16) | random | rrrr / 111 | 0-256*38 | 0-32*28 | 1438 | 1382 | 21 | 0 | 0 | 3 / 0 | 9210 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*4 | 0-32*28 | 1438 | 1402 | 1 | 0 | 0 | 0 / 0 | 9601 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*8 | 0-32*28 | 1438 | 1402 | 1 | 0 | 32 | 0 / 0 | 9602 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*16 | 0-32*28 | 1438 | 1394 | 9 | 0 | 0 | 0 / 0 | 9603 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*24 | 0-32*28 | 1438 | 1395 | 8 | 0 | 0 | 0 / 0 | 9605 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*38 | 0-32*24 | 1438 | 1401 | 2 | 0 | 39 | 2 / 0 | 9606 |
| 62,280 (2^16) | random | 111r / gen | 0-256*38 | 0-32*28 | 1438 | 1381 | 22 | 0 | 0 | 1 / 0 | 9608 |
| 62,280 (2^16) | random | 1111 / gen | 0-256*38 | 0-32*28 | 1438 | 1382 | 21 | **1** | 128 | 0 / 4 | 9611 |
| 62,280 (2^16) | random | 1111 / 111 | rand | rand | 1438 | 1403 | 0 | 0 | 24 | 0 / 0 | 9718 |
| 62,280 (2^16) | random | gen / 111 | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9720 |
| 62,280 (2^16) | random | 1111 / gen | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9722 |
| 62,280 (2^16) | random | gen / rr1 | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9724 |
| 62,280 (2^16) | random | rrr1 / gen | rand | rand | 1438 | 1403 | 0 | 0 | 0 | 0 / 0 | 9726 |
| 62,280 (2^16) | random | 1111 / 111 | 0 | rand | 1438 | 1401 | 2 | **2** | 40 | 0 / 0 | 9806 |
| 62,280 (2^16) | random | 1111 / 111 | 0-32*32 | rand | 1438 | 1319 | 84 | **4** | 939 | 0 / 4 | 9807 |
| 62,280 (2^16) | random | 1111 / 111 | rand | 0 | 1438 | 1403 | 0 | 0 | 31 | 0 / 0 | 9808 |

Reading of the table: Boolean folds with random positions do not leak (the final words alone never
do, Proposition D, and rows are dense); up to three Boolean challenges do not leak with any positions
tried; all four level-0 folds Boolean leak only when nearly all positions of both trees are low; all
seven Boolean plus ONE low row leak: level-0 position 0 gives leak 1 / 2 / 1 at 30,916 / 62,280 /
3,692 data words (seeds 9801, 9806, 9811; 40 = 24 + 16 pads in the clear), rows 0..31 give leak 4 of
4 with 598 to 939 pads in the clear (seeds 9802, 9807, 9812), level-1 position 0 gives leak 2 / 0 / 0
(seeds 9803, 9808, 9813; it needs a block whose last word uses one of the 7 pads `P[16 l + 15]`).
Seed 9216 is the same event found by accident: its random level-1 positions contained row 0
(probability 2^-12.2), leak 1, 31 = 24 + 7 pads in the clear. The same position sets with generic
challenges (seeds 9804, 9805, 9809, 9810, 9814, 9815) have leak 0. The Boolean runs at N = 2^17 were
lost to the machine's memory limit; the mechanism does not depend on N.

Consequences. (1) "Clear-view zero knowledge" cannot hold for all challenge values; any proof must
exclude a challenge event. (2) The designers' rejection of `x_1 = 0` does not cover `x_1 = 1` nor the
other folds; rejecting Boolean fold challenges at all seven folds in the verifier (and failing in the
prover) costs 14 * 2^-128 completeness and removes this family; it does not prove (LF). (3) Extending
rule 2 from "mod 128" to nothing stronger is fine for the final words but leaves the level-0 lane
(mod 16) unprotected against this verifier.

### 5.2 Fiat-Shamir: probability that an honest proof lands on a leaking configuration

* The observed leaking configurations are of two kinds. (i) All seven fold challenges Boolean and at
  least one low row (level-0 row 0, level-1 row 0, or more): leak 1 to 4. (ii) The four level-0
  challenges Boolean, level-1 challenges generic, and essentially ALL positions low (38 level-0
  positions below 256 and 28 level-1 positions below 32: leak 4 and 1 in seeds 9117, 9611; with 24 of
  28 low level-1 positions, or 24 of 38 low level-0 positions, or one of the four challenges generic:
  leak 0). One, two or three Boolean challenges with any positions tried: leak 0. An honest proof
  draws each fold challenge as a hash output after its own grinding: probability 2^-127 per challenge
  to be Boolean. Kind (i): 2^-889 times 2^-12; kind (ii): 2^-508 times a position event below 2^-300.
  Negligible.
* Unobserved leaking configurations are the zero set of the minors of section 3.3: for a fixed
  (pi, positions) with certificate (*), probability <= about 2^-104 to 2^-108 over scales and
  challenges. This is the term that an explicit A4 error would carry (it is larger than the tier-1
  terms 2^-112.6 .. 2^-114.9 of `real3072.md`, because the DEEP rows have high degree; the estimate is
  crude and could be sharpened by treating the DEEP rows separately).
* Who can bias the challenges: only the prover. Grinding nonces are the FIRST valid nonce
  (`sumcheck.rs` `grind`, l.91-100), a deterministic function of the transcript, so an honest prover
  exercises no choice; positions and challenges are hashes of prover messages, so no party other than
  the prover can influence them. A prover that deliberately grinds its own seeds towards a leaking
  configuration only harms its own witness (2^-127 per Boolean challenge makes even that infeasible
  beyond one challenge). In the device setting the host supplies no randomness (`Device::fill_random`
  is the device's own generator; the host-facing callbacks are an image cache and authenticated key
  frames), so a malicious host cannot steer challenges either. CLOSED for the non-interactive proof,
  conditional on (LF).

---------------------------------------------------------------------------------------------------
## 6. Class (f), (g): seeds, several proofs, device path (READ)

Every random object of a proof and its source (`beep/mod.rs` l.453-491: `random_seed` fills 32 bytes
from `SysRng` in the stock path; `random_fields(n)` = keyed BLAKE2Xs stream `Hinoki/S1/field-masks`
of a fresh `random_seed()`):

| object | where | source |
|---|---|---|
| bridge pads (row-fold XOR pads, column pads, quotient pads, unused bits) | `bitz/mod.rs` `pad` l.166 | one fresh seed |
| fp64 round pads, redraws on non-canonical values | `bitz/mod.rs` l.182 | one fresh seed per redraw |
| Pallas pads (64 uniform bytes each, `from_uniform_bytes`) | `bitz/mod.rs` l.188 | one fresh seed |
| GKR / circuit / ring-switch masks, trace seeds, blind | `pcs/mod.rs` `BinaryMasks::sample` l.231 | one fresh seed |
| mixer seed (PUBLIC, in the proof header) | `beep/mod.rs` `prepare_message` l.220 | one fresh seed, sent raw |
| the 3,072 compact pads | `compact_mask.rs` `mask` l.88 | one fresh seed |
| level-0 salts, level-1 salts | `beep/mod.rs` `commit` l.433 (called per level) | one fresh seed each, stream `Hinoki/S1/row-salts`, 32 bytes at offset 32 * row |

* Nothing is derived from the witness, the message or the instance in the stock path;
  `CommittedWitness::new` is called once per proof (`proof/prover.rs` l.75) and is not exposed for
  reuse. Two proofs for one witness therefore have independent pads, mixer seeds and salts, unless the
  OS generator repeats. Multi-proof zero knowledge follows from one-proof zero knowledge by the usual
  hybrid. CLOSED by code, conditional on the generator. (If the generator repeated its whole output,
  two proofs of the same statement and witness would be byte-identical; with different witnesses and
  the same pads the difference of two views would leak, as the task anticipated. Nothing in the stock
  path defends against that; the device path does, next item.)
* The published mixer seed is a raw generator output while the pad and salt seeds are other outputs of
  the same generator: hiding the pads assumes the generator is a CSPRNG (forward/backward
  unpredictability between consecutive 32-byte outputs). Standard, stated for completeness.
* Device path (`lowmem/mod.rs` l.142-160, l.560-600): `random_seed` returns
  `BLAKE2s(key = seed_key; draw_index || device_random)`, `seed_key` = hash of (key digest, instance,
  the advice cells the prover reads, the binary inputs). Draw indices are distinct inside a proof, so
  seeds are distinct even if the device generator is stuck; with a stuck generator a repeated
  (statement, witness) gives an identical proof and a different witness gives independent seeds. The
  pads are drawn by the SAME code (`CommittedWitness::new` -> `prepare_message` -> `mask`), the
  low-memory commit hashes the same leaves (`commitment.rs` l.121-202), and the repository's tests
  compare the low-memory and stock provers byte for byte under fixed randomness
  (`proof/tests/binary_circuit.rs` l.417-433, `with_fixed_randomness`). CLOSED by code for the draw
  structure. Residual, documented in the source ("That protects only a witness too large to guess"):
  if the device generator silently fails AND the witness is guessable, the public mixer seed
  `BLAKE2s(seed_key(witness); 0 || r)` is a test value for a witness guess when r is known or
  constant. That is a failure of the randomness assumption, not of the protocol.
* Not examined: `fill_random` implementations of actual devices; whether callers ever prove the same
  witness under two different keys with a stuck generator (the key digest is in `seed_key`, so the
  seeds differ).

---------------------------------------------------------------------------------------------------
## 7. Class (h): sizes, nonces, grinding (READ + measured)

* Proof bytes (`proof/proof_encoding.rs`): root 32, mixer seed 32, binding values 32, nonce 8, Pallas
  stream of length `key.pallas.proof_len()`, fp64 proof of length `encoded_len(rounds)`, reduction
  stream of length fixed by the key (`BinaryMasks::proof_lengths`), opening stream = fixed prefix +
  BEEP part; `Policy::accepts_proof_len` (`beep/mod.rs` l.165-195): BEEP length = fixed + 32 *
  (number of multiproof siblings), "Only the multiproof sibling count depends on the transcript". The
  sibling count is a function of the two position sets. So the length is a function of the positions
  (hash outputs) only. CLOSED by code.
* Measured on the real prover (section 8.2): lengths over 1,000 proofs per witness: min / median /
  max / mean = 49,546 / 50,666 / 51,530 / 50,622.9 and 49,258 / 50,634 / 51,498 / 50,612.2 bytes
  (difference of means 10.7 bytes against a spread of about 2,000).
* Nonces: first valid nonce, deterministic in the transcript; their bytes have the expected geometric
  shape, equal for both witnesses (the "non-constant bits far from 1/2" of the log are exactly the
  nonce bytes at offsets 97, 333, 341, 581 + 40 k, ...). A simulator computes them the same way.
* Aborts: the prover returns an error instead of a proof when a sacrifice challenge tau is 0
  (`masked_pallas.rs` `sacrifice`, `gkr/transcript_masks.rs` `product`), when the first fold challenge
  is 0, or when a masked integer is out of range (never for an honest witness: `column_bits` and
  `fold_bits` are proven bounds, checked in `mixes` and after `exchange.integer`). Probability about
  2^-128 per event; a witness-dependent abort rate at that level is below every other term.
* Not examined: timing, memory access patterns, the number of redraws of fp64 round pads (it changes
  only how many seeds are drawn, not the proof).

---------------------------------------------------------------------------------------------------
## 8. Class (i): the pre-BEEP layers

### 8.1 Reading (targets chosen for risk; not a complete audit)

Pattern everywhere: a message is `clear value + one committed mask word` (or XOR on the exact bit
width), or a function of mask words only; products go through a committed triple (a, b, c = a b) with
masked operands `x = L + a`, `y = R + b` and a sacrificed triple (a', b', c') opened as
`d = a -/+ tau a'`, `e = b -/+ b'` with tau a later challenge, rejected if 0. The verifier keeps every
check as an affine form in mask words; all forms are batched into the single claim `<q, D> = t` that
BEEP opens. Checked:

| item | where | finding |
|---|---|---|
| Pallas stream: one pad per message | `masked_pallas.rs` `private` / `mask_at` (running counter `messages`, `finish` rejects unless `messages == layout.messages` and `products == layout.products`) | each announced field uses its own index; no index is used twice |
| Pallas products | `masked_product`, `sacrifice`, `check_batched_products` | per product its own triple at `product_start(i)`; batched mode (products >= 4): 2 fresh pads per round at `batch_start + 2 round (+1)`, one terminal triple with sacrifice; the unsacrificed triples are tied by the masked batch sumcheck |
| GKR and binary-gate masks | `gkr/transcript_masks.rs` `round_field` (counter `next_word`), `children` / `product` at `layout.product(depth)`; callers `gkr/mod.rs` l.843 (depth 0), l.1024 (depth 1 + d, d < rows_log), `binary_sumcheck.rs` l.94 (depth 0), l.181 (depth 1), l.203-231 (depth = level index, descending, stops at 0) | depths are distinct within one mask state; `finish` rejects unless `next_word == round_words` and the check count matches; no triple is used for two child pairs |
| integer messages | `bitz/mod.rs` l.520-530 (row folds: `fold ^ word(pad, start, fold_bits)`, fold < 2^(64 + rows_log) = 2^fold_bits), `fp64_bit_sumcheck.rs` l.181 (`clear ^ (pad & mask)`, clear < 2^column_bits checked l.159-163), `masked_quotient` (24-bit XOR; the number of summands is below 2^24 by `Layout::new`) | XOR pad on exactly the value's bit width: uniform |
| fp64 round pads | `bitz/mod.rs` `pad` l.172-187 | rejection sampling to canonical Fq2: exactly uniform |
| Pallas pads | l.188-207 | `from_uniform_bytes` of 64 bytes: within 2^-256 of uniform |
| trace-zero values and blind | `ring_switch/trace_packing.rs` (per `understand-disclosures-code.md` 2.5; not re-read line by line) | `U_k = s_k^2 + s_k + Z_k`, Z_k of trace 0: uniform on the trace-zero hyperplane; `A = r + sum delta_k s_k` uniform through r |

Consequence (argument, not a full proof): given the witness and the challenges, the map (mask words
used as masks) -> (pre-BEEP messages) is a bijection onto the product of the message domains, so the
pre-BEEP messages are uniform and independent of the witness; the derived claim value t is a public
function of them. Together with Lemma 1 this is the composition A4 <= (PRE) + (LF) of section 0.
Not checked by me: lookup selection (`pallas_gate_sumcheck/lookup_selection.rs`), separated-binary
bindings, word additions, the low-memory variants of the sumchecks, and the count of masks against
messages for the real Recovery relation (the counters above make a mismatch an abort, not a leak).

### 8.2 Two-witness experiment on the real prover (3,072 pads)

Test `cv_two_witness_statistics` (`ws/crates/hinoki/src/proof/tests/cv.rs`). Circuit: the repository's
`StaticCircuit` with the private square root made a parameter (w^2 = 4: w = 2 or w = -2, same
instance) plus a binary circuit with three free private input bits and two AND gates; profile
`beep-mask-pallas-compact:6-8~14-10`, row_log 16, recursive_k 3, grinding 18; the key has N = 2^13
packed words. Witness A = (+2, bits 000), witness B = (-2, bits 111). 1,000 real proofs each, fresh
system randomness; per-bit counts over the common prefix of 49,258 bytes (394,064 bit positions; the
prefix contains the header, the Pallas stream, the fp64 proof, the whole BitZ / GKR reduction stream,
the binary-gate and ring-switch part and most of BEEP). Log `logs/i_two_witness_n1000.log`.

* Bits constant in both groups: 19,906, all equal between the groups (high bytes of nonces, bits
  above `column_bits` = 40 of the 25 column sums, top bits of Pallas field encodings: public
  structure). **Bits constant in both groups with different values: none.** So no fixed-offset
  message is an unmasked function of the witness.
* Two-sample z over the other 374,158 bits: histogram of |z| in unit bins 256,893 / 100,117 / 16,158 /
  969 / 20 / 1, maximum 5.05; two bits above 4.5 (bit 6 of byte 16,675: 571 vs 466; bit 1 of byte
  26,893: 444 vs 557), both inside the BEEP part. Expected number above 4.5 by chance: about 2.5;
  above 5.05: 0.17. Rerun with 700 proofs per witness (`logs/i_two_witness_n700_rerun.log`, 396,112 bit positions): no constant-and-different bit; maximum |z| 4.60; the two bits above 4.5 are other ones (bit 183,047: 385 vs 299; bit 197,550: 298 vs 383) and neither bit of the first run is above 4.5 again. Lengths in the rerun: means 50,622.3 and 50,627.4 bytes. So: chance.
* Detection power: a per-bit frequency difference of about 0.11 or more. It cannot see leaks that do
  not move single-bit marginals (e.g. a relation between two masked values), and the toy circuit has
  no lookups, no temporary levels, fewer than 4 Pallas products (individual sacrifices, not the
  batched check). It is a smoke test of (PRE), not a proof.
* The experiment "fix all randomness, change the witness, see which messages move" is uninformative
  on the real prover: the root changes with the witness, so every later challenge and message
  changes. A version with frozen challenges would need a patched transcript; not done.

---------------------------------------------------------------------------------------------------
## 9. Class (b): zero region and layout (summary)

* Public zeros `m[3072..first_block)`: 128 words (first payment key) to 58,624 words. Effects: final
  words of zero blocks are the constant 0 (246 of 512 for the first circuit); low rows of both trees
  become partly computable from the proof (class S); the pad rank of the view drops by that many
  identities (1,158 for 30,916 data words against 1,403 for 62,280, both "deficit 0"). None of these
  identities has a data part (leak 0 in every generic-challenge run).
* Filler words `first_block..start` (20 to 107 words): scaled pads without data and without claim
  weight; they only add pad-only functionals.
* Layout of the first payment key: start = 3,256, so the first 840 data words are level-0
  coefficients 203..255 and are covered by rows below 256 (probability 3.7% per proof to open one such
  row, about 2^-10 per query). With generic challenges all runs with 2 to 38 such rows have leak 0;
  with Boolean level-0 folds they are the words the malicious verifier reads first.
* A data word is 128 witness bits packed into one field element; two data words that share a pad give
  the pad-free functional `m[pos]/s + m[pos']/s' = D/s + D'/s'`, and about 10 to 37 (max 61) words
  share each pad. Such a functional would be fatal for low-entropy data IF the view contained it; by
  Lemma 1 it does not whenever L holds, and no view row is a single message word unless all seven
  fold challenges are Boolean.

---------------------------------------------------------------------------------------------------
## 10. What I did not do

* No proof of (LF); no bound on the mixer-seed probability in Proposition D; degree bound of 3.3 is an
  estimate.
* The rank lab is the synthetic plan of the harness (validated against the real prover in the earlier
  round at 2,048 and 3,072 pads); I did not re-run `r3-validate`.
* No run on the real Orchard circuits for the two-witness test (toy circuit under the real ladder).
* Pre-BEEP reading is partial (section 8.1 lists what was read).
* Nothing about the Merkle digests and salts (outside A4), soundness, BLAKE2s as a concrete function,
  several proofs under one oracle beyond the seed provenance of section 6.
