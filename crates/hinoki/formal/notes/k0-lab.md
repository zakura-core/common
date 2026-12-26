# k0-lab: numeric lab for (K0) and (K_x)

Scope: exact GF(2^128) rank computations on a structural model of the gamma_0 = 0 view T_0 of the BEEP
opening, Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only. 695 runs, all with a
full-U exactness certificate. Nothing in the repo was changed. Everything is under
`/tmp/claude-0/s/819529963963/scratchpad/k0/lab/`.

Status words: PROVED (complete argument in this note), MEASURED (exact ranks, finitely many runs),
EXPLAINED (mechanism given, not a complete proof), OPEN.

Read before this note: `/home/user/common/crates/hinoki/formal/notes/row-condition.md` sections 2, 4, 5, 7.

---------------------------------------------------------------------------------------------------
## 0. Results in brief

1. **(K0) held in every run with unspecialised challenges: 341 of 341** (329 distinct transcripts: 220
   uniformly random position sets, 69 hand-built adversarial position sets, 30 dense low-index random
   position sets, 10 many-probe runs; 12 of them repeated by brute force on all 32,256 U coordinates).
   kappa_0 = 0, rank(coef mod nc) = 13, in each. MEASURED. This is not a proof for every position set.
2. **No position set with kappa_0 > 0 was found.** All 40 runs with kappa_0 > 0 are challenge
   specialisations, and all 40 fall under five explicit conditions C1..C5 (section 4). Conversely every
   one of the 693 Recovery runs that violates none of C1..C5 has kappa_0 = 0. MEASURED.
   C1..C4 are PROVED to force kappa_0 >= 1 for every position set; so any proof of (K0) must exclude
   them. They are hypersurfaces in the challenges, of total probability at most 17 / 2^128 (section 4.3).
3. **rank(coef mod nc) <= 13 holds for all challenges and positions, with no hypothesis on the batching
   scalars** (PROVED, section 3.1): the relation has coefficient 1 on the first coefficient row of the
   last fold. So kappa_0 >= 0 always, and no run had kappa_0 < 0.
4. **Per-fold triangular ranks on W_f are (0,2,2,2,2,2,2) in all 341 unspecialised runs**, sum 12.
   New: the rank of the six rows of folds 0,1,2 on W_2 is 5 in all 341 runs, so a block-triangular
   certificate reaches 13 = 5 + 2 + 2 + 2 + 2 (section 5). MEASURED; the inequality it feeds is PROVED.
5. **(K_x) held for all 2,553 level-0 and 3,818 level-1 probe rows** at data size 30,100, including 140
   level-1 rows with d_x^U = 0 and 129 with d_x^U in 1..6, and 277 level-0 rows with d_x^U < 16.
   MEASURED. The known failure at data size 3,072 is reproduced as a positive control.
6. Boolean fold challenges and unit batching scalars leave rank(nc) unchanged and keep kappa_0 = 0 in all
   64 adversarial position families and 15 random ones (section 7). MEASURED. All-zero DEEP points also
   give kappa_0 = 0 but lower rank(nc) by about 62 to 69, so that point is not a valid certificate.

---------------------------------------------------------------------------------------------------
## 1. What is computed

### 1.1 Model and its relation to the code

`k0lab.c` builds every row of T_0 as a functional on the full message (N = 2^15 words). The builder is
the one of `formal/experiments/models/consolidate/rk2.c`, changed only so that all challenges are drawn
first and can be overridden. Code read for this note, `crates/hinoki/src/pcs/beep/mod.rs`:

| row family | count | code |
|---|---|---|
| header pins, weight X_i(z^16) z^j on word 16i+j | 2 | l.797-810, `interleaved_factors` l.505-515 |
| DEEP rows (even, odd), fold 0 weight X_i(z^8) z^j on pair 8i+j, other folds `basis.at(log, z)` on the pair index | 2 x 37 | l.818-850 |
| coefficient rows c0 = sum f0 w0, c1 = sum (f0+f1)(w0+w1) | 2 x 7 | l.851-859 |
| fold: `bind_low`, then weights = gamma[0] weights + sum gamma[i] deep_i | | l.742-747, l.873-896 |
| level-1 pins `basis.at(11, z)` on m_4 | 2 | l.915-923 |
| opened level-0 rows (16 lanes), then weights = gamma[0] weights + pins + sum coeff X(alpha_q) | 37 x 16 | l.938-948, l.983-997 |
| final message | 256 | l.899-905 |
| opened level-1 rows (8 lanes, the redundant 8-lane view) | 28 x 8 | l.943-945, `final_rows` l.634-672 |

Total 1,150 nc rows and 14 coefficient rows, 1,164 as in the notes. gamma_0 = 0 means the weight vector
starts at 0 before the header pins are batched in. Pads, pi and scales do not occur.

Names of the challenges in the logs and below: `hz0,hz1` header pin points (these are
`binding_points(root, seed)`, l.797, not transcript challenges), `hg0,hg1` their batching scalars,
`dzF.S` DEEP point S of fold F, `xF` fold challenge, `fgF` = gamma[0] after fold F, `dgF.S` batching
scalar of DEEP point S of fold F, `sw` = gamma[0] at the level switch, `lz, lg` level-1 pin points and
scalars, `qgI` query scalars. The verifier rejects x0 = 0 (l.867); it does not reject x0 = 1.

Model caveat. The model was not differentially tested against the Rust in this lab. Its lineage is
`rk2.c` (independently written reviewer model). One internal consistency check was added: the sumcheck
relation of section 3.1, with its predicted coefficients, was evaluated in all 252 runs of the second
binary and holds in each. That checks the weight chain against `bind_low` and the final message; it
would not detect a wrong evaluation basis.

### 1.2 Column set and exactness (PROVED)

Ranks are ranks of functionals on F^U, U = [0,2048) + [2560,N), 32,256 coordinates. Elimination is done
on a column set S of 3,456 coordinates: all 16 lanes of the 96 pad words a < 96, and for every other
nonzero word one lane l with e0[l] != 0 (e0 = equality table of x0..x3).

Exactness does not rest on Theorem F. With `-full` the program does this:
* eliminates with an identity augmentation, so that each row that is dependent on S comes with its
  explicit relation;
* takes a maximal independent set on S (nc rows first, then coefficient rows, then probe lanes);
* evaluates every relation on all 32,256 U coordinates.

If every relation holds on U, then the independent set stays independent on U (more columns) and every
other row is the same combination of it on U as on S. So restriction U -> S is injective on the span of
all rows, and every rank and every rank modulo a subspace agrees on S and on U. All 695 runs have this
certificate: 0 failed relations.

Checks on the method:
* Negative control (`negative_control.log`): with a prefix of 40 words instead of 96 the verification
  reports 4, 16 and 27 failed relations for the kernel systems of folds 1, 2, 3. The check is not vacuous.
* Brute force (E6): 14 runs eliminated directly on all 32,256 coordinates. The 13 that repeat an S-run
  agree with it in every recorded quantity (ranks, patterns, probes); the 14th agrees with a test run.
* The scalar and the AVX-512 builds give identical output (`test/`).

For reference, the Theorem-F hypothesis that matters here (lane slices injective on the prefix) is also
printed per run: rank on the prefix equals rank on all nonzero words in 695 of 695.

### 1.3 The triangular quantity (definition and exact computation)

W_f = {m in F^U : nc(m) = 0, m_{f+1} = 0}. The program parametrises {m supported on S : m_{f+1} = 0} by
eliminating, in every group of 2^(f+1) consecutive coordinates, one coordinate with nonzero equality
weight; the same is done on U for the verification. The verified relations make the result exact for
W_f as defined on all of U (same argument as 1.2, applied to the subspace). Reported per fold:
`tri_f` = rank of the two coefficient rows of fold f on W_f; `cum_f` = rank of all coefficient rows of
folds <= f on W_f; `hi_f` = rank of the rows of folds > f on W_f (0 in every run, as it must be).

Difference from `tri.log` of the consolidated note: there the 24 probe lanes were also imposed. Here
W_f uses the nc rows only.

---------------------------------------------------------------------------------------------------
## 2. Experiments

One line per run in `summary.tsv`; one log per run in `logs/<exp>/`, concatenated in `logs/<exp>.log`.

| exp | what | runs | kappa_0 = 0 | kappa_0 > 0 | tri = 0222222 | probes L0 / L1 | K_x failures |
|---|---|---|---|---|---|---|---|
| E1 | random positions, random challenges (seeds 1001..1220) | 220 | 220 | 0 | 220 | 659 / 1100 | 0 |
| E2 | 64 adversarial position families, random challenges | 69 | 69 | 0 | 69 | 298 / 403 | 0 |
| E7 | dense low-index random position sets | 30 | 30 | 0 | 30 | 244 / 248 | 0 |
| E5 | many probes per transcript | 10 | 10 | 0 | 10 | 100 / 164 | 0 |
| E6 | brute force on all of U (10 random, 3 special, 1 with hg = 0) | 14 | 13 | 1 | 13 | 47 / 72 | 0 |
| E3 | special challenge values, random positions | 118 | 103 | 15 | 89 | 355 / 591 | 0 |
| E4 | adversarial positions with special challenges | 16 | 15 | 1 | 13 | 44 / 60 | 0 |
| E8 | targeted follow-ups to characterise kappa_0 > 0 | 58 | 35 | 23 | 39 | 174 / 290 | 0 |
| E9 | each E2 family at (x = 1, all scalars 1) and at (DEEP points 0); 15 random at two Boolean points | 158 | 158 | 0 | 143 | 632 / 890 | 0 |
| E10 | control: data size 3,072 and 3,200 | 2 | 2 | 0 | 1 | 6 / 18 | 9 (at 3,072) |
| E11 | relation H_6 of section 3.1 only (no probes, no tri) | 8 | | | | | |

Totals for the Recovery profile: 693 runs, 653 with kappa_0 = 0, 40 with kappa_0 > 0, none below 0.
"At least 200 on the Theorem-F set and at least 10 on full U" is met as: 679 runs on S each certified
on all of U, and 14 by direct elimination on U.

Position families in E2 (each with probes placed next to the structure; arguments in `jobs.txt`):
* low indices: level-0 0..36; level-1 0..27; both; random subsets of [0,64), [0,256), [0,2048);
* aliases (shells -1, 0): positions 0..6, 0..3, 8..14, 0..15, with and without level-1 rows 0, 1 opened;
* octets: one full, 7 of 8, four full, four times 7 of 8, the top octet;
* shells 1, 2, 3, 4, 7 of `hall-exceptional.md` section 4.3: saturated, full, with and without the
  level-1 rows of the shell (rows 2,3 with 16..31; 32..38,40..46 with rows 4,5; 64..100 with 8..15;
  128..164 with 16..31; 1024..1060 with 128..155);
* consecutive runs: in the middle, at the top, across 2048 and across 256, in both trees;
* cosets: a 5-dimensional F_2-subspace with spread bits and a shift of it, an aligned 32-block, high
  bits only, equal low 11 bits (level 0), equal low 8 bits (level 1);
* multiples of 8, 16, 2048 (level 0) and 256 (level 1), and both;
* shared between the trees: level-0 positions inside the octets of the opened level-1 rows (low and
  high), the same 28 integers in both trees, 0..27 in both.
E7: 37 of the first B0 level-0 rows and 28 of the first B1 level-1 rows for (B0,B1) in (40,29), (48,32),
(64,32), (64,64), (128,64), (256,32), (256,256), (2048,256), (2^17,29), (40,2^16), (512,128).

rank(nc) is 1,113 in all 220 random runs. In E2 and E7 it takes 19 values between 1,062 and 1,113.
kappa_0 = 0 at each of them: (K0) did not react to any identity among the nc rows.

---------------------------------------------------------------------------------------------------
## 3. Facts proved in passing

Notation: W_f the weight vector before fold f (a functional on m_f), C_f = <W_f, m_f>,
H_f = <bind(W_f, x_f), m_{f+1}>. "= mod nc" means equality modulo the span of the nc rows on F^U.

### 3.1 rank(coef mod nc) <= 13 for all challenges (PROVED)

Expanding the bilinear form pair by pair gives H_f = c0_f + x_f (C_f + (x_f + 1) c1_f), the formula of
mod.rs l.873. The weight update gives C_{f+1} = fg_f H_f + sum_s dg_{f,s} <deep_s, m_{f+1}>, and
<deep_s, m_{f+1}> = (1 + x_f) even_s + x_f odd_s is an nc combination. At the level switch the extra
terms are the level-1 pin rows and the e0-combinations of the opened level-0 rows, both nc.
C_0 = sum hg_s pin_s is nc. Hence, mod nc,

    H_f = c0_f + x_f (x_f + 1) c1_f + x_f fg_{f-1} [sw if f = 4] H_{f-1},   H_{-1} := 0,

and H_6 is a functional of m_7, which is the final message, so H_6 = 0 mod nc. The coefficient of c0_6
in H_6 is 1. So the 14 rows satisfy a nontrivial relation mod nc for every value of every challenge.
No batching scalar needs to be nonzero (compare Lemma 4.2, which is the gamma_0-generic statement).

Checked: fg_6 H_6 = 0 mod nc with these coefficients in 252 of 252 runs of the second binary (`CLAIMREL`
lines; 14, 7, 6, 4, 2, 1 or 0 nonzero coefficients). That check is vacuous when fg_6 = 0, so H_6 itself was
checked in 8 further runs (E11: fg_6 = 0, every scalar 0, all x = 1, all fg = 0, sw = 0, all points 0,
low positions, a random run): it holds in each. fg_6 = 0 gives kappa_0 = 0 (two runs).

Equivalent form of (K0): the 13 rows other than c0_6 are independent mod nc.

### 3.2 Fold 0 reduces to the even halves of the two header pins (PROVED)

Let E_s = sum_{i,j'} X_i(hz_s^16) hz_s^(2j') m[16i+2j'] and O_s the same sum over m[16i+2j'+1]. Then
pin_s = E_s + hz_s O_s, c0_0 = hg_0 E_0 + hg_1 E_1, c1_0 = sum_s hg_s (1 + hz_s)(E_s + O_s). For hz_s != 0,

    c1_0 = hg_0 k_0 E_0 + hg_1 k_1 E_1  mod nc,   k_s = (1 + hz_s)^2 / hz_s.

The determinant is hg_0 hg_1 (k_0 + k_1) = hg_0 hg_1 (hz_0 + hz_1)(hz_0 hz_1 + 1)/(hz_0 hz_1).
Consequences:
* If it is nonzero, span(c0_0, c1_0) + nc = span(E_0, E_1) + nc. Then (K0) is the statement that
  E_0, E_1, the ten coefficient rows of folds 1..5 and c1_6 are independent mod nc.
* If it is zero, c0_0 and c1_0 are dependent mod nc. That relation does not involve c0_6, so with 3.1
  there are two independent relations and kappa_0 >= 1. This holds for every position set.

### 3.3 Tensor weights (PROVED)

Call b a pair tensor with ratio xi if b[2t+1] = xi b[2t] for all t. `basis.at(log, z)` is one with
xi = z (X_1(z) = z); the header pin is one with xi = hz_s.
Lemma. Let W_f = sum_s c_s b_s with b_s pair tensors of ratios xi_s and <b_s, m_f> in span(nc).
If x_f != 0 and 1 + xi_s (1 + x_f)/x_f != 0 for every s, both coefficient rows of fold f vanish on W_f.
Proof. On W_f, m_f[2t+1] = rho m_f[2t] with rho = (1 + x_f)/x_f. Put phi_s = sum_t b_s[2t] m_f[2t]. Then
0 = <b_s, m_f> = (1 + rho xi_s) phi_s, so phi_s = 0, and c0_f = sum c_s phi_s = 0,
c1_f = sum c_s (1 + xi_s)(1 + rho) phi_s = 0. QED

Consequences, all matching the logs:
* tri_0 = 0 whenever x_0 != 0 and hz_s != x_0/(1 + x_0) (W_0 is the two pins). This is the "0" of the
  pattern 0222222; it was 0 in all 693 runs.
* fg_{f-1} = 0 gives tri_f = 0 (W_f is then a sum of DEEP weights); sw = 0 gives tri_4 = 0.
* x_f = 0 gives tri_f <= 1: on W_f the even entries of m_f vanish, so c0_f = 0. Measured 1.
* For f = 6, W_6 = ker(nc), because the final words are nc rows. So tri_6 is the rank of the fold-6 pair
  mod nc. With fg_5 = 0 the lemma gives c0_6, c1_6 in span(nc), hence rank(coef mod nc) <= 12 and
  kappa_0 >= 1, for every position set (needs x_6 != 0 and dz5.s != x_6/(1 + x_6) for the s with
  dg5.s != 0; the variant x_6 = 0 was measured, kappa_0 = 1).

---------------------------------------------------------------------------------------------------
## 4. Every configuration with kappa_0 > 0

### 4.1 The five conditions

| | condition | probability | status of "forces kappa_0 >= 1" |
|---|---|---|---|
| C1 | hg_0 = 0 or hg_1 = 0 | 2 / 2^128 | PROVED (3.2) |
| C2 | hz_1 = hz_0 or hz_1 = 1/hz_0 | 2 / 2^128 | PROVED (3.2), for hz_s != 0 |
| C3 | dz0.s = hz_t^2 for some fold-0 DEEP point s and header pin t | 12 / 2^128 | PROVED: then E_t is the even DEEP row of that point, so E_t is nc and c0_0, c1_0 are dependent mod nc |
| C4 | fg_5 = 0 | 1 / 2^128 | PROVED (3.3) |
| C5 | dg_{f,s} = 0 for all folds f <= 4, all qg = 0, lg_0 = lg_1 = 0 | below 2^-5000 | EXPLAINED |

C5: the weights then stay a combination of the two folded header tensors through fold 5. Each tensor
contributes one new functional per fold, and the final message determines both tensor evaluations
separately, which is one relation more than 3.1. Measured kappa_0 = 1 (4 runs). One nonzero scalar among
dg0.0, dg3.0, qg0, lg1 restores kappa_0 = 0 (one run each); a nonzero dg5.0 does not (1 run), in line with
3.3; dg6 never enters a coefficient row.

`cond_all.txt` evaluates C1..C5 on the challenge values of all 693 Recovery jobs:

| | kappa_0 = 0 | kappa_0 > 0 |
|---|---|---|
| no condition holds | 653 | 0 |
| some condition holds | 0 | 40 |

So within this lab "kappa_0 > 0" and "C1 or ... or C5" coincide. MEASURED. This is not a claim that the
list is complete; it is the list that survived 352 special-value runs, 192 of them designed to break it.

### 4.2 The 40 runs (`kappa_positive.txt`)

| kappa_0 | override | conditions | notes |
|---|---|---|---|
| 1 | hg0 = 0 | C1 | fold-0 pair has rank 1 |
| 2 | hg0 = hg1 = 0 (3 runs, one by brute force on U) | C1 twice | fold-0 rows are zero |
| 1 | hz1 = hz0; hz both 0; hz both 1; hz = lz all equal; hz, lz both 0 | C2 | rank(nc) 1,112 or 1,111 |
| 1 | hz1 = 1/hz0 (2 runs); hz both in GF(4) (2 runs) | C2 | **rank(nc) stays 1,113**; in GF(4) the two elements other than 0, 1 are inverse to each other |
| 1 | dz0.0 = hz0^2; dz0.0 = dz0.1 = hz0^2; all six fold-0 points = hz0^2 | C3 | |
| 2 | dz0.0 = hz0^2 and dz0.1 = hz1^2 | C3 twice | fold-0 pair has rank 0 |
| 1 | fg5 = 0 (2 runs); fg5 = x6 = 0; fg4 = fg5 = 0; all fg = 0 (with and without sw = 0) | C4 | fold-6 pair is nc |
| 1 | all dg, qg, lg = 0 (2 runs); the same with all fg = sw = 1; the same with dg5.0 random | C5 | pairs all have rank 2; c0_6 and c1_6 both depend on earlier rows |
| 1 | every pin and DEEP point equal | C2 | |
| 1, 1, 2 | every pin and DEEP point in GF(16) (3 runs) | C2 or C3 by coincidence among 14 values | |
| 5, 5 | every pin and DEEP point in GF(4) | C2, C3 | |
| 3 | hz = 0 and fold-0 DEEP = 0 | C2, C3 | |
| 4 | all DEEP = 0 and hz0 = 0 | C3 | |
| 8, 8 | all pins and DEEP = 0; all DEEP = 0 and hz = 0 | C2, C3 | |
| 7 | all pins and DEEP = 1 | C2 | |
| 13 | every batching scalar 0 | C1, C4, C5 | all coefficient rows are zero |

For the multi-coincidence rows (kappa_0 >= 3) the value of kappa_0 is recorded, not derived.

### 4.3 What stayed at kappa_0 = 0

Fold challenges: each x_f = 0, each x_f = 1, all 0, all 1, alternating, level-wise, equal pairs, all
equal, all in GF(4) or GF(256). DEEP points: all equal; equal within each fold (all folds, and one fold
at a time); a duplicated point in each fold; all in GF(4), GF(16), ..., GF(2^64); all 0; all 1; at opened
or unopened level-0 positions (fold 3), at opened or unopened level-1 positions (fold 6); all in the
evaluation domain; equal across folds; squares and 2^k-th powers of each other and of the header pins,
except C3. Level-1 pins: equal, 0, 1, at an opened position, equal to fold-3 DEEP points, equal to the
header pins. Batching scalars: all 1; all equal; each single family zero except C1 and C4, including
sw = 0, every fg_f = 0 for f != 5, every dg family, all dg, all qg, all lg.

Consequence for a Schwartz-Zippel proof. A minor certifying (K0) vanishes on C1..C4, for every position
set. In the lab nothing else made it vanish. The excluded hypersurfaces are
hg_0 hg_1 (hz_0 + hz_1)(hz_0 hz_1 + 1) fg_5 prod_{s<6,t<2} (dz0.s + hz_t^2) = 0, a polynomial of total degree
2 + 1 + 2 + 1 + 24 = 30. Counting the 17 events one by one (2 for C1, 2 for C2, 12 for C3, each of
probability 2^-128 over the scalar or point named first, and 1 for C4) gives at most 17 / 2^128.

---------------------------------------------------------------------------------------------------
## 5. Per-fold triangular ranks

Triangular inequality (PROVED). Let the folds be cut into consecutive blocks B_1 < B_2 < ... and let
f_i be the largest fold of B_i. Rows of folds > f_i vanish on W_{f_i}. Then
rank(coef mod nc) >= sum_i rank(rows of B_i on W_{f_i}). Proof: choose in each block a subspace of that
dimension on which restriction to W_{f_i} is injective; in a relation mod nc, look at the first block
with a nonzero component and restrict to its W_{f_i}.

Measured, all 341 runs with unspecialised challenges (every position set of E1, E2, E5, E6, E7):

| f | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| tri_f (fold f alone on W_f) | 0 | 2 | 2 | 2 | 2 | 2 | 2 |
| cum_f (folds <= f on W_f) | 0 | 2 | 5 | 7 | 9 | 11 | 13 |

* Single folds give 12, as `tri.log` found on one seed. tri_0 = 0 is forced (3.3).
* **Blocks {0,1,2}, {3}, {4}, {5}, {6} give 5 + 2 + 2 + 2 + 2 = 13.** So fold 0's one dimension is
  visible triangularly on W_2 (not on W_1, where folds 0, 1 together have rank 2).
  A proof of (K0) could therefore be split into: (a) the six rows of folds 0, 1, 2 have rank 5 on
  W_2; (b) tri_f = 2 for f = 3, 4, 5, 6. Statement (a) involves only the header pins, the opened level-0
  rows and the DEEP rows of folds 0..2, restricted to the kernel of the 8-lane fold.
* rank of nc on the kernel of m -> m_{f+1}, f = 0..6: 304, 464, 549, 596, 757, 823, 861 (seed 1, random positions).

Special challenges change the pattern without changing kappa_0: x_f = 0 gives tri_f = 1;
fg_{f-1} = 0 gives tri_f = 0 for f <= 5; sw = 0 gives tri_4 = 0. In those runs the single-fold sum is 11
or less while rank(coef mod nc) is still 13. So (b) needs x_f != 0 and fg_{f-1} != 0 (and sw != 0 for
f = 4), which are again single-challenge events.

---------------------------------------------------------------------------------------------------
## 6. (K_x) for unopened rows

Per probe row x the logs give d_nc = rank(lanes of x mod nc), the rank of the coefficient rows mod
nc + lanes of x, and d_T0 = rank(lanes of x mod T_0). (K_x) is "the second number is 13".
Probes: random rows, an octet-mate of an opened level-0 position, level-1 rows 0 and 1, the level-1 row
containing an opened level-0 position, and rows next to each adversarial structure.

Recovery data size, all experiments together:

| level | d_nc = d_T0 | probes | coefficient rank changed by adding the lanes |
|---|---|---|---|
| 0 | 16 | 2,276 | 0 |
| 0 | 15 | 270 | 0 |
| 0 | 14 | 1 | 0 |
| 0 | 11 | 6 | 0 |
| 1 | 7 | 3,549 | 0 |
| 1 | 6, 5, 4, 3, 2, 1 | 42, 6, 54, 9, 5, 13 | 0 |
| 1 | 0 | 140 | 0 |

* (K_x) held for every probe in every run with kappa_0 = 0. In the 40 runs with kappa_0 > 0 the
  coefficient rank mod nc + lanes equals the coefficient rank mod nc, so adding a row never cost a
  further unit. d_nc = d_T0 for all 6,371 probes: the coefficient rows never absorb a lane.
* The level-0 values 14 and 11 occur only with a DEEP point placed on the probe row's own point
  (fold-3 DEEP point at position 778 with probe 778; all DEEP points 0 with probe row 0). That is the
  event excluded by the hypothesis of Lemma 4.1, not a counterexample to it.
* Control (E10): at data size 3,072 all 9 level-1 probes have coefficient rank 12 mod nc + lanes and
  d_T0 = 6 with d_nc = 7, and tri_4 = 0; at 3,200 everything is as at 30,100. This reproduces the
  small-data failure of (K_x) recorded in row-condition.md section 7, so the probe measurement can fail.

---------------------------------------------------------------------------------------------------
## 7. Specialisations, for a Schwartz-Zippel proof

What is safe. The nc rows do not depend on any batching scalar. So for fixed positions, points and fold
challenges, rank(coef mod nc) is lower semicontinuous in the batching scalars: 13 at one value of
(hg, fg, dg, sw, lg, qg) gives 13 at all values outside the zero set of one explicit 13-row minor.
For the fold challenges and the points this is false in general: rank(nc) can drop at a special value,
and then 13 at the special value says nothing about the generic value.

Measured (E9), for each of the 64 adversarial position families at the challenge values of its E2 run:

| specialisation | rank(nc) versus unspecialised | kappa_0 | tri |
|---|---|---|---|
| all x_f = 1, every batching scalar 1 | equal in 64 of 64 (values 1,076 to 1,113) | 0 in 64 | 0222222 |
| same, 15 random position sets | 1,113 | 0 in 15 | 0222222 |
| x_0 = 1, x_1..x_6 = 0, every batching scalar 1, 15 random position sets | 1,113 | 0 in 15 | 0111111 |
| all DEEP points 0 | lower by 62 to 69 | 0 in 64 | 0222222, but cum_2 = 4 |

* At x_f = 1 folding is restriction to the odd entries, and rank(nc) did not move. If "rank(nc) is the
  same at Boolean fold challenges" were proved for all positions, the point (x = 1, scalars = 1, points
  generic) would be a legitimate place to exhibit the minor. It is only measured here. The dependent row
  at that point is c0_6 (pattern asc = 11111111111101), as 3.1 predicts since x_6 (x_6 + 1) = 0.
* Across E3 the rank of nc was 1,113 for every Boolean, repeated or subfield fold-challenge pattern tried
  (28 runs).
* DEEP points at 0 keep kappa_0 = 0 in all 64 families but are not a certificate (rank(nc) drops), and
  the 5 + 2 + 2 + 2 + 2 block certificate fails there (cum_2 = 4).

---------------------------------------------------------------------------------------------------
## 8. Limits

* Finite evidence. 329 position sets out of C(2^17,37) C(2^16,28). No statement for all position sets
  is established by this lab except the ones marked PROVED in section 3, which are upper bounds on the
  rank or necessary conditions, not (K0).
* The adversarial families are the ones I could name (section 2). No search over position sets was run.
* One profile, one data size (plus the two-run control). Other policies were not modelled.
* Model, not the Rust (1.1).
* C5 is explained, not proved. The values kappa_0 >= 3 in multi-coincidence runs are not derived.
* The degree count in 4.3 covers only the excluded hypersurfaces C1..C4. It is not a degree bound for a
  (K0) minor; no such minor is exhibited here.
* The header pin points are hashes of (root, seed), not transcript challenges. C2 and C3 concern them;
  treating them as uniform is the ROM assumption already made in D_int.

---------------------------------------------------------------------------------------------------
## 9. Files

All under `/tmp/claude-0/s/819529963963/scratchpad/k0/lab/`:
`k0lab.c` (E1..E5), `k0lab_b.c` (E6..E10: adds `-bruteU`, the relation check, the `/name` override and
the C1..C5 line), `gen.py`, `gen2.py`, `gen3.py`, `jobs.txt`, `jobs2.txt`, `jobs3.txt`, `runjob.sh`,
`runjob2.sh`, `summ.py`, `summary.tsv`, `summary_all.txt`, `kappa_positive.txt`, `cond_all.txt`,
`negative_control.log`, `README.txt`, `logs/<experiment>/<tag>.log`, `logs/<experiment>.log`, `test/`.
The C1..C5 line and the H_6 form of the relation check were added to `k0lab_b.c` after E6..E10 ran; they
change no rank computation.

Reproduce one run: `./k0lab_b -seed 1001 -full`; a failing one: `./k0lab_b -seed 8001 -ov hz1=/hz0 -full`;
brute force: `./k0lab_b -seed 1001 -bruteU -full`. Build: `gcc -O3 -march=native` (AVX-512, VPCLMULQDQ).
A run takes about 9 s on S and about 3 minutes by brute force on U.
