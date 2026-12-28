# rc-exact: the prover-side rank check, exact form: specification, correctness, implementation, cost

Line note of the round "design and prove the prover-side rank check". Scope of this line: an algorithm
that decides the rank condition (CV) of `clearview.md` section 3.1 for ONE finished transcript from its
public data, its proof of correctness, a Rust implementation on a scratch copy of the replay harness,
measurements. Not in scope (other lines): the zero-knowledge theorem for a prover that restarts, the
Lean development, the integration into `crates/hinoki/src`.

Everything ran on scratch copies under `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/`. Nothing under
`crates/*/src` or `formal/` was modified; nothing was committed. The crate has `PAD_WORDS = 2048` and
the stock mixer; "stock-3072" and "rule P_80" below are scratch builds (the harness's `build.rs` rewrites
the constant and, for the rule, the one candidate-list line of `Layout::visit`, as `rule_p80.diff` does).

Status words. PROVED: complete proof written in this note (paper; nothing here is machine-checked).
INHERITED: statement of an earlier note used as it stands. MEASURED / RUN: exact computation over
GF(2^128) on the listed instances; evidence for those instances only. ESTIMATE: arithmetic from counted
operations, not a measurement. OPEN: neither proved nor measured.

---------------------------------------------------------------------------------------------------
## 0. Verdict

Negative part first.

1. **A dense exact check is not affordable for the hardware wallet, and with the stock mixer I found no
   way around a dense elimination.** At N = 2^13 (key-switch authorization) the exact check is one
   elimination of 1,333 x 3,072 (stock-3072) or 1,325 x 2,048 (repository) field elements: 42 to 64 MB
   stored (18 to 39 MB for the rank form R) and 1.0e9 to 1.9e9 field products, 1.6 to 3.4 s of one host
   core, against
   0.02 s of CPU for the whole BEEP opening and 0.36 s of CPU for the whole proof of that circuit
   (inherited figure). The device prover is documented as running in "a few megabytes".
2. **What the wallet can afford exists only under rule P_80, and it is a sufficient check, not an exact
   one**: section 5, 432 to 488 pad columns, 0.75 to 0.95 MB of pivot storage, 2.9e7 to 3.6e7 field products
   (0.10 to 0.12 s of one loaded host core). Passing it implies (CV) for that transcript (PROVED,
   Corollary S-rank); it rejects some transcripts for which (CV) holds (special position sets; an
   unlucky column subset). Its false-reject rate is MEASURED only (0 in 430 honest transcripts).
   It was not run on a device or an emulator; the device figures are ESTIMATES from operation counts.
3. **For the seven large circuits the exact check costs 1.5 to 6.6 s of one host core and 38 to 90 MB**
   (section 7): 3.5 to 8 times the CPU of the BEEP opening it checks, and roughly a quarter to
   four fifths of the CPU of the whole proof (inherited proving figures, different runs: indicative).
4. No statement here is machine-checked. The correctness proofs are linear algebra over a field plus the
   row model; the row model is validated against the harness functionals entry by entry and through
   them against real proofs, not against a second independent derivation from the paper.
5. All timings were taken on a 4-core machine shared with other jobs (load average 11 to 18 throughout).
   Wall times are unreliable; I report process CPU time and operation counts.

Positive part.

* **Algorithm E decides (CV) exactly, for every transcript, with no probabilistic step and no inherited
  lemma** (Theorem E): left kernel of the pad matrix, data part of every kernel basis vector, membership
  in F q. The data side (up to 114,581 columns) is never materialised: the data part of a combination of
  view rows is determined by its coefficients on 8 tensor generators, 2N field elements in all
  (Lemma T).
* It accepts every honest transcript run (section 6: counts per geometry and build), agrees with the
  harness's kernel test on every transcript where both were run, rejects every forced failing
  configuration run, with the leak dimension the reference reports, and ACCEPTS special position sets
  on which the pad rank drops by 25 to 27 but every extra pad-free combination is a data-free identity
  (where the plain rank test "rank = n - k*" rejects).
* Under rule P_80 the level-0 rows can be eliminated by interpolation on the private pads without
  storing anything (Theorem S, exact): the elimination shrinks from 1,333 x 3,072 to 405 x 2,144 at
  N = 2^13 (CPU 2.3 s -> 0.53 s, 64 MB -> 12.5 MB) and stays exact.

---------------------------------------------------------------------------------------------------
## 1. Objects and the row model

F = GF(2^128). N message words, P = `PAD_WORDS`, A = `data_words`, start = N - A, fb = `first_block` =
start rounded down to a multiple of 128; all pinned Policies have 128 final lanes, first fold 4, second
fold 3, so 7 folds. G: F^P -> F^N the pad map of the mixer list (pos, pad, scale), iota: F^A -> F^N.
Public datum omega: the layout, the mixer list (a function of the mixer seed), both position sets, every
field challenge. q in F^A the claim vector. V = V(omega, q): the n x N matrix of the opening's view, rows
in the order of the harness's `trace` (n = 1,344 / 1,438 / 1,954; the reconstructed lane of each opened
level-1 row is a row).

(CV)(omega, q):  V iota(ker q) inside V G(F^P).  Row form (b) of Lemma 5.1 of `clearview.md`: every
c in F^n with c V G = 0 has c V iota in F q.  (a) <=> (b) is finite-dimensional duality (W1 inside W2 iff
ann(W2) inside ann(W1); ann(V G F^P) = {c : c V G = 0}; ann(V iota ker q) = {c : c V iota in (ker q)^perp
= F q}); (a) => (b) is also in Lean (`ClearView.CV.row_form`), (b) => (a) is paper only. I use (b).

**Row model (R).** Let x_0..x_6 be the fold challenges in transcript order and E_0 = (1),
E_{k+1} = ((1 + x_k) E_k , x_k E_k) in F^(2^(k+1)) (the coefficients of `interpolate(lo, hi, x)`; `bind_low`
folds neighbouring pairs, so word i of the message after k folds is sum_t E_k[t] m[i 2^k + t]).
Every view row r has a level k_r in {0..7} and a vector u_r in F^(N / 2^k_r) with

    w_r[i 2^k + t] = u_r[i] E_k[t]            (w_r = the row of V as a functional on F^N).

| rows | count (2^13 / 2^16 / 2^17) | k | u |
|---|---|---|---|
| header binding values | 2 | 0 | `interleaved_evaluation_weights(z)`, dense |
| DEEP values of fold f, point z, half h | 70 / 76 / 80 | f | u[2i + h] = b_z[i], other parity 0 |
| fold coefficients of fold f | 14 | f | "0": u[2i] = W_f[2i]; "1": u[2i] = u[2i+1] = W_f[2i] + W_f[2i+1]; W_f = running weights before fold f (the only rows that depend on q) |
| level-1 pin claims | 2 | 4 | `basis.at(z)`, dense |
| final words | 64 / 512 / 1,024 | 7 | unit vector e_j |
| opened row, level 0, position p, lane l | 928 / 608 / 608 | 0 | u[16 i + l] = X_i(omega_p), other lanes 0 |
| opened row, level 1, position p, lane l | 264 / 224 / 224 | 4 | u[8 i + l] = X_i(omega_p) |

X_i = the novel-basis polynomial of index i (`NovelBasis::at`), omega_p = `F::from_bits(p)`.
Source: `prove_or_verify` (`beep/mod.rs` l.769-1005) through the harness's verifier replay `trace` and its
`specs` / `functional` (rounds 1-4). Status of (R): INHERITED row model, re-validated here (section 6.1):
my `Model` reproduces the harness functionals entry by entry, and the harness asserts on every real
proof that its functionals reproduce every disclosed field element.

Pad matrix: B := V G, B[r][j] = w_r[j] + sum over mixed pos with pad(pos) = j of scale(pos) w_r[pos].
Words in [P, fb) are neither pads nor mixed nor data.

**Zero rows.** A final word j with P <= 128 j < fb has support inside [P, fb): its row of V G and its
row of V iota are both zero. Z := (fb - P)/128 of them. For such a row e_r is in the left kernel with
data part 0, and the left kernel of B is span(e_r : r zero) (+) (left kernel of the other rows). Removing
them is exact; no lemma is used.

---------------------------------------------------------------------------------------------------
## 2. Algorithm E (exact) and Theorem E

**Lemma T (the data side without its matrix; PROVED).** For c in F^n put U_k(c) := sum over rows r with
k_r = k of c_r u_r, a vector of F^(N/2^k). Then

    c V = sum_{k=0}^{7} U_k(c) (x) E_k ,     i.e.  (c V)[w] = sum_k U_k(c)[w >> k] E_k[w mod 2^k].

Proof: bilinearity of (R). QED. So a combination of view rows is stored as 8 vectors, N + N/2 + ... < 2N
field elements; its data part (c V iota)[i] = (c V)[start + i] costs at most 8 products per data word, its
pad part (c V G)[j] the same per pad and per mixed word. No n x A matrix is formed.

**Algorithm E.** Input: omega, q.
1. Build the rows of B, skipping the Z zero rows (n' := n - Z rows, P columns).
2. Gaussian elimination of B over F with every row operation recorded (forward echelon form; pivot rows
   normalised; multipliers kept). Output: rank rho and, for each of the n' - rho rows that reduced to
   zero, the vector c in F^n' with c B = 0 that the recorded operations give (coefficient 1 on that row,
   the other coefficients on pivot rows).
3. For each such c: form U_0(c)..U_7(c), expand the data part d = c V iota in F^A, and test d in F q
   (if q = 0: d = 0; else lambda := d[i0]/q[i0] at the first i0 with q[i0] != 0 and d = lambda q).
4. Accept iff every test passes.

**Theorem E (PROVED).** For every datum omega (every mixer list, every pair of position sets, every value
of every challenge) and every q: Algorithm E accepts <=> (CV)(omega, q). There is no probabilistic step.

Proof. K := {c in F^n : c B = 0}. By the remark on zero rows K = span(e_r, r zero) (+) K', K' the left
kernel of the n' remaining rows, and the unit vectors have data part 0. The vectors of step 2 lie in K'
(each is the record of row operations that produce the zero row), there are n' - rho of them, and they
are independent (each has coefficient 1 on its own row and coefficient 0 on the rows of the others,
which are not pivot rows); dim K' = n' - rho; so they are a basis of K'. The map c -> c V iota is linear
and F q is a subspace, so "c V iota in F q for all c in K" <=> "for a basis of K'". By Lemma T step 3
computes c V iota. So E accepts <=> the row form (b) <=> (CV). QED

What the theorem assumes: (R) (the matrix handled is the matrix of the view), exact field arithmetic.
What it does not use: Theorem F, Lemma 5.1 of the rank notes, Proposition C, W51, any statement about
generic position, the structural identities (L1), (D6), (Z), the claim relation, or q != 0.
In particular special low / aliased position sets need no special treatment: their extra message-space
identities appear as extra kernel vectors whose data part is computed to be 0 (section 6.3 shows two).

Also reported by the implementation: the leak dimension dim(span{c V iota : c in K} + F q) - dim(F q)
(Proposition 7.1 of `clearview.md`: the number of further linear functionals of the data the view
reveals), computed when the check rejects.

---------------------------------------------------------------------------------------------------
## 3. Rank forms: Theorem R (sufficient, deterministic) and Theorem R' (one-sided error 2^-128)

Why: Algorithm E needs the recorded row operations (about rho^2/2 more field elements) and all P columns.
The forms below need neither in the generic case.

**Known kernel vectors (PROVED, for every omega and q).** Let fbasis = `equality_table` of the three
level-1 fold challenges, x = x_6 the last fold challenge, g := gamma[0] of the batching after the last
fold.
* (L1_p), one per opened level-1 position p: sum_l fbasis[l] row(p, l) - sum_j X_j(omega_p) final_j = 0
  as a functional on all of F^N. (row(p, l) = sum_i X_i(omega_p) m1[8i + l] and final_j = sum_l fbasis[l]
  m1[8j + l], m1 the level-1 message; both sides are sum_{i,l} X_i(omega_p) fbasis[l] m1[8i+l].) This is the
  relation `Transcript::final_rows` uses to omit one lane, `omitted` = the first l with fbasis[l] != 0.
* (D6_z), one per DEEP point z of the last fold: (1 + x) e_0(z) + x e_1(z) - sum_j b_z[j] final_j = 0 on
  F^N (e_h(z) = sum_j b_z[j] m6[2j + h], final_j = (1 + x) m6[2j] + x m6[2j+1]).
* (c0), the verifier's final equation. Invariant of `prove_or_verify` for an honest prover with ANY
  committed m in F^N and target t := <ext(q), m>: claim = <weights, message> (initially gamma[0] t +
  sum gamma_i <B(z_i), m>; a fold replaces claim by h(x) = p0 + x (claim + (x + 1) p1) where h(X) =
  <fold_X weights, fold_X message>, p0 = h(0), p1 its leading coefficient and h(0) + h(1) = claim; a
  batching multiplies by gamma[0] and adds gamma_i times a DEEP value, a pin value or a folded opened
  row, each of which is the corresponding added weight vector applied to the current message). The final
  check <weights, final> = claim is therefore an identity in m: writing claim = lambda t + Lambda(view
  values) with lambda = the product of all leading batching scalars and all fold challenges,
  c0 := (final weights on the final-word rows) - Lambda satisfies c0 V = lambda ext(q) on F^N. Hence
  c0 V G = 0 (the defining property of `extend_weights`) and c0 V iota = lambda q. The coefficient of c0
  on the constant-coefficient row p0 of the last fold is g, and c0 has coefficient 0 on every opened
  level-1 row (the last level batches no rows).

**Leading rows.** Lead := {the omitted lane of each opened level-1 row} u {for each DEEP point of the
last fold, the half-1 row if x != 0, else the half-0 row} u {the row p0 of the last fold}:
k_gen := q1 + d6 + 1 rows (39 at 2^13, 34 at 2^16 / 2^17).

**Theorem R (PROVED).** Let g != 0. If the rows of B outside the zero rows and outside Lead are linearly
independent, then (CV)(omega, q) holds.

Proof. Each known vector has a nonzero coefficient on its own leading row (fbasis[omitted]; x or 1 + x;
g). Restricted to Lead the known vectors are triangular in the order c0, (D6), (L1): the row p0 occurs
in c0 only; a last-fold DEEP row of z occurs in (D6_z) and c0 only; an opened level-1 row of p occurs in
(L1_p) only. So they are independent, and every c in K' is, modulo their span, a vector vanishing on
Lead, i.e. an element of the left kernel of the rows outside Lead, which is 0 by hypothesis. So K' is
the span of the known vectors, whose data parts are 0, 0 and lambda q. Row form (b). QED

Theorem R is sufficient only. It rejects when (CV) holds but a further message-space identity exists:
the special position sets (L4 of `clearview.md`: probability 2^-11.1 / 2^-20.9 / 2^-22.9 per transcript
at N = 2^13 / 2^16 / 2^17, inherited figures), and every transcript at 2,048 pads with N = 2^13
(section 6.4). g = 0 has probability 2^-128.

**Algorithm R'** = the rank form with one extra column: d uniform in ker q, drawn by the checker
independently of the transcript; the extra entry of row r is V_r iota d (one pass of the prover's field
computation on the message iota(d)). Eliminate the rows outside zero rows and Lead with the extra
column carried along. Accept iff g != 0 and every row that reduces to zero on the pads has extra entry
zero.

**Theorem R' (PROVED).** (CV) and g != 0 => R' accepts. If (CV) fails, R' accepts with probability at
most 2^-128 over d. Proof. The residual of a dependent row is <c V iota, d> for the kernel vector c of
that row; these c are a basis of K0 := left kernel of the rows outside Lead, and K' = span(known) (+) K0.
If (CV) holds, c V iota in F q and <q, d> = 0. If (CV) fails, some basis vector c of K0 has c V iota not
in F q (the known vectors have data part in F q), i.e. a nonzero functional on ker q, which vanishes at a
uniform d of ker q with probability exactly 2^-128. QED

---------------------------------------------------------------------------------------------------
## 4. Theorem S: the private reserve makes the level-0 rows free (exact)

h := number of opened level-0 rows (58 at 2^13, 38 at 2^16 / 2^17). Head words H := [0, 16 h).
Precondition (S0), a property of the public datum that the algorithm tests: 16 h <= P and no mixed word
selects a pad below 16 h. Under rule P_80 it always holds (no selected pad is below 1,280; 16 h = 928 /
608). Under the stock rule it fails for every honest mixer.

**Lemma S1 (PROVED).** Under (S0): for j in H the column j of B is the column j of V (the column of G is
e_j alone); the opened level-0 rows restricted to the columns H are E_h (x) I_16 with
E_h = (X_i(omega_p))_{p opened, i < h}; E_h is invertible for every position set.
Proof. X_i has degree exactly i (`NovelBasis`: X_i is the product of the normalised subspace polynomials
S_b over the set bits b of i, deg S_b = 2^b), so X_0..X_{h-1} is a basis of the polynomials of degree
< h; the points omega_p are h distinct field elements; a nonzero polynomial of degree < h has fewer than
h roots. QED

**Theorem S (PROVED).** Under (S0) let R := E_h^{-1} E_tail (E_tail = the columns i >= h of the level-0
evaluation matrix), and for a row r that is not an opened level-0 row let

    w'_r[16 i + l] := w_r[16 i + l] + sum_{i' < h} w_r[16 i' + l] R[i'][i]     (i >= h),    w'_r := 0 on H,

and S_r := (w'_r G) restricted to the pad columns [16 h, P). Then c_rest -> (c_rest, c_0) with
c_0 := (c_rest B[rest, H]) (E_h^{-1} (x) I_16) is a bijection from the left kernel of S onto the left
kernel K' of B (zero rows removed), and rank(B) = 16 h + rank(S).
Proof. Block elimination of the invertible block B[level-0, H]: w'_r = w_r minus the combination of the
level-0 rows of each lane that agrees with w_r on the head words of the lane (the "interpolant", whose
coefficient vector on lane l is head_l E_h^{-1} and whose tail is head_l R). QED

**Algorithm S** (exact): test (S0); compute R restricted to the tail indices that carry pad or mixed
words; build the rows S_r of the n' - 16 h other rows; run steps 2-4 of Algorithm E on S, lifting each
kernel vector with c_0 before the data-part test. By Theorem S and Theorem E: accepts <=> (CV).

**Corollary S-rank (PROVED; the device form).** Under (S0) and g != 0: if for SOME set C of pad columns
in [16 h, P) the rows S_r, r outside zero rows, level-0 rows and Lead, are linearly independent on C,
then (CV) holds. Proof. Independent on C => independent; Lead contains no level-0 row, so by the bijection
the left kernel of the rows of B outside Lead is 0; Theorem R. QED
The choice of C affects only how often the test fails, never what passing means.

---------------------------------------------------------------------------------------------------
## 5. The device form (rule P_80 only): choice of the column set

Corollary S-rank leaves C free. Implemented choice "s:b": the private pad words of every s-th level-0
word index above h (all 16 lanes of it, so 16 pads per chosen index) and b pads of every selectable
128-pad block, evenly spaced over the block's lanes. Rows to make independent at N = 2^13: 366
(= 1,344 - 11 zero - 928 level-0 - 39 leading). Streaming reduced-row-echelon elimination, one row at a
time, rows generated from the model, nothing but the pivot rows stored.

MEASURED (N = 2^13, rule P_80, real proofs of the crate, D and q random):

| C | columns | accepted | pivot storage | field products (interp + lazy + full) | CPU, one loaded host core |
|---|---|---|---|---|---|
| 4:22 | 404 | 0 / 30 (rank 349 to 351 of 366) | 0.65 MB | 4.5e6 + 1.8e7 + 2.3e6 | 0.09 s |
| 4:24 | 432 | 430 / 430 | 0.75 MB | 4.9e6 + 2.1e7 + 2.5e6 = 2.9e7 | 0.10 s |
| 4:26 | 460 | 30 / 30 | 0.85 MB | | 0.11 s |
| 4:28 | 488 | 430 / 430 | 0.95 MB | 5.8e6 + 2.7e7 + 3.1e6 = 3.6e7 | 0.11 to 0.12 s |
| 8:28, 8:32 | 440 / 496 | 30 / 30 | 0.77 / 0.98 MB | | 0.11 / 0.12 s |
| 2:28 | 568 | 30 / 30 | 1.29 MB | | 0.14 s |
| 1:32 | 800 | 30 / 30 | 2.54 MB | 7.5e6 + 5.9e7 + 6.0e6 | 0.20 s |
| 16:48 (1 proof) | 704 | 0 / 1 (rank 365) | | | |
| private only + 4, 8, 16 per block (earlier layout, 2 proofs) | 408 / 464 / 576 | 0 (rank 122 / 178 / 287) | | | |

Reading: the rank needed is 366 and comes almost entirely from the selectable blocks; the
leftover private columns contribute little (they see only DEEP, coefficient, binding rows through the
level-0 tensor structure), but too few of them loses rank too (16:48 fails where 8:40 passes). 4:22
(404 columns for 366 rows) fails on every proof with rank 349 to 351, 4:24 (432 columns) passes on
every proof: column count alone does not decide, the threshold is sharp, and I have no proof of where
it lies or of why. The acceptance of 4:24 / 4:28 on honest transcripts is MEASURED (430 of 430), not
proved; a false reject costs a restart or a fall-back to Algorithm S, never soundness of the check.

Not measured: the total working memory of this form. The figure above is the pivot storage. My
implementation additionally holds the whole tensor model (the dense binding / coefficient vectors,
N field elements each, 0.13 MB each at 2^13) and the mixer list; a device implementation would have to
regenerate these in a streaming way. ESTIMATE only: nothing in the algorithm needs more than the pivot
rows, one row under reduction, R restricted to the needed columns (h x |tail indices used|) and the
vectors the prover already holds. Device time is OPEN: 3.6e7 products of GF(2^128) on a core without
carry-less multiply were not timed.

Large circuits: the device form was not run at N = 2^16 / 2^17 (not a device workload). Algorithm S
there: Schur complement 584 x 2,464 (30,916) and 1,242 x 2,464 (114,581).

---------------------------------------------------------------------------------------------------
## 6. Runs

Code: `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/h/src/rc.rs` (1,767 lines, a module of a scratch
copy of the replay harness `formal/experiments/rank/`). Builds: `t2048` (repository constants),
`t3072` (`PAD_WORDS = 3072`, stock rule), `tp80` / `tdp80b` (`PAD_WORDS = 3072`, candidate list
`(1280..PAD_WORDS)`). Policies: `Policy::new(13,[4,7],13,3,3692,Some([12,11]))` and
`Policy::new(15,[6,8],18,3,data,Some([14,10]))`; with data = 30,916 / 34,525 / 51,931 / 62,280 the
message has N = 2^16, with 69,332 / 100,656 / 114,581 N = 2^17.
"Real proof" = the crate's `commit`, `bind`, `prove`, `verify` on a random data vector D and a random
claim vector q, then the harness's verifier replay; these are not the nine circuits' actual witnesses
(the check depends on D not at all and on q only through the 14 coefficient rows and the final test).

### 6.1 Validation of the model (RUN)

* `validate`: every entry of every row of my tensor model against the harness `functional` (full
  functional on F^N, all N columns) and `restrict` (pad matrix): 0 mismatches in 27,525,120 (2048, 2^13,
  2 proofs), 30,277,632 (3072 stock, 2^13), 30,277,632 (P_80, 2^13), 97,185,792 / 98,658,304 /
  98,658,304 (2^16, 30,916, 1 proof per build), 260,116,480 / 262,117,376 / 262,117,376 (2^17, 114,581).
* The harness asserts on every proof that its functionals applied to the committed message reproduce
  every field element the verifier reads (`disclose`); no assertion failed in any run.
* My carry-less-multiply kernels (lazy accumulation, one reduction per entry) are compared with the
  crate's field multiplication on 2,000 random cases at every start; RESERVE-EXACT is asserted equal to
  EXACT (accept, rank, kernel dimension) whenever both run.

### 6.2 Honest transcripts (RUN; exact check E on every one)

| build | data words (N) | proofs | E accepts | pad rank | kernel (generic k*) | leak dim | harness kernel test agrees |
|---|---|---|---|---|---|---|---|
| 2048 stock | 3,692 (2^13) | 30 | 30 | 1,274 | 51 (39) | 0 | 6 / 6 |
| 2048 stock | 30,916 (2^16) | 30 | 30 | 1,150 | 34 (34) | 0 | 2 / 2 |
| 2048 stock | 114,581 (2^17) | 30 | 30 | 1,808 | 34 | 0 | 1 / 1 |
| 2048 stock | 62,280 / 69,332 | 8 / 8 | all | 1,395 / 1,454 | 34 | 0 | 1 / 1 (62,280) |
| 2048 stock | 34,525 / 51,931 / 100,656 | 4 each | all | 1,178 / 1,314 / 1,699 | 34 | 0 | - |
| 3072 stock | 3,692 | 30 | 30 | 1,294 | 39 (39) | 0 | 6 / 6 |
| 3072 stock | 30,916 | 30 | 30 | 1,158 | 34 | 0 | 2 / 2 |
| 3072 stock | 114,581 | 30 | 30 | 1,816 | 34 | 0 | 1 / 1 |
| 3072 stock | 62,280 / 69,332 | 8 / 8 | all | 1,403 / 1,462 | 34 | 0 | 1 / 1 (62,280) |
| 3072 stock | 34,525 / 51,931 / 100,656 | 4 each | all | 1,186 / 1,322 / 1,707 | 34 | 0 | - |
| P_80 | 3,692 | 30 (+30 in the reserve run) | all | 1,294 | 39 | 0 | 6 / 6 |
| P_80 | 30,916 | 30 | 30 | 1,158 | 34 | 0 | 2 / 2 |
| P_80 | 114,581 | 30 | 30 | 1,816 | 34 | 0 | 1 / 1 |
| P_80 | 62,280 / 69,332 | 8 / 8 | all | 1,403 / 1,462 | 34 | 0 | 1 / 1 (62,280) |
| P_80 | 34,525 / 51,931 / 100,656 | 4 each | all | 1,186 / 1,322 / 1,707 | 34 | 0 | - |

Total: 378 honest transcripts through Algorithm E, 0 rejected; the pad rank and kernel dimension are
constant within every (build, size). Harness reference = full dense pad matrix, echelon, and the data
part of the kernel on 4 random directions of ker q (a different code path: per-row functionals of
N entries, the crate's field arithmetic); 27 comparisons, 27 agree. Also: P_80, 2^13, Algorithm S on
430 proofs (30 with E alongside): all accept, Schur rank 366, kernel 39.
Rank form R and randomised form R': 3072 stock and P_80 at 3,692 (30 each), all builds at 62,280 and
69,332 (8 each): all accept, no dependent row. 2048 at 3,692: R rejects 30 / 30 (12 dependent rows),
R' accepts 30 / 30 (12 dependent rows, all residuals zero).

Failure rate of honest transcripts: 0 of 378 (E), 0 of 430 (S), 0 of 430 (device form 4:24 and 4:28).
This bounds nothing below about 1 percent with confidence and says nothing about the 2^-11 special
position sets, which a random sample of this size does not contain; those are covered by 6.3 for the
exact forms and are expected rejections for R and the device form.

### 6.3 Forced configurations, row model (RUN; N = 2^13 unless stated; harness reference alongside)

"Row model": same V and G machinery, with the mixer list or the position sets replaced by a forced
one; challenges random. Leak dim = exact value from E; the reference sees at most its 4 directions.

| build | configuration | E | pad rank | kernel | leak dim (E / ref) | R | R' | S |
|---|---|---|---|---|---|---|---|---|
| 3072 | control, real mixer, random positions | accept | 1,294 | 39 | 0 / 0 | accept | accept | n/a |
| 3072 | `fewpads:3` | accept | 1,294 | 39 | 0 / 0 | accept | accept | |
| 3072 | `collide` (all mixed words on one pad set) | reject | 1,163 | 170 | 131 / >= 4 | reject | reject | |
| 3072 | SH: positions 0-32*32 / 32-64*32, one forced word `word:56:512:0` (q random; again q fixed) | reject | 1,266 | 67 | 1 / 1 | reject | reject (2 nonzero residuals) | |
| 3072 | same positions, real mixer (special position set, NO leak) | **accept** | 1,267 | 66 | 0 / 0 | reject (27 dependent) | accept (27 residuals zero) | |
| 3072 | CAP: `pi=below:512:1`, level-0 positions 0-32*32 | reject | 1,289 | 44 | 1 / 1 | reject | reject | |
| 3072, 30,916 | CAP same | reject | 1,153 | 39 (34) | 1 / 1 | reject | reject | |
| 3072, 30,916 | same positions, real mixer | **accept** | 1,154 | 38 | 0 / 0 | (reject expected) | | |
| P_80 | `blocks:7:8:1280` (7 selectable blocks, 8 pads each; twice) | reject | 1,290 | 43 | 4 / 4 | reject | reject | reject, Schur rank 362 |
| P_80 | `blocks:6:7:1280` (control of the same family) | accept | 1,294 | 39 | 0 / 0 | accept | accept | accept, 366 |
| P_80 | `blocks:8:19:1280` | reject | 1,292 | 41 | 2 / 2 | reject | reject | reject, 364 |
| P_80 | `blocks:8:20:1280` | reject | 1,293 | 40 | 1 / 1 | reject | reject | reject, 365 |
| P_80 | special positions 0-32*32 / 32-64*32, real mixer | **accept** | 1,269 | 64 | 0 / 0 | reject (25 dependent) | accept | accept, 341 |
| 2048 | `collide` | reject | 1,100 | 225 | 174 / >= 4 | | | |
| 2048 | CAP `below:512:1`, positions 0-32*32 | reject | 1,266 | 59 | 7 / >= 4 | | | |

Every forced leak is rejected by E (and by S where applicable), with the leak dimension the reference
reports where the reference can see it; every control is accepted. The three bold rows are the point of
the exact form: rank-deficient, (CV) true, accepted.

### 6.4 2,048 pads, stock mixer: first look (MEASUREMENT only)

* N = 2^13: pad rank 1,274 on 30 / 30, kernel 51 = 39 known + 12 further pad-free combinations, each with
  data part exactly 0 (E), leak 0. So at 2,048 pads the pad rank is 12 below the 3,072 value for every
  honest transcript, and (CV) still holds on every one of the 30. I did not derive the 12 identities;
  that they are 12 on every transcript suggests a structural cause (the view over-determines part of
  the folded message when fewer pad words exist), not chance. Consequence: "rank = n - k*" is the wrong
  test at 2,048 pads for this geometry; E / R' / leak dimension are the right ones.
* N = 2^16 and 2^17 (all 7 sizes, 30 / 30 / 8 / 8 / 4 / 4 / 4 proofs): kernel = 34 = known, leak 0.
* Leak-dimension distribution observed at 2,048 pads stock: {0: 88} over 88 honest transcripts. The
  sample cannot see events rarer than a few percent; the failure rates of the stock mixer at 2,048 pads
  remain those of the earlier notes (inherited), not re-measured here.

---------------------------------------------------------------------------------------------------
## 7. Cost (MEASURED on the scratch builds; x86-64 host with PCLMULQDQ, 4 cores, shared)

Process CPU seconds of the check, median; "1T" = `RAYON_NUM_THREADS=1` runs of 2 to 3 proofs taken when
the machine load was 3 to 6; "4T" = the 30-proof batteries (as the crate runs, 4 threads; my elimination
is single-threaded, only row generation shares the pool; load 3 to 18). BEEP = CPU of the crate's
commit + bind + prove of the same instance in the same process.

| build | data words | elimination size (rows x pads) | E CPU 1T | E CPU 4T | E stored matrix | E RSS increase | R CPU 1T | R stored | BEEP CPU |
|---|---|---|---|---|---|---|---|---|---|
| 2048 | 3,692 | 1,325 x 2,048 | 1.78 | 1.79 | 42.3 MB | 60 MB | 1.64 | 18.4 MB | 0.02 |
| 3072 | 3,692 | 1,333 x 3,072 | 2.72 | 3.44 | 64.4 MB | 82 MB | 2.99 | 38.9 MB | 0.02 |
| P_80 | 3,692 | 1,333 x 3,072 | 1.62 | 2.28 | 64.4 MB | 82 MB | 1.46 | 38.9 MB | 0.02 |
| P_80, Algorithm S | 3,692 | 405 x 2,144 | 0.51 (n = 400) | | 12.5 MB | | | | |
| 2048 | 30,916 | 1,184 x 2,048 | 1.59 | 1.87 | 38.3 MB | 55 MB | 2.02 | 18.4 MB | 0.43 |
| 3072 | 30,916 | 1,192 x 3,072 | 3.20 | 2.70 | 57.8 MB | 75 MB | 4.08 | 37.6 MB | 0.44 |
| P_80 | 30,916 | 1,192 x 3,072 | 1.79 | 1.88 | 57.8 MB | 75 MB | | | 0.39 |
| P_80, S | 30,916 | 584 x 2,464 | 0.96 | | 21.7 MB | | | | |
| 2048 | 114,581 | 1,842 x 2,048 | 3.33 | 3.36 | 59.4 MB | 100 MB | 3.28 | 18.4 MB | 0.84 |
| 3072 | 114,581 | 1,850 x 3,072 | 6.59 | 5.66 | 90.1 MB | 130 MB | 7.31 | 40.1 MB | 0.85 |
| P_80 | 114,581 | 1,850 x 3,072 | 5.09 | 5.67 | 90.1 MB | 130 MB | | | 0.81 |
| P_80, S | 114,581 | 1,242 x 2,464 | 4.13 | | 47.6 MB | | | | |

Other sizes (4T, E CPU / stored): 34,525: 1.62 / 39.2 (2048), 2.79 / 59.4 (3072), 1.92 (P_80);
51,931: 1.99 / 43.5, 3.21 / 65.6, 2.48; 62,280: 2.35 / 46.1, 3.44 / 70.0, 2.99;
69,332: 2.50 / 47.8, 3.73 / 72.8, 3.27; 100,656: 3.28 / 55.9, 5.22 / 84.3, 4.45.

Against the whole proof (INHERITED figures of `rp-impl.md`, other runs, other load; indicative only):
key-switch authorization 0.36 s CPU (0.22 s wall; device path 0.39 s, 13.7 MB process peak): E is 4.5
to 9.5 times the CPU of the whole proof and 3 to 6 times its peak memory; S (P_80) 1.4 times the CPU and
about the same memory; the device form 0.3 times the CPU and under 1 MB of pivot storage.
N = 2^16 (4 to 6.8 s CPU inherited): E 1.6 to 3.4 s. N = 2^17 (about 10 s CPU inherited): E 3.3 to 6.6 s.

Dominant cost: the elimination, more than 95 percent of the time in every run (rows 0.007 to 0.16 s,
kernel data parts 0.02 to 0.25 s). Counted: 1.0e9 to 1.9e9 lazy products at 2^13, 1.2e9 at 30,916 (P_80),
3.6e9 at 114,581; cost model rank^2 x (pad columns right of the pivots) / 2 for the pad block plus, for
E, the same order again for the recorded multipliers. Memory: pivot rows (rank x free columns) plus
multipliers (rank^2 / 2) for E; pivot rows only for R.

Why P_80 is cheaper than stock-3072 in E at the same size (1.62 against 2.72 s): the 1,280 private
columns are unit columns of G, so the level-0 rows are sparse on them and the compacted elimination
does less work; this is the effect Theorem S exploits fully.

---------------------------------------------------------------------------------------------------
## 8. Optimisations: what is exact, what was tried, what failed

| optimisation | exactness | status |
|---|---|---|
| drop zero-block final rows | exact (section 1) | implemented, in E |
| data side through 8 tensor accumulators (Lemma T) | exact | implemented; kernel data parts cost 1 to 4 percent of the check |
| rows eliminated as generated (streaming RREF, pivot rows only) | exact for R and R' (elimination order does not change the row space) | implemented (`Rref`); halves the memory of E (38.9 against 64.4 MB) but gives no kernel vectors, so alone it decides only "independent or not" |
| extra direction column instead of kernel vectors | one-sided, 2^-128 (Theorem R') | implemented |
| leading rows removed (k* known identities) | sound, not complete (Theorem R) | implemented |
| private reserve: level-0 rows by interpolation | exact under (S0) (Theorem S) | implemented; 2^13: x4.5 CPU, x5 memory; 2^17: x1.2 CPU, x1.9 memory (the level-0 rows are 608 of 1,850 there) |
| column subset after the reserve reduction | sound only (Corollary S-rank) | implemented; under 1 MB at 2^13 |
| lazy carry-less accumulation, 32-row batches, 128-column tiles | exact (same field operations, reduction postponed; XOR is associative) | implemented; 7 to 10 times faster than the first version using the crate's multiply per entry |
| final-lane block structure of the selectable pads (each mixed word hits one pad of one block) | - | NOT exploited beyond compaction: after the first fold-coefficient and DEEP rows the pad matrix is dense in every block; I found no exact block decomposition for the stock mixer |
| eliminating the level-1 opened rows the same way (they are a tensor Vandermonde on the level-1 message) | would need level-1 words that are pure pads | not available: every level-1 word below `first_block`/16 mixes 16 level-0 pads but no private level-1 reserve exists; not attempted |
| stock mixer, any reduction below a dense n' x P elimination | - | none found. (S0) fails for every stock mixer list (selected pads are spread over all of [0, P)) |

---------------------------------------------------------------------------------------------------
## 9. What is established, by status

PROVED in this note (paper): Lemma T; Theorem E (exact, all position sets, no inherited lemma beyond the
row model and the duality (b) => (a)); the three families of known kernel vectors; Theorem R; Theorem R';
Lemma S1; Theorem S; Corollary S-rank.
INHERITED: the row model (R) (harness rounds 1-4; re-validated entrywise against the harness, which is
validated against real proofs); Lemma 5.1 of `clearview.md` ((a) => (b) in Lean, (b) => (a) paper);
that (CV) for the transcript's datum is the right per-transcript condition (Theorem B / Proposition C
of `clearview.md`: the view law depends on D only through <q, D> when (CV) holds); the special-position
probabilities; the proving-time figures.
MEASURED: everything in sections 5, 6, 7.
NOT machine-checked: all of it. No Lean was written in this line.

## 10. Gaps

1. Not run on the device, an emulator, or a no-CLMUL build. The device form's time on the wallet and
   its true peak memory are open; only pivot storage and operation counts are measured.
2. No affordable check for the stock mixer (either pad count): the cheapest sound form measured is R at
   18 to 40 MB and 1.5 to 7 s of one host core.
3. The device form's acceptance on honest transcripts is empirical (430 / 430 at 4:24 and 4:28; 0 / 30
   at 4:22). No proof that a fixed column rule passes with any stated probability; the special position
   sets (2^-11.1 at 2^13) are rejected by it by design. What the wallet does on rejection (restart with
   fresh mask seed? fall back to S?) and what a restart does to zero knowledge is the other line's
   theorem, not established here.
4. Theorem E decides (CV) of the row model. The link "matrix of the model = view of the crate's prover"
   rests on the harness (entrywise agreement plus reproduction of every disclosed element of every
   real proof run), not on a formal derivation from `prove_or_verify`.
5. q and D were random; the nine circuits' real claim vectors (structured, possibly sparse) were not
   used. Theorem E covers every q; the measured acceptance does not transfer automatically to
   structured q (the 14 coefficient rows depend on q).
6. The check is a function in the scratch harness taking the verifier-replay trace. It is not
   integrated in the prover (no API in `crates/hinoki/src`, no restart loop), and it recomputes the
   challenges by replaying the verifier, which a real integration would take from the prover's
   transcript directly.
7. Timings on a shared machine under load; CPU seconds have 10 ms resolution and still vary by 30
   percent between runs of the same instance (cache contention). Inherited whole-proof times come from
   other runs.
8. The 12 extra identities at 2,048 pads, N = 2^13 are observed, not derived.
9. R' needs a coin independent of the transcript; if the prover derives it from the transcript the
   2^-128 bound is a heuristic (random-oracle style), not the stated theorem.
10. The reference comparison uses 4 random directions (the harness's own test): agreement on "leak /
   no leak" is exact up to 2^-128 per instance, agreement on the leak dimension only up to 4.

## 11. Files

* notes: `/tmp/claude-0/s/819529963963/scratchpad/notes/rc-exact.md`
* code: `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/h/src/rc.rs` (module), wiring in
  `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/h/src/experiment2.rs`, `.../h/src/experiment3.rs`,
  `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/h/build.rs` (env `HINOKI_X4_PAD_WORDS`, `HINOKI_RC_RULEP`)
* scripts: `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/battery.sh`, `forced_b.sh`, `more.sh`
* logs: `/tmp/claude-0/s/819529963963/scratchpad/rc/exact/logs/` : `real_<build>_<data>.log` (24 files),
  `reserve_p80_3692.log`, `reserve_p80_3692_400.log`, `reserve_p80_30916.log`, `reserve_p80_114581.log`,
  `forced_3072_a.log`, `forced_b.log`, `single_2p13.log`, `single_big.log`
* run: `t<build>/release/hinoki-rank-experiment mode=rc-real|rc-synth packed_log=.. rates=.. query_work=..
  second_fold_log=3 slacks=.. data_words=.. trials=.. seed=.. exact=1 rank=1 dir=1 ref=K validate=K
  reserve=1 subsets=s:b,...`
