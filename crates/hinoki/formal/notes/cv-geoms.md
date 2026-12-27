# cv-geoms: clear-view condition of the SALTED protocol on the executing prover, all geometries, 3,072 pads

Scope. Hinoki BEEP opening with the compact mask, as the crate runs it today (both Merkle trees
salted), with `PAD_WORDS` raised from 2,048 to 3,072 in a scratch copy. Question: assumption (A4),
"clear-view zero knowledge", at the level of the BEEP opening: can everything in the opening other than
Merkle digests and salts be simulated from the public claim alone? This note attacks it by exact linear
algebra on transcripts of the executing prover at the real pinned geometries.

Status words used below: MEASURED (exact computation over GF(2^128) on listed transcripts; evidence at
fixed challenges, not a proof), PROVED (complete argument given here), PROVED-MOD (proved modulo a named
hypothesis), OPEN.

Nothing under `/home/user/common` was modified. No commit, no push. All work is under
`C = /tmp/claude-0/s/819529963963/scratchpad/cv/geoms`.

## 0. Verdict in five lines

* No leak found. On every transcript examined at 3,072 pads (counts in 4.1) the kernel of the pad map
  sees the data only through the public claim; the exact kernel was classified on the slow-path
  transcripts and bounded to "structural identities + at most one direction" on the fast-path ones.
* The condition is NOT proved for the protocol. What is proved is conditional and per transcript
  (Theorem SZ): one exact rank measurement extends to all scales and all field challenges for the same
  pad selection and the same positions, with failure probability at most 2^-106.18. The remaining
  obstruction is a named combinatorial statement (O) about all pad selections and position sets.
* Margin: with synthetic extra opened level-0 rows the condition first fails exactly when the pad rank
  reaches 3,072 (counting bound), not earlier, in every family tried. Extra level-1 rows never break it.
* `Policy::new` checks `view_count() <= PAD_WORDS`. That is a counting check, conservative here
  (1,311 / 1,410 / 1,926 against 3,072), and it is the only check: nothing in the code ties the
  condition to the pad selection or to positions.
* Two-witness experiment on the real prover: for claim-equal data the view difference is in the pad
  span and an explicit pad adjustment makes every field element, challenge and position of the real
  proof identical; with unequal claims no adjustment exists.

All measurements are evidence at fixed challenges. They are not a proof of (A4).

## 1. Set-up

### 1.1 Code under test

* `C/crates/hinoki/src`: `git archive HEAD crates/hinoki/src` with the recorded diff `C/pad3072.diff` (copy of the earlier `scratchpad/r3k/run/pad3072.diff`)
  applied. `diff -r` against the repository shows one changed line:
  `pcs/beep/compact_mask.rs`: `pub(super) const PAD_WORDS: usize = 3072;` (repository: 2048).
* `C/rank`: the harness (copy of `formal/experiments/rank` with the earlier replay hooks; `build.rs`
  copies the crate's field, code, transcript, Merkle and BEEP sources verbatim from `HINOKI_SRC` and
  appends hooks). New in this round: `src/experiment6.rs` (modes `x6-run`), segment log in `trace`.
  Build: `cd C/rank && HINOKI_SRC=C/crates/hinoki/src HINOKI_X4_REPLAY=1 cargo build --release --offline`.
* Both trees salted, as in the repository (`commit_salted`); nothing unsalted in this note.

### 1.2 Geometries (arguments of `Policy::new`, all with `PAD_WORDS = 3072`)

Callers: `crates/orchard/src/circuit/halo2/recovery/key_switch/authorization.rs:55` (profile
"4-7~12-11") and `.../recovery/ironwood_join_split/proof/mod.rs:45` (profile "6-8~14-10");
`hinoki/src/proof/keygen.rs` builds the Policy from the shape.

| tag | N | data words A | rates | slacks | query_work | q0 x lanes | q1 x lanes | final words | DEEP points per fold | view_count | n |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ks13 | 2^13 | 3,692 | 4,7 | 12,11 | 13 | 58 x 16 | 33 x 8 | 64 | 5,5,5,5,5,5,5 | 1,311 | 1,344 |
| js2 | 2^16 | 30,916 | 6,8 | 14,10 | 18 | 38 x 16 | 28 x 8 | 512 | 6,6,6,5,5,5,5 | 1,410 | 1,438 |
| pay16 | 2^16 | 62,280 | 6,8 | 14,10 | 18 | 38 x 16 | 28 x 8 | 512 | 6,6,6,5,5,5,5 | 1,410 | 1,438 |
| k69 | 2^17 | 69,332 | 6,8 | 14,10 | 18 | 38 x 16 | 28 x 8 | 1,024 | 6,6,6,6,6,5,5 | 1,926 | 1,954 |
| ksv17 | 2^17 | 114,581 | 6,8 | 14,10 | 18 | 38 x 16 | 28 x 8 | 1,024 | 6,6,6,6,6,5,5 | 1,926 | 1,954 |

(`second_fold_log = 3`, first fold 4, final lanes 128 in all rows. `packed_log` passed to the harness
is 13 / 15 / 16 / 17 / 17 (the harness raises it until pads and data fit); the `policy:` line of each
log prints the resulting word count, frame bytes and layout.)

The mixer seed is fresh prover randomness per proof (`Policy::prepare_message` -> `random_seed()`),
published in the binding; the pad selection pi and the scales s are the output of
BLAKE2s("Halo2 BEEP compact mixer v1" || seed) in XOF mode (`Layout::visit`).
## 2. The condition that is tested, and why it is the right one

### 2.1 Objects

Fix a Policy (section 1.2). N = 2^packed_log message words, p = 3,072 pads, A = data_words,
start = N - A, first_block = start rounded down to a multiple of 128.

* Message space. m = G r + iota(D), r in F^p the pads, D in F^A the data. `Layout::mask`
  (`compact_mask.rs` l.86-100): m[j] = r[j] for j < p; m[pos] = 0 for p <= pos < first_block;
  m[pos] = (D[pos - start] or 0 below start) + s_pos * r[pi(pos)] for pos >= first_block. pi and the
  nonzero scales s come from the public mixer seed (`Layout::visit`). M := im G + im iota.
* Public claim of the opening: <q, D> = target (`PackedClaim { weights: q, target }`). The verifier
  works with w_ext = `extend_weights(q)`, which satisfies w_ext G = 0 and w_ext iota = q.
* omega := (pi, s, ch, P): the mixer, the field challenges of the opening (2 header binding points, the
  batching scalars, the DEEP points, the 7 fold challenges, the 2 level-1 binding points) and the two
  position sets.
* V_omega: for fixed omega every field element of the opening is an F-linear functional of m. In wire
  order (`trace` / `specs` of the harness): 2 header binding values; per fold 2 values per DEEP point
  and 2 round coefficients; the 2 level-1 binding values; the opened level-0 rows (16 lanes each); the
  final message (N/128 words); the opened level-1 rows (8 lanes each; the verifier reconstructs one lane
  per row from the final message, and that lane is included as a row of V). n rows:
  n = view_count + q1 = 1,344 (N = 2^13), 1,438 (2^16), 1,954 (2^17).
* K_omega: the left kernel of V G (all c in F^n with c V G = 0). a = rank(V G), k = n - a.

Definition. leak(omega, q) := dim( rowspace(K V iota) + F q ) - dim(F q).

Equivalently leak = rank[ V G | V iota Q ] - rank(V G) for Q a basis of q-perp = {d : <q, d> = 0}
(columns V iota d for the data directions d that keep the claim fixed). This is the rank comparison the
task asks for. [Proof of the equivalence: rank[VG | V iota Q] - rank(VG) is the rank of K V iota Q, i.e.
the dimension of rowspace(K V iota) restricted to q-perp, i.e. dim(rowspace(K V iota) + Fq) - dim(Fq).]

### 2.2 Lemma 1 (exact characterisation; PROVED in the ideal-hash experiment)

Model. One proof, honest prover, honest verifier, the ideal experiment I of Proposition IND
(`t100-indep.md` section 5; statistical distance at most eps_coll <= 2^-217 from the real protocol in
the ideal-hash model): r is uniform on F^p and independent of omega. The simulator below does not
program anything. Only the opening layer is considered: "clear view" here means the field elements of
the opening together with omega; Merkle digests, salts and the layers before the opening are outside
this statement (see 7).

Lemma 1. (a) Conditional on omega, the vector v of all field elements of the opening is uniform on the
coset V iota(D) + im(V G). (b) For two data vectors D, D' the statistical distance between the two
joint laws of (omega, v) is exactly Pr_omega[ V iota (D - D') not in im(V G) ]. (c) If
leak(omega, q) = 0 then all D with the same <q, D> give the same conditional law; if leak(omega, q) >= 1
there are D, D' with <q, D> = <q, D'> whose conditional laws have disjoint supports.

Proof. (a) v = V (G r + iota D) with r uniform and independent of omega. (Each element is sent after
the challenges its functional depends on; since omega is independent of r, conditioning on all of omega
at once is legitimate.) (b) Given omega the two laws are uniform on two cosets of the same subspace:
equal if the cosets coincide, disjoint otherwise. (c) V iota (D - D') is in im(V G) iff c V iota (D - D')
= 0 for all c in K (the column space is the annihilator of the left kernel). If leak = 0 every
c V iota is a multiple of q, which vanishes on D - D'. If leak >= 1 some c V iota is not a multiple of q;
choose d in q-perp with c V iota d != 0 and D' = D + d. QED

Consequence. Write eps_cv := Pr_omega[ leak(omega, q) >= 1 ]. The simulator "pick any D' with
<q, D'> = target and run the honest opening on it" is at statistical distance at most eps_cv (+ eps_coll)
from the real clear view of the opening, and (c) shows that no simulator can do better on the event
leak >= 1 for worst-case data. So

    (A4) restricted to the opening layer  <=>  eps_cv is negligible.

Everything measured below is the value of leak(omega, q) at particular omega, computed exactly.
A measurement at an omega says nothing about other omega; section 3 says how far one exact
measurement can be extended (to all scales and challenges for the same pi and positions).

### 2.3 What the computation is (`experiment6.rs`, mode `x6-run`)

Per transcript (slow path, lines `STAT`):
1. the crate's own `commit_salted`, `bind`, `prove`, `verify`; verifier replay (`trace`); every row of V
   as an explicit vector over the N message words (`functional`), asserted to reproduce the value in
   the real proof;
2. A = V G (n x 3,072). Echelon form with tracked row operations on a subset C of the pad columns; every
   basis vector of leftker(A_C) is multiplied with the full A; if all products are zero then
   leftker(A) = leftker(A_C) (the inclusion "subset of" always holds), so K and a are exact; otherwise
   the run is repeated on all 3,072 columns. Nothing is sampled;
3. K V as k explicit vectors over all N words; assert (K V) G = 0; s := rank(K V iota) (columns
   start..N), sq := rank with q appended, LEAK := sq - 1 (sq when q = 0); `prop`: every row of K V iota
   equals lambda q entry by entry; `vals`: K values = lambda target on the field elements of the real
   proof; `rankKV_full`: rank of K V on all of F^N (trial 0);
4. `STRUCT`: the structural identities of 3.1 are built explicitly and checked.

Cheaper certificate (fast path, lines `FAST`; used for the bulk of the honest transcripts): the
structural identities are checked to lie in leftker(V G) exactly (rank r_s); an echelon form of
[ A_C | V iota d_1 .. d_4 ], d_i random in q-perp, gives a_C <= rank(V G) exactly and the number of
pivots among the four data columns. If a_C = n - r_s - 1, leftker(V G) is the structural identities
plus at most one direction (exact). A pivot in a data column would be an exact leak certificate; no
pivot says that V iota d_i is in im(V G) for the four sampled d_i (if leak >= 1 this happens with
probability at most 2^-128 per direction over the sampling of d_i).

Fidelity. Field, code, mixer, Fiat-Shamir, prover and verifier are the crate's (`build.rs` copies the
sources verbatim from the 3,072-pad scratch copy). What is synthetic: the data D and the weights q are
random field vectors (also q = equality table of a random point, a unit vector, zero), not a circuit
witness and the ring-switch weights; forced position sets and forced challenges are obtained by
overwriting the strings sampled by the transcript (real prover and real verifier under a programmed
sampler: they show what happens IF such values occur).

## 3. Structure of the kernel, and what one exact measurement proves

### 3.1 The structural identities (PROVED; each also checked numerically on every transcript)

Let x_4, x_5, x_6 be the fold challenges of level 1, E = `equality_table(x_4, x_5, x_6)`, g the final
message, f_last the number of DEEP points of the last fold (5 in all three profiles), Z the number of
128-word blocks that consist of zero words only: Z = first_block/128 - 24.

(1) Lane reconstruction, one per opened level-1 row y: sum_l E[l] row_y[l] = <g, basis.at(y)>.
    Proof: row_y[l] = sum_i X_i(y) m1[8 i + l] and g[i] = sum_l E[l] m1[8 i + l]. Holds on all of F^N,
    for all challenges. (It is the equation with which the verifier reconstructs the omitted lane.)
(2) Last-fold DEEP consistency, one per DEEP point z of the last fold, with (lo, hi) its two values and
    x = x_6: (1 + x) lo + x hi = <g, basis.at(z)>. Proof: g[j] = (1 + x) f[2j] + x f[2j+1]
    (`bind_low`, `interpolate`), lo = sum_j b_j f[2j], hi = sum_j b_j f[2j+1]. On all of F^N, all
    challenges.
(3) Zero blocks, one per zero block b: g[b] = 0 on M (g[b] is a combination of the 128 words of
    block b). On M only.
(4) The claim relation: the verifier's final check `dot(weights, message) == claim` is an affine
    relation between the field elements and target. Unrolling `claim = polynomial[0] + x (claim +
    (x + 1) polynomial[1])`, `claim *= gamma[0]`, ... gives a vector c0(omega) with
    c0 V = lambda w_ext on all of F^N, lambda = product of the 7 fold challenges and of the 9 leading
    batching scalars. Hence c0 V G = 0 and c0 V iota = lambda q. (PROVED from the code as read:
    perfect completeness of the claim chain; the harness finds such a vector numerically in every
    transcript - `claim_rows > 0`, `prop = true`, `vals = true` - and finds lambda = 0, i.e. s = 0,
    exactly in the forced runs with a fold challenge or a leading batching scalar equal to 0.)

(1)-(3) are q1 + f_last + Z vectors, each with a view coordinate of its own that no other one touches
(a lane with E[l] != 0, a DEEP value, a final word), so they are linearly independent for every omega;
together with (4), when lambda != 0, they are k* := q1 + f_last + Z + 1 independent vectors of K, and
every one of them has c V iota in F q. Therefore, for every omega with lambda != 0:

    rank(V G) <= n - k*,   and   rank(V G) = n - k*  ==>  K = span((1)-(4))  ==>  leak(omega, q) = 0.   (*)

| geometry | n | q1 | f_last | Z | k* | n - k* |
|---|---|---|---|---|---|---|
| N = 2^13, A = 3,692 | 1,344 | 33 | 5 | 11 | 50 | 1,294 |
| N = 2^16, A = 30,916 | 1,438 | 28 | 5 | 246 | 280 | 1,158 |
| N = 2^16, A = 62,280 | 1,438 | 28 | 5 | 1 | 35 | 1,403 |
| N = 2^17, A = 69,332 | 1,954 | 28 | 5 | 458 | 492 | 1,462 |
| N = 2^17, A = 114,581 | 1,954 | 28 | 5 | 104 | 138 | 1,816 |

The last column is the rank on the pads reported in earlier notes (1,158 / 1,462 / 1,816): those
numbers are "n minus the structural identities", i.e. the pad map loses nothing beyond what every
message of M loses.

### 3.2 Lemma T (generic rank in the scales; PROVED)

Fix pi, ch, P, q. Label every pad j with j and every mixed word pos with pi(pos). Over the field
F(s) of rational functions in the scales, rank(V G) equals the largest size of a set T of message
positions (pads and mixed words) with pairwise distinct labels whose columns of V are linearly
independent.

Proof. Column j of V G is V[:, j] + sum over pos with pi(pos) = j of s_pos V[:, pos]. For a row set R
and a column set J of the same size, multilinearity of the determinant in the columns gives
det (V G)[R, J] = sum over choice functions phi (phi(j) in {j} union pi^-1(j)) of
(product of s_phi(j) over the j with phi(j) != j) * det V[R, phi(J)]. Distinct phi give distinct
squarefree monomials, so the determinant is the zero polynomial iff det V[R, phi(J)] = 0 for all phi. QED

Remark (not used below). `Layout::visit` gives the words of one final lane t distinct pads, so for
every t the set T_t = {words of lane t in the mixed blocks} union {pads not used by lane t} has
distinct labels for EVERY mixer. A proof of the open statement (O) of 3.4 could start from these sets.

### 3.3 Theorem SZ (PROVED-MOD exact arithmetic of the harness; one statement per measured transcript)

Fix a geometry, a pad selection pi, position sets P = (P0, P1) and weights q. Regard the entries of
V G as polynomials in the scales s (one variable per mixed word) and the field challenges ch.
Suppose that at ONE point (s*, ch*) with lambda != 0 the exact computation gives rank(V G) = n - k*.
Then there is a nonzero polynomial Phi in (s, ch), of total degree at most D, such that
Phi(s, ch) != 0 implies leak((pi, s, ch, P), q) = 0. Consequently, if the scales are uniform on
F \ {0}, the challenges uniform on F (x_0 on F \ {0}) and all independent (the law of experiment I),

    Pr_{s, ch}[ leak >= 1 | pi, P, q ]  <=  D / (2^128 - 1),

with D <= 216,750 (N = 2^13), 1,828,146 (N = 2^16), 3,678,532 (N = 2^17), i.e. at most 2^-110.27,
2^-107.19, 2^-106.18 (`num/degree.py`, exact rationals).

Hypotheses used: q != 0 (for q = 0 the claim-preserving directions are all of F^A and the condition is
K V iota = 0; measured, 4.3); the level-1 positions are pairwise distinct and the DEEP points of the
last fold are pairwise distinct (general position; otherwise rows of V repeat and k > k*);
(H-unif) every challenge variable is uniform on a set of at least 2^128 - 1 field elements and they
are independent. H-unif is what experiment I gives for an ideal hash if each challenge is a full field
element; I did not audit the sampling set of every challenge (a challenge drawn from a smaller set S
replaces 2^128 - 1 by |S| in the bound).

Proof. Let Phi be an (n - k*) x (n - k*) minor of V G that is nonzero at (s*, ch*). Where
Phi != 0, rank(V G) >= n - k*. If moreover lambda != 0, (*) gives leak = 0. lambda is itself a product
of 16 challenge variables, so Phi' := Phi * lambda is a nonzero polynomial and Phi' != 0 implies
leak = 0. Degree: the entries of row i of V are polynomials of degree at most d_i in ch (and q is
fixed), the entries of V G have degree at most d_i + 1, a minor has degree at most the sum of
(d_i + 1) over its rows. Bounds on d_i from the code (`NovelBasis::scaled_at`: entry number idx has
degree idx in the point; `interleaved_factors`: degree below 2^log; `bind_low`: fold tables multilinear
in the fold challenges; `batch_weights`): header binding rows N - 1; DEEP rows of fold k (k = 0..6):
N/2^(k+1) - 1 + k; coefficient rows of fold k: at most N + 22 (the weight vector W_k has degree at most
N + 2k + 1, plus k for the fold table; W_k contains w_ext = extend_weights(q), which is linear in
the scales, with total degree at most 3 + k, far below the bound); level-1 binding rows N/16 + 3; final words 7; level-0 rows 0;
level-1 rows 4. `degree.py` sums (d_i + 1) over ALL n rows with these bounds rounded up, and the 16
variables of lambda are inside that slack (the sum over all rows exceeds the sum over n - k* rows by
at least the k* >= 35 rows left out, each counted with at least 1). Schwartz-Zippel with every
variable ranging over a set of at least 2^128 - 1 elements. QED

What the theorem needs from a measurement is only "a = n - k* at a point with lambda != 0"; the exact
runs of section 4 supply this for every honest transcript (`k - structural - 1 = 0`, s = 1), and the
fast runs supply a_C = n - k*, which is the same statement.

For position sets that are not in general position (forced variants `low`, `octet`, ...) the kernel
is larger than k* (more identities exist for those P) and (*) does not apply as stated. There the
measurement is only pointwise: leak = 0 at the sampled (s, ch). [If the sampled point is regarded as
uniformly random, the same argument goes through with n - k* replaced by the measured rank, except
with probability D/(2^128 - 1) over the sample; the challenges and scales of those runs are outputs of
the crate's BLAKE2s-based sampler, so this is a heuristic remark, not a proof.]

### 3.4 What is NOT proved: the exact obstruction

(O) For the mixer of `Layout::visit` with a uniformly random seed and for the position sets drawn by
the transcript: outside an event of probability eps_O over (pi, P), the generic rank of V G over
F(s, ch) equals the generic rank of V on M minus 1 (for P in general position: equals n - k*).

Given (O), Lemma 1 and Theorem SZ give eps_cv <= eps_O + D/(2^128 - 1) + eps_coll for the opening
layer, for any q for which lambda != 0 generically and the coefficient rows are not degenerate (see
gap G2). (O) is a statement about exponentially many (pi, P); no finite sample proves
it. By Lemma T it is a transversal statement: an independent set of n - k* columns of V with distinct
pad labels must exist. The measurements below certify it for each sampled (pi, P) and find no
exception, including on hand-built position sets; they do not bound eps_O.
## 4. Measurements at 3,072 pads (evidence at fixed challenges, not a proof)

Raw logs: `C/logs/*.log`; digest: `C/logs/summary.txt` (output of `C/summarize.py`).
"Honest" = positions and challenges as sampled by the crate's transcript. "Forced" = positions or
field challenges overwritten through the replay hook, real prover and verifier otherwise.

### 4.1 Counts

| geometry | slow path (exact kernel, fully classified) | fast path (certificate of 2.3) | total | of which honest |
|---|---|---|---|---|
| ks13, N = 2^13, A = 3,692 | 32 | 22 | 54 | 21 |
| js2, N = 2^16, A = 30,916 | 16 | 22 | 38 | 19 |
| pay16, N = 2^16, A = 62,280 | 7 | 22 | 29 | 16 |
| k69, N = 2^17, A = 69,332 | 3 | 20 | 23 | 11 |
| ksv17, N = 2^17, A = 114,581 | 12 | 22 | 34 | 16 |
| all | 70 | 108 | 178 | 83 |

Fewer slow-path transcripts than planned at N >= 2^16 (the machine was shared and heavily loaded; the
slow path costs 1-2 minutes per transcript there). Every geometry has at least 20 transcripts, at least
10 forced position sets and at least one exact kernel on an honest transcript and on a forced one.

Result on all 178: no kernel direction that sees the data other than through the claim.
* slow path, 70 of 70: LEAK = 0; every row of K V iota equals lambda q entry by entry (`prop`), and
  K applied to the field elements of the real proof equals lambda target (`vals`).
* fast path, 108 of 108: zero pivots among the four random claim-preserving data columns.
* structural identities: 0 violations in 178 (each identity in the left kernel of V G on all 3,072 pad
  columns; types (1),(2) vanish on a random vector of F^N; type (3) vanishes on a random message and
  not on a random vector of F^N).
* honest transcripts, 83 of 83: rank(V G) = n - k* exactly, i.e. the kernel is the structural
  identities plus the claim relation and nothing else. Each of these 83 is an instance of the
  hypothesis of Theorem SZ (81 with q != 0, s = 1; the two with q = 0, one at ks13 and one at js2,
  have the same rank and are outside the theorem as stated).

### 4.2 Per geometry, honest transcripts (identical on every honest transcript of the geometry)

| geometry | view rows n | view_count | pad rank a = rank(V G) | kernel dim k | lane (1) | DEEP (2) | zero block (3) | claim (4) | other | directions that see data | what they are |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ks13 | 1,344 | 1,311 | 1,294 | 50 | 33 | 5 | 11 | 1 | 0 | 1 | the public claim (c V iota = lambda q) |
| js2 | 1,438 | 1,410 | 1,158 | 280 | 28 | 5 | 246 | 1 | 0 | 1 | the public claim |
| pay16 | 1,438 | 1,410 | 1,403 | 35 | 28 | 5 | 1 | 1 | 0 | 1 | the public claim |
| k69 | 1,954 | 1,926 | 1,462 | 492 | 28 | 5 | 458 | 1 | 0 | 1 | the public claim |
| ksv17 | 1,954 | 1,926 | 1,816 | 138 | 28 | 5 | 104 | 1 | 0 | 1 | the public claim |

"Directions that see data" = s = rank(K V iota) (slow path). LEAK directions: 0 everywhere.
rank(K V) on all of F^N (slow path, trial 0) = Z + 1 in each geometry (12 / 247 / 2 / 459 / 105): the
lane and DEEP identities hold on all vectors, the zero-block ones and the claim relation do not.

### 4.3 Forced position sets and forced challenges (slow path: exact kernel; LEAK = 0, prop, vals true in every row)

a / k per geometry (n as above). "-" = not run on the slow path for that geometry (the ten position
variants were run on the fast path for all five geometries, see below).

| variant | meaning | ks13 a/k | js2 a/k | pay16 a/k | k69 a/k | ksv17 a/k | s |
|---|---|---|---|---|---|---|---|
| low | both levels: the lowest positions | 1180/164 | 1092/346 | 1365/73 | 1396/558 | 1750/204 | 1 |
| low0 | level 0 lowest | 1287/57 | - | - | - | - | 1 |
| alias0 | level-0 positions sharing level-1 fibres | 1294/50 | - | - | - | - | 1 |
| alias1 | level-1 lowest / aliased | 1180/164 | 1092/346 | - | - | 1750/204 | 1 |
| octet | level-0 positions in groups of 8 | 1287/57 | - | - | - | - | 1 |
| block | level-0 positions in one block | 1287/57 | - | - | - | - | 1 |
| coset | level-0 positions in one coset | 1293/51 | 1157/281 | - | - | 1815/139 | 1 |
| fibre | level-0 positions over the level-1 positions | 1294/50 | 1158/280 | - | - | 1816/138 | 1 |
| lo15of16 | 15 of 16 of a fibre | 1290/54 | - | - | - | - | 1 |
| rnd7of8+l1 | 7 of 8 of fibres, plus level-1 | 1238/106 | - | - | - | - | 1 |
| ch:x1 | a fold challenge = 1 | 1294/50 | 1158/280 | - | - | 1816/138 | 1 |
| ch:x0 | a fold challenge = 0 | 1294/50 | 1158/280 | 1403/35 | 1462/492 | 1816/138 | 0 |
| ch:xb | fold challenges in GF(2) | 1294/50 | - | - | - | - | 0 |
| ch:zdom | DEEP points inside the domain | 1292/52 | - | - | - | - | 1 |
| ch:zeq | all DEEP points of a fold equal | 1242/102 | 1100/338 | 1345/93 | - | 1754/200 | 1 |
| ch:g0 | first batching scalar 0 | 1294/50 | - | - | - | - | 1 |
| ch:gall0 | all batching scalars 0 | 1281/63 | 1145/293 | - | - | 1803/151 | 0 |
| ch:g1, ch:qdom, ch:pdom | batching scalars 1; binding points in the domain | 1294/50 | - | - | - | - | 1 |
| ch:x1+zdom+g0 | combination | 1292/52 | - | - | - | - | 1 |
| ch:x0+zeq+gall0 | combination | 1229/115 | - | - | - | - | 0 |

s = 0 means lambda = 0: the claim relation degenerates to a relation among view elements only and NO
kernel direction sees the data (sq = 1 is q itself). That is the opposite of a leak: for those
challenge values the view is independent of the data altogether, including of the claim's value
(soundness, not ZK, is what such challenges cost).

Weights (slow path, honest; `low` also for eq at ks13 and js2): q = equality table of a random point
(ks13, js2, pay16, ksv17), q = unit vector (ks13, js2): a, k as in 4.2, LEAK = 0. q = 0 (ks13, js2):
s = 0, sq = 0, LEAK = 0: with no claim, no kernel direction sees the data at all.

Fast path, forced position sets (one transcript each, all five geometries): rank(V G) as on the slow
path where both exist; for the geometries without slow-path runs: pay16 low 1365, low0 1399,
alias0 1403, alias1 1365, octet 1399, block 1399, coset 1402, fibre 1403, lo15of16 1400,
rnd7of8+l1 1403; k69 1396, 1458, 1462, 1396, 1458, 1458, 1461, 1462, 1459, 1434; ksv17 1750, 1812,
1816, 1750, 1812, 1812, 1815, 1816, 1813, 1788; js2 1092, 1154, 1158, 1092, 1154, 1154, 1157, 1158,
1155, 1130. Zero data-direction pivots in all of them. In these fast-path forced runs the extra kernel
directions (up to 66 at N >= 2^16, 114 at ks13) are NOT individually classified; only the four sampled
directions are tested (gap G5). On the slow path they are all classified as claim / data-blind.

## 5. Margin: synthetic extra opened rows

Method (`margin_run`): start from an honest transcript; append functionals of additional opened rows
(level 0: 16 lanes; level 1: 8 lanes) one row at a time to V; maintain the echelon form of
[ V G | V iota d_1..d_4 ] (d_i random in q-perp); report the first row count e* at which a data column
gets a pivot (exact certificate of a leak), and the pad rank just before. Families: `l0rand` (random
level-0 positions), `l0low`, `l0high`, `l0block`, `l0coset` (structured level-0 sets), `l1rand`, `l1low`
(level 1), `mix` (alternating). "No leak before e*" rests on the four sampled directions (G6), except
where an exact confirmation is listed.

| geometry | family | pad rank at start | first leak at e* extra rows | pad rank before row e* | counting prediction | guard `view_count <= 3072` rejects from |
|---|---|---|---|---|---|---|
| ks13 | l0rand | 1,294 | 116 | 3,063 | 112 at the earliest; 116 given the measured rank growth | 111 extra level-0 rows |
| ks13 | l0low / l0block / l0coset / l0high | 1,294 | 116 each | 3,063 | same | 111 |
| ks13 | l1rand / l1low | 1,294 | none in 420 | saturates at 1,338 | never (level 1 has only 44 more independent functionals) | 252 extra level-1 rows |
| ks13 | mix | 1,294 | 231 (116 level-0 rows among them) | 3,063 | same | - |
| js2 | l0rand | 1,158 | 120 | 3,062 = 1,158 + 16 x 119 | 120 | 104 |
| js2 | l0low | 1,158 | 121 | 3,063 | 120-121 | 104 |
| js2 | l1rand | 1,158 | none in 420 | saturates at 2,748 (reached between rows 224 and 240; 7 per row before) | never (level 1 is exhausted at 2,748 < 3,072) | 238 |
| js2 | mix | 1,158 | 167 | 3,067 | - | - |
| pay16 | l0rand | 1,403 | 105 | 3,067 = 1,403 + 16 x 104 | 105 | 104 |
| pay16 | l1rand | 1,403 | 239 | 3,069 = 1,403 + 7 x 238 | 239 | 238 |
| ksv17 | l0rand | 1,816 | 79 | 3,064 = 1,816 + 16 x 78 | 79 | 72 |

Exact confirmation (all 3,072 columns, full kernel, all of q-perp), ks13 `l0rand`:
* 115 extra rows: n = 3,184, a = 3,063, k = 121, s = 1, LEAK = 0, prop = true;
* 116 extra rows: n = 3,200, a = 3,072 (all pads used), k = 128, s = 7, LEAK = 6.
So with 115 extra rows the condition still holds exactly at pad rank 3,063 of 3,072, and the 116th row
adds 15 functionals where only 9 pad dimensions are left: 6 data-seeing directions that are not the
claim. (The js2 exact confirmation was not run.)

Reading.
* Counting bound: leak >= 1 is forced as soon as (rank of V on M) - 1 > 3,072, since rank(V G) <= 3,072.
  In every family the first failure is at the first row that pushes the count over 3,072, and not one
  row earlier: until then every new functional found a new pad direction. No "early" failure (pad rank
  falling behind the rank on M) was seen in any family, structured ones included.
* Level-1 rows: at ks13 and js2 they cannot break the condition at all, because the whole level-1
  message restricted to M is determined before the pads run out (ks13: 44 more functionals, pad rank
  1,338; js2: 1,590 more, pad rank 2,748, constant from row 240 to row 420). At pay16 (one zero block only) they can, at 239 rows, 7 new
  functionals per row, exactly the count.
* The guard. `Policy::new` (`pcs/beep/mod.rs` l.128-135) rejects when
  `data_words.div_ceil(final_lanes) > PAD_WORDS - ceil(PAD_WORDS / final_lanes)` (= 3,048: enough
  distinct pads per final lane for the mixer) or `view_count() > PAD_WORDS`. `view_count()` counts
  2 binding values, 2 f_k + 2 per fold, q0 x 16, q1 x 7, 2 level-1 binding values and the final words,
  i.e. view_count = n - q1. The exact counting condition is n - k* <= 3,072, i.e.
  view_count - (f_last + Z + 1) <= 3,072. So the guard is the counting bound, conservative by
  f_last + Z + 1 functionals (17 at ks13, 252 at js2, 7 at pay16, 464 at k69, 110 at ksv17): never
  off in the unsafe direction, tight to within one opened row at pay16, and at the pinned geometries far
  from binding (1,311 / 1,410 / 1,926 against 3,072; real headroom 1,778 / 1,914 / 1,669 / 1,610 /
  1,256 pad dimensions).
* What the guard does not do: it is a count. It is sufficient only if every counted functional finds
  its own pad direction, which is statement (O). There is no check in `Policy::new`, `Layout` or the
  prover that relates the pad selection to the opened positions; the margin runs are the evidence that
  none is needed at these sizes, and they are evidence only.

## 6. Two-witness experiment on the executing prover

Method (`two_witness`): same statement, same mixer seed, same pads r, challenges and positions replayed
from the first proof. Data D and D' = D + d. Three cases: d dense with <q, d> = 0; d supported on two
words with <q, d> = 0; d on one word with <q, d> != 0 (control). Steps: (i) real prover on D and on D'
(replayed challenges): difference of the n field elements compared with the model V iota d;
(ii) rank[V G | delta] against rank(V G); (iii) solve V G x = delta, set r' = r + x (characteristic 2)
and run the REAL prover on (r', D'); compare its proof with the proof for (r, D) element by element
and byte by byte per kind of wire item.

| geometry | variant | case | model mismatches | rank[VG / delta] vs rank VG | pads changed | all n field elements identical | field bytes differing | digests / salts / nonces differing |
|---|---|---|---|---|---|---|---|---|
| ks13 | honest | dense, two-word | 0 | 1,294 = 1,294 | 1,294 | yes | 0 of 20,944 | yes |
| ks13 | honest | control | 0 | 1,295 > 1,294 | no solution | - | - | - |
| ks13 | low | dense, two-word | 0 | 1,180 = 1,180 | 220 | yes | 0 of 20,944 | yes |
| ks13 | low | control | 0 | 1,181 > 1,180 | no solution | - | - | - |
| ks13 | ch:x1 | dense, two-word | 0 | 1,294 = 1,294 | 1,270 / 914 | yes | 0 of 20,944 | yes |
| ks13 | ch:x1 | control | 0 | 1,295 > 1,294 | no solution | - | - | - |
| js2 | honest | dense, two-word | 0 | 1,158 = 1,158 | 1,158 | yes | 0 of 22,528 | yes |
| js2 | honest | control | 0 | 1,159 > 1,158 | no solution | - | - | - |
| js2 | low | dense, two-word | 0 | 1,092 = 1,092 | 513 | yes | 0 of 22,528 | yes |
| js2 | low | control | 0 | 1,093 > 1,092 | no solution | - | - | - |
| pay16 | honest | dense, two-word | 0 | 1,403 = 1,403 | 1,403 | yes | 0 of 22,528 | yes |
| pay16 | honest | control | 0 | 1,404 > 1,403 | no solution | - | - | - |
| k69 | honest | dense, two-word | 0 | 1,462 = 1,462 | 1,462 | yes | 0 of 30,784 | yes |
| k69 | honest | control | 0 | 1,463 > 1,462 | no solution | - | - | - |
| ksv17 | honest | dense, two-word | 0 | 1,816 = 1,816 | 1,816 | yes | 0 of 30,784 | yes |
| ksv17 | honest | control | 0 | 1,817 > 1,816 | no solution | - | - | - |
| ksv17 | low | dense, two-word | 0 | 1,750 = 1,750 | 1,206 | yes | 0 of 30,784 | yes |
| ksv17 | low | control | 0 | 1,751 > 1,750 | no solution | - | - | - |

11 (geometry, variant) pairs, 22 claim-equal witness pairs: in all 22 the view difference is in the
pad span and the adjusted pads make the real prover's field elements identical, exactly. In all 11
controls (claims differ) no adjustment exists; the experiment can fail and does when it should.

What this does and does not show.
* It is the direct, executable form of Lemma 1 (c) at those challenges: (r, D) and (r', D') are two
  equally likely explanations of the same field elements.
* The challenges and positions are identical because they are REPLAYED (programmed). The Merkle
  digests, salts and grinding nonces of the two proofs differ, so under the real hash the two runs would
  draw different challenges. The experiment is about the conditional law given omega, which is what
  Lemma 1 needs, not about two real executions colliding.
* The witness-dependence of digests, salts and nonces is outside this experiment (G4).
## 7. What is established, and what is not

### 7.1 Proved (complete arguments in this note)

P1. Lemma 1: in the ideal-hash experiment the clear view of the opening is, given omega, uniform on a
    coset of im(V G); the statistical distance between two witnesses equals the probability that the
    difference of the cosets is not in im(V G); the simulator "honest opening on any D' with the same
    claim" has error exactly governed by eps_cv = Pr[leak >= 1]. Hypotheses: honest prover, honest
    verifier, one proof, pads uniform and independent of omega (experiment I of Proposition IND), mixer
    seed fresh and uniform.
P2. The structural identities (1)-(4) of 3.1 and the inequality rank(V G) <= n - k* (lambda != 0),
    with implication (*): equality forces leak = 0.
P3. Lemma T (generic rank in the scales is a transversal rank).
P4. Theorem SZ: per (pi, P, q), one exact measurement "rank(V G) = n - k* at a point with
    lambda != 0" gives Pr over scales and field challenges of leak >= 1 at most D/(2^128 - 1):
    2^-110.27 (N = 2^13), 2^-107.19 (2^16), 2^-106.18 (2^17). The inputs "exact measurement" are
    machine computations of the harness (exact field arithmetic, no sampling in the slow path).

### 7.2 Not proved (gaps, in order of weight)

G1. (O), the statement for all pad selections and position sets (3.4). Without it there is no bound on
    eps_cv, hence no proof of (A4) for the opening. Theorem SZ covers the scales and the field
    challenges but neither pi nor P. Every sampled (pi, P) passed, which bounds nothing: a failure
    probability of, say, 2^-20 over (pi, P) would be invisible in this sample. What the sample does
    exclude, at the 95 % level, is a failure probability above 3/(number of honest transcripts) per
    geometry.
G2. The weights q. Runs use q random, q = equality table of a random point, q = unit vector, q = 0.
    The real q is the output of `ring_switch::reduce_masked` and is determined before the opening's
    challenges; Lemma 1 and Theorem SZ are stated for fixed q and so apply to it, but no run used a q
    produced by the real ring switch, and the degree count of the coefficient rows treats q as constant
    (true: q does not depend on the opening's challenges).
G3. Layers outside the opening. The clear view of the whole proof also contains the reduction
    transcript (masked fp64 bridge, masked binary sumcheck, ring switch) and, in the salted protocol,
    Merkle digests and salts. None of that is examined here. In particular the pads r of the opening
    must be independent of everything revealed by those layers; if any earlier layer reveals a
    functional of the committed message other than through the claim, it has to be added as a row of V
    (it consumes pad rank and could create a kernel direction). This note did not audit that.
G4. Digests and salts. The two-witness experiment shows byte differences only in digests, salts and
    grinding nonces. That these hide the witness is the hiding property of the salted trees
    (computational, or ideal-hash), which is a separate assumption and not part of (A4) as tested here.
G5. Non-generic position sets. For forced sets (`low`, `octet`, `alias1`, ...) the kernel is larger
    than k*; the slow path classifies it completely at the sampled point (every direction is a public
    claim), the fast path only bounds its dimension and tests four random claim-preserving directions.
    Theorem SZ is not available there; only the pointwise result is.
G6. Margin runs are certified by four sampled directions of q-perp per step (a detected leak is an exact
    certificate; "no leak before e*" is sampled). The exact confirmations at e* - 1 and e* are reported
    in 5 where they ran.
G7. Programmed challenges. Forced positions and forced field challenges are obtained by overwriting the
    sampler; they are real prover / real verifier executions under a programmed oracle, i.e. evidence
    about what would happen on those values, not about their probability.
G8. `PAD_WORDS` is a compile-time constant that is not bound in the frame or the key digest (earlier
    finding, unchanged): prover and verifier built with different values disagree silently about the
    layout. Not a ZK question, recorded because this round changes the constant.
G9. Arithmetic of the harness is trusted (exact GF(2^128) arithmetic of the crate; the internal
    assertions - functionals reproduce proof values, kernel vectors annihilate all 3,072 pad columns,
    (K V) G = 0 - passed on every run, a failed assertion aborts the run).

### 7.3 One line on 2,048 pads (not analysed here)

The earlier-round logs at 2,048 pads report leak = 0 on all their transcripts too; nothing in this note
depends on them and nothing here was run at 2,048.
## 8. Files and reproduction

C = `/tmp/claude-0/s/819529963963/scratchpad/cv/geoms`.

* `C/crates/hinoki/src` - scratch copy of the crate sources with `PAD_WORDS = 3072` (`C/pad3072.diff`).
* `C/rank/src/experiment6.rs` - this round's harness: `prove6`, `clear_view` (exact kernel),
  `structural`, `fast_check`, `margin_run`, `two_witness`, forced challenges.
  `C/rank/src/experiment.rs`, `experiment2.rs`, `experiment5.rs`, `transcript_replay.rs` - small edits
  (segment log, dispatch, argument keys, `stop_lenient`).
* Binaries: `C/tgt/release/hinoki-rank-experiment` (slow path), `C/tgt2/release/hinoki-rank-experiment`
  (same source plus `fast=1`).
* `C/geo.sh` (argument strings), `C/queueA*.sh`, `C/queueB*.sh`, `C/queueC*.sh` (what was run, in order;
  several queues were stopped and replaced to fit the machine load, as recorded in the `EXIT` lines).
* `C/logs/main_<tag>.log` (slow path + two-witness), `C/logs/fast_<tag>.log`, `C/logs/margin_<tag>.log`,
  `C/logs/q{eq,unit,zero}_<tag>.log`, `C/logs/summary.txt`; `C/logs/old/`, `C/logs/test_*.log` (earlier
  runs of the same code, consistent, not counted in 4.1).
* `C/summarize.py`, `C/num/degree.py`, `C/num/degree.log`.

Example: `. C/geo.sh; C/tgt2/release/hinoki-rank-experiment mode=x6-run $JS seed=9101 trials=12 fast=1
force=low,coset force_trials=1`; slow path with two-witness and margin:
`C/tgt/release/hinoki-rank-experiment mode=x6-run $KS seed=8001 trials=1 margin=l0rand margin_trials=1
margin_cap=420 margin_exact=1 twow=1 twow_variants=honest`.

Repository state: nothing under `/home/user/common` was written by this work (the working tree shows
changes under `crates/hinoki/formal/` made by other sessions; they are not mine and were not touched).
