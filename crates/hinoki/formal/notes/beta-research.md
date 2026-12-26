# beta-research: what can be proved about the class-B probability beta

Scope: paper mathematics only (no Lean), plus small exact computations over prime fields in
`/tmp/claude-0/s/819529963963/scratchpad/beta/`. Code read for this note: `pcs/beep/compact_mask.rs` (all), `pcs/beep/mod.rs`
(`Policy`, `prove_or_verify`). Nothing in the repo was modified; the rank harness was not touched or rerun.

Status words: **PROVED** (complete paper proof below), **CITED** (classical theorem used, also checked by brute
force on toys), **CHECKED** (toy computation, not the real protocol), **OPEN**.

## 0. Bottom line

1. **beta is still not bounded.** I did not prove beta small for the real protocol.
2. **What is proved (new):**
   - **Theorem R** (scale-only Schwartz-Zippel). For every fixed (layout, pad selection pi, positions, all
     challenges, q) the probability over the mixer scales alone that some unopened row is class B is at most
     `1[some row is generically class B] + 2048 (1 + n_un) / (2^128 - 1)`, i.e. `2^-99.4` for Recovery
     (`2^-100.2` with the measured ranks). Degree 2048 instead of the `2^19.8` of synthesis L8, and no
     per-instance numeric certificate over challenges: what is left is a statement over the function field
     F(s) ("generic class").
   - **Theorem T** (exact generic rank). For a scale-independent functional space T on the message
     coordinates, generic pad-rank `= dim T - max_I (dim T(I) - |I|) = max rank of T on a partial transversal
     of the pad clusters`. So "the polynomial is not identically zero" is *exactly* a Hall/Rado condition, and
     dimension < 2048 alone is not enough (this answers idea (ii)).
   - **Theorem C** (mechanism). Generic rank loss of a row happens iff all its lanes lie in `T + F[C(I*)]`,
     where I* is the largest *tight* pad set (pads the view pins generically). If I* is empty, no unopened row
     is generically class B. This is the only way class B can arise generically; a positive control was built.
   - **Proposition F** (monomial argument, every pi). The final message alone has full generic pad-rank for
     every admissible pad selection and every fold point; the proof uses exactly the two mixer rules
     (distinct pads within a lane, `pad % final_lanes != lane`), and dropping the second rule gives a
     data leak in the *clear* view (salted protocol too).
   - **Proposition P1**: a protocol change (one extra "hiding lane" of degree < queries + 2 per tree) for which
     beta = 0 and the row condition holds unconditionally; it costs half the salt bytes, so it is a
     derandomised salt rather than a free removal.
3. **Reduction of beta (PROVED):** `beta <= Pr_omega[not Hall(omega)] + 2^-99.4`, where Hall(omega) is a purely
   combinatorial statement (no scales, no data, no hashes): for every unopened row x, the scale-free
   functional space of "view + row x" has a partial transversal of the pad clusters on which its rank is large
   enough (section 4). `Pr[not Hall]` is **OPEN**.
4. **Where the proof stops, concretely:** the monomial/transversal argument needs evaluation functionals of the
   novel-basis code to stay independent on *non-aligned, pi-random* subsets of coefficient indices, jointly
   with about 60 dense rows (DEEP, binding, fold coefficients). The lane trick handles one final lane
   (about 252 coordinates); the view needs rank about 1,126 out of 2,048 clusters.
5. **A class-B mechanism exists but only at astronomically small probability** (section 6): beta is not 0.

## 1. Setting and notation

N = 2^packed_log message words, L = final_lanes (128 for Recovery), pads P = [0, 2048),
fb = first_block (a multiple of L, >= 2048), mixed positions M = [fb, N), start = N - data_words,
filler = [fb, start). From `compact_mask.rs:47-97`:

    m[j] = r_j (j in P),   m[j] = 0 (2048 <= j < fb),   m[pos] = D[pos-start] + s(pos) r_{pi(pos)}  (pos in M; no D-term on filler)

Mixer rules (l.60-66): for each final lane lam, the positions fb+lam, fb+lam+L, ... get **distinct** pads, and
never a pad `j` with `j % L == lam`. Scales s(pos) are independent uniform **nonzero** field elements (l.70-77),
independent of pi (later bytes of the same XOF stream; H_M random oracle).

Coordinates U = P ∪ M. A functional is phi = (phi_P, phi_M). Cluster of pad j: `C({j}) = {j} ∪ pi^-1(j)`,
`C(I) = I ∪ pi^-1(I)`; `F[C(I)]` = functionals supported in C(I). The clusters partition U.
A *partial transversal* is a set Sigma of coordinates meeting every cluster at most once.

In (r, D) coordinates phi becomes `(phi G | phi iota)` with

    (phi G)[j] = phi_P[j] + Sum_{pos: pi(pos) = j} s(pos) phi_M[pos],      phi iota = phi_M restricted to [start, N).

For a matrix Phi of view functionals and Phi' = Phi plus the lanes of an unopened row x put
`a = rank(Phi G)`, `a' = rank(Phi' G)`, `b = rank[Phi G | Phi iota]`, `b' = rank[Phi' G | Phi' iota]`. Then
(synthesis section 2, message-space version): x is **H** iff a' > a; **S** iff b' = b; **B** iff a' = a and b' > b.
`d_x = a' - a`.

**Fact 1 (degree; read from `mod.rs:745-880`). PROVED from the code structure.** With everything except the
scales fixed, every entry of `[Phi' G | Phi' iota]` is a polynomial of degree <= 1 in the scales.
Reason: all view rows except the 2 fold coefficients of each of the 7 folds are scale-free functionals of m.
A fold-coefficient row is bilinear in (running weights, message); the weights are
`gamma_0 * ext_s(q) + (scale-free)`, `ext_s(q) = (S^T q, 0, q)` (`extend_weights`), and all folds are local to
blocks of L consecutive words, P and M being unions of such blocks. So phi_M is scale-free and phi_P is affine
in s; then `phi G = phi_P + S^T phi_M` has degree <= 1. Columns of `Phi iota` are constants.
Consequently a k x k minor has total degree <= min(k, 2048). If gamma_0 (the batching scalar that multiplies q,
`mod.rs:770-772`) is also treated as a variable, 14 rows get degree 2 and the bound is 2048 + 14.

**Independence used (D_int of the synthesis):** scales are independent of (pi, positions, all challenges, q).

## 2. Theorem R: Schwartz-Zippel in the scales alone

Fix omega = (layout, pi, positions, challenges, q). Write a_gen, a'_gen, b_gen, b'_gen for the ranks over the
rational function field F(s) (s = one indeterminate per mixed position). Call an unopened row
**gen-H** if a'_gen > a_gen, **gen-S** if b'_gen = b_gen, **gen-B** otherwise.

**Theorem R. PROVED.** For every omega,

    Pr_s[ some unopened row is class B ]  <=  1[some unopened row is gen-B]  +  2048 (1 + N_H) / (2^128 - 1),

N_H <= n_un the number of gen-H rows. For Recovery (n_un = 196,543): second term <= 2^-99.4. Moreover, outside
the same event, d_x(s) >= d_x^gen := a'_gen - a_gen for every unopened x.

Proof. Specialisation never increases rank: a(s) <= a_gen, b(s) <= b_gen, a'(s) <= a'_gen, b'(s) <= b'_gen
for every s. Two kinds of events are needed:
- E_view = {b(s) < b_gen}. Some b_gen-minor of `[Phi G | Phi iota]` is a nonzero polynomial of degree <= 2048
  (Fact 1), so by Schwartz-Zippel on the grid (F*)^n, Pr[E_view] <= 2048/(2^128 - 1).
- for each gen-H row x, E_x = {a'_x(s) < a'_x,gen}: likewise <= 2048/(2^128 - 1).
Outside E_view, a gen-S row has b'(s) <= b'_gen = b_gen = b(s), hence b'(s) = b(s): class S.
Outside E_x, a gen-H row has a'(s) = a'_gen > a_gen >= a(s): class H, and
d_x(s) = a'(s) - a(s) >= a'_gen - a_gen. Union bound. QED.

Remarks.
- Same statement with (s, gamma_0) as variables and 2062 in place of 2048 (gamma_0 is uniform on F and
  independent of the scales in D_int). This variant is the one that connects to the scale-free theory below.
- Compared with synthesis L8: no dependence on the degree of the challenges (2^19.8), valid for each fixed
  challenge vector, but the "certificate" is now a statement over F(s) for each omega instead of one numeric
  instance per combinatorial datum. Each sampled transcript of the rank harness in which all rows were H is
  still only a certificate for its own omega.
- Pair ranks: the same argument gives pr_{x,y}(s) >= pr^gen for all pairs at cost 2048 * (#pairs)/2^128
  (about 2^-83.9 for the 2^33.1 same-tree pairs of Recovery); not needed with a position-bound leaf hash.

Sanity check (CHECKED): `final_only.py`, last line: over F_101 with rho = 7 the observed rank-drop frequency is
1e-4 against the bound rho/(p-1) = 0.07.

## 3. Exact generic rank for scale-free functional spaces

Let T be a space of functionals on U whose coefficient vectors do **not** depend on the scales (true for the
whole view when gamma_0 q = 0, and always true for the view without its 14 fold-coefficient rows), t = dim T,
Phi a basis matrix. Let `T(I) = T ∩ F[C(I)]` (functionals of T that only touch pads in I and words mixed with them),

    delta(T) := max_{I ⊆ P} (dim T(I) - |I|)  >= 0        (I = empty gives 0).

**Theorem T. PROVED except for one classical citation (Rado).**

    a_gen(T) = t - delta(T) = min_{J ⊆ P} ( rank(Phi|_{C(J)}) + 2048 - |J| ) = max { rank(Phi|_Sigma) : Sigma a partial transversal }.

Proof.
(i) *Upper bound, every s.* For phi in T(I), `(phi G)[j] = 0` for j not in I (phi vanishes on C({j})). So
`phi -> phi G` maps T(I) into F^I and its kernel has dimension >= dim T(I) - |I|; hence a(s) <= t - (dim T(I) - |I|).
(ii) *Transversal lower bound (the "monomial/assignment argument").* Let Sigma be a partial transversal with
rank(Phi|_Sigma) = k; pick k independent columns Sigma' ⊆ Sigma and k rows with nonzero minor mu. Let J be the
pads whose clusters meet Sigma'. In the k x k minor of Phi G on these rows and columns J, set to 0 every scale
except those of the mixed positions in Sigma'. Column j is then `Phi_P[:, j]` (if Sigma' contains the pad
coordinate j) or `Phi_P[:, j] + s(pos_j) Phi_M[:, pos_j]`. By multilinearity in the columns, the coefficient of
the monomial `Prod s(pos_j)` in this minor is mu != 0. So the minor is a nonzero polynomial and a_gen >= k.
(Specialising scales to 0 is legitimate for proving that a polynomial is nonzero; Schwartz-Zippel is afterwards
applied on (F*)^n.)
(iii) *Rado's theorem, defect form* (Rado 1942; Perfect 1969; Welsh, Matroid Theory, ch. 7; Oxley, section 11.2):
for a family of subsets (A_j) of a matroid, the maximum rank of a partial transversal equals
`min_J ( r(∪_{j in J} A_j) + n - |J| )`. Apply it to the column matroid of Phi and A_j = C({j}).
(iv) `rank(Phi|_{C(J)}) = t - dim T(P \ J)`, which converts the min into `t - delta(T)`. With (i) this closes
the chain. QED.

CHECKED: `lovasz_check.py`, 300 random instances over F_(2^31-1) (3..7 pads, planted sparse functionals,
delta from 0 to 3), brute force over all pad subsets: formula and Theorem C below hold in all 300.

**Lemma (tight sets). PROVED.** `g(I) = dim T(I)` is supermodular (T(I) ∩ T(J) = T(I ∩ J) because pi is a
function, and T(I) + T(J) ⊆ T(I ∪ J)). So the maximisers of `dim T(I) - |I|` ("tight sets") are closed under
union and intersection; let I*(T) be the largest. For generic s the map `T(I*) -> F^{I*}` is onto, so every pad
in I* is pinned by the view: `e_j` lies in the row space of Phi G over F(s) for all j in I*.
(Its kernel is contained in the generic kernel on T, of dimension delta, so its rank is >= |I*|.)

**Theorem C (characterisation of generic rank loss). PROVED.** Let T' = T + span(R_1..R_k) (lanes of row x),
all scale-free. Then

    d_x^gen = (dim T' - dim T) - (delta(T') - delta(T)),
    d_x^gen = 0   iff   R_l in T + F[C(I*(T))] for every lane l.

Proof. The first line is Theorem T twice. For one functional R not in T: a_gen(T+R) = a_gen(T) iff
delta(T+R) = delta(T) + 1 iff there is I with dim (T+R)(I) - |I| = delta(T) + 1. Since
dim (T+R)(I) <= dim T(I) + 1 <= |I| + delta(T) + 1, this holds iff I is tight for T and (T+R)(I) ⊄ T, i.e.
R in T + F[C(I)]; by closure under union, iff R in T + F[C(I*)]. For several lanes: a(T') = a(T) iff
a(T + R_l) = a(T) for each l (monotonicity of rank in the row space). QED.

**Corollary C1.** If I*(T) is empty (equivalently delta(T) = 0 and dim T(I) < |I| for every nonempty I), then
every unopened row is gen-H, or all its lanes lie in T (an identity in m: class S for every s).
No row is gen-B. In general, gen-B rows are exactly rows outside T that are, modulo the view, supported on the
cluster of the pinned pads C(I*) and have a data part there.

Positive control (CHECKED, `class_b_control.py`): 6 pads, view = {pad 0 in clear, m[6]+m[7] with both words mixed
with pads 0,1, two dense rows}; I* = {0,1}; the row m[8]+m[9] (words mixed with pads 0,1) is class B for 50/50
random scale vectors, the row m[10]+m[11] (pads 2,3) is class H for 50/50.

**Reformulation as a coding statement.** `a_gen(T') = dim T'` (full d_x for a scale-free view) iff the code T'
(dimension about 1,142, length |U| about 32,256) has an **information set that is a partial transversal of
the 2,048 pad clusters**. A sufficient (not necessary) deterministic condition in terms of generalised Hamming
weights: `d_r(T') > max_{|I| = r-1} |C(I)|` for all r >= 2 (an r-dimensional subcode cannot fit in r-1 clusters).
Clusters have about 1 + 14.75 coordinates, so roughly "d_r(T') > 16 r". An MDS code satisfies this trivially;
T' is not MDS (final rows have weight 128, row 0 has weight 1).

## 4. What this gives for beta (reduction), and the q != 0 case

The fold-coefficient rows depend on the scales when gamma_0 q != 0, so Theorem T does not apply to the full view
directly. One-sided treatment (PROVED):

Let T_0(omega) be the span of the view functionals at gamma_0 = 0 (scale-free), T'_{0,x} = T_0 + lanes of x.
Let b_up(omega) := (#view rows) - (#identities that hold for all s, gamma_0), the identities being those of
attempt-linear-algebra 3.2 (a),(b),(c),(e) (omitted lane of opened level-1 rows, zero final words, last-fold
DEEP pairs, aliasing). When q != 0 and the product of the `gamma[0]` batching scalars is nonzero, the verifier's
final check `<weights, final> = claim` (`mod.rs:889`) exhibits the pad-free functional `ext_s(q)` (data part q)
as a combination of view rows, so over F(s, gamma_0): `a_gen <= b_gen - 1 <= b_up - 1`. And by specialising
gamma_0 = 0 and Theorem T: `a'_gen >= dim T'_{0,x} - delta(T'_{0,x})`. Hence

    d_x^gen  >=  dim T'_{0,x} - delta(T'_{0,x}) - b_up + 1.                                   (*)

(For gamma_0 q = 0 the view is scale-free and Theorem T gives the exact value
`d_x^gen = dim T'_{0,x} - dim T_0 - delta(T'_{0,x}) + delta(T_0)`.)

Define **Hall(omega)**: for every unopened row x of both trees, either all lanes of x lie in the view span on
the message space (identity; class S for all s), or T'_{0,x} has a partial transversal Sigma with
`rank(T'_{0,x}|_Sigma) >= b_up(omega)`.

**Corollary (reduction of A5). PROVED.**

    beta  <=  Pr_omega[ not Hall(omega) ]  +  2062 (1 + n_un) / (2^128 - 1)      (<= Pr[not Hall] + 2^-99.4 for Recovery),

the probability being over pad selection, positions, challenges; and on Hall(omega), outside the S-Z event,
every non-identity unopened row has d_x >= 1. Hall(omega) involves no scales, no data and no hash; it is a
matroid statement about the supports of the scale-free view functionals relative to the random partition pi.

Consistency with the computed evidence: measured pad-rank 1126 = b_up - 1 (A = 30,100) and d = 16 / 7 are
what (*) predicts with delta = 0. A measured rank at one random s certifies a_gen for that omega only.

**Pr[not Hall] is OPEN.** I could not bound it. Section 5 shows what is and is not provable by hand.

## 5. Monomial arguments that work, and the obstruction

**Lemma L (transversal lower bound) = step (ii) of Theorem T.** For any partial transversal Sigma,
`a_gen >= rank(T|_Sigma)`, for every pi.

**Key structural fact. PROVED.** For each final lane lam, the coordinates `{kL + lam}` (one per block) form a
partial transversal. (Pad blocks: the coordinate is the pad kL+lam itself, congruent to lam mod L. Mixed blocks:
the pads pi(kL+lam) are pairwise distinct and not congruent to lam. So the map to clusters is injective.)
Both mixer rules are used, and both are needed (below).

**Proposition F (final message alone, every pi, every fold point). PROVED.** Let T_fin be spanned by the final
message words on U: `F_k = Sum_lam e[lam] m[kL+lam]` for the 16 pad blocks and the B occupied blocks, e the
equality table of the 7 fold challenges (`Sum e[lam] = 1`, so some e[lam0] != 0). Then a_gen(T_fin) = 16 + B:
restricted to lane lam0, F_k is `e[lam0]` times the coordinate kL+lam0, so the rank on that transversal is 16 + B.
Hence Pr_s[the final message has a pad-free combination] <= (16 + B)/(2^128 - 1) for every pi and every
fold point. Direct count version: if c pad blocks and n mixed blocks have their lane-lam0 coordinates in C(I),
they occupy c + n distinct pads of I, so dim T_fin(I) <= |I|.
Tight nonempty sets for T_fin require 127c mixed blocks whose 128 pads all lie in c full pad blocks
(probability about (127/2032)^(128*127) for c = 1): I*(T_fin) is empty except with negligible probability.

**The rule `pad % L != lane` is necessary. PROVED + CHECKED.** Without it, L mixed blocks may take all their
pads from one pad block; then that pad block's final word and the L mixed final words are L + 1 functionals on
L pads: a pad-free combination with nonzero data part in the **clear view**, for every choice of scales
(`final_only.py`: 200/200 deficient; with both rules 0/400 deficient, including B at its maximum and e with
zero entries). This is a view leak, i.e. it would break the salted protocol too.

**Opened level-0 rows alone (assignment s = 0). PROVED.** Sigma = P. On pad coordinates lane mu of an opened
row is the evaluation functional of polynomials of degree < 128 at a domain point; 37 + 1 distinct points give
independent functionals per lane (the novel basis polynomial X_j has degree j). So relative to the sub-view
"opened level-0 rows", every unopened level-0 row has d^gen = 16 for every pi. This is the Zook t+1 count
(128 > 37) and is the easy part.

**Obstruction (why this does not extend to the whole view).**
1. On P (s = 0) all level-1 and final functionals factor through 128 words of m1, so the view has rank
   <= about 780 < 1,126 there. The remaining rank must come from mixed coordinates, one per cluster.
2. A single final lane has only about 252 coordinates. A level-0 lane (8 final lanes) meets about 1,300
   clusters but with pi-random collisions, and carries only its own 37 row functionals plus shares of the rest.
3. So one needs a transversal spread over all 16 level-0 lanes on which three interleaved families stay
   independent: 592 level-0 evaluations (per level-0 lane, on coefficient indices j = 8k + lam'), 196 level-1
   evaluations (per level-1 lane, on block indices k), 252 block sums; plus about 60 dense rows (binding, DEEP in
   twisted bases for folds >= 1, 14 fold coefficients). Independence of evaluation functionals in the novel
   basis is guaranteed on **aligned** index windows (degree argument) but not on arbitrary index subsets, and
   the subsets available here are determined by the random pi. A union bound over pad subsets I (2^2048 of
   them) is hopeless without a per-I bound of the form |F|^-(codimension), which Schwartz-Zippel cannot give.
4. For gen-H one also needs the *upper* bound on a_gen (exact generic view rank), because d_x = a' - a is not
   semicontinuous: a kernel vector found at a special scale assignment proves nothing about generic s. This is
   why "queries + 1" (L3) reduces to the full salted fixed-challenge rank statement for the extended view and
   not to anything easier. In the present language: both T and T'_x must have transversal information sets.
5. Dimension counting (idea (ii)) only says: the variety of bad scales has degree <= 2048 **if** it is proper;
   it is proper iff the Hall/Rado condition of Theorem T holds. `dim span(V ∪ R_x) < 2048` is necessary, not
   sufficient (the control in section 3 has dimension 5 < 6 and is class B for all scales).

A proof of Hall(omega) therefore needs either (a) generalised-Hamming-weight lower bounds `d_r(T') > 16 r`-type
for the concrete view code, or (b) a random-partition argument over pi for a fixed code T' with enough
"MDS-like" information sets. Neither was obtained. Both are finite, scale-free and data-free statements.

## 6. Can class B actually occur? (mechanism)

By Theorem C, gen-B needs a nonempty set I* of pads pinned by the view **through data-carrying functionals**,
and an unopened row supported modulo the view on C(I*).
- Pinning by identities alone (opened low positions) gives class S; these are the known 2^-80 events.
- Data-carrying functionals of small support in the view are the final words (one block, 128 words). A final
  word is supported in C(I) only if all 128 lanes of its block chose pads in I: probability about
  (|I|/2032)^128 per block.
- Concrete (astronomically rare) class-B event for Recovery: 127 occupied blocks all of whose 128 words
  chose pads in pad block 0 (allowed by the rules: lane lam may use the 127 pads of that block other than
  its own residue; probability about (127/2032)^(128*127) < 2^-64000). With pad block 0's own final word these
  are 128 functionals supported on C(I), I = the 128 pads of block 0, so I is tight; given D they pin those pads
  for generic scales, and the unopened level-1 row 0 (`m1[lam'] = Sum_mu e0[mu] r[16 lam' + mu]`, lam' < 8)
  becomes a function of (view, D) that depends on D: class B (Theorem C). A cheaper variant combines 6 opened
  level-0 positions in [0, 8) (96 clear functionals of the same pads, probability about 2^-70) with 31 such
  blocks (< 2^-15000). (With 7 opened positions in [0, 8) the row is already class S by identities, so that
  case is not an example.) So **beta > 0**, but this mechanism contributes far below 2^-128.
- I found no mechanism with non-negligible probability, and no proof that none exists (that is Pr[not Hall]).
  For non-generic scales the only handle is Theorem R's 2^-99.4.

## 7. Protocol changes (idea (iii))

**P1: one hiding lane per tree. PROVED (elementary).** Add to each tree one extra lane holding the encoding of a
fresh uniformly random polynomial h of degree < t + 2 (t = queries of that tree: 39 resp. 30 coefficients),
independent of everything else, never folded, only hashed into the leaf and sent with opened rows.
The query sampler returns exactly t distinct positions (`mod.rs:718-724`). The novel basis polynomials
X_0..X_{t+1} span the polynomials of degree < t + 2, so given the t opened values, the values of h at any two
unopened positions are jointly uniform on F^2 and independent of (clear view of the original protocol, D, r).
Hence for every unopened x, y: Pr[X_x = sigma | everything else] <= 2^-128 and Pr[X_x = X_y] <= 2^-128.
The row condition holds with **beta = 0**, gamma <= n_un 2^-128, delta <= (#pairs) 2^-128, for every profile,
every data size, with no class S/B case analysis; the simulator draws the opened h-values uniformly.
Cost: 16 bytes per opened row (65 rows: 1,040 B, against 2,080 B of salts), one more lane to encode (1/16 and
1/8 more encoding), 16 more bytes hashed per leaf instead of 32. Hash terms become Q * 2^-110 + 2^-94
(Q * 2^-128 with a position-bound leaf hash; two hiding lanes give 256 bits). Honest reading: this is a
t+2-wise independent 128-bit salt. It makes the claim provable; it does not make salt removal free.
Soundness is not affected (the lane is unconstrained leaf padding, exactly like a salt). Not implemented or tested.

**P2: dedicated (never reused) low pad coefficients, Zook style. Sketch, with gaps.** If the first R0
coefficients of each level-0 lane are pads that the mixer never selects, then perturbing them by
`delta_mu = c_mu * w`, w a common vector killed by the 37 opened evaluations and by the n_0 lane functionals
behind the binding and level-0 DEEP samples (n_0 <= 2 + 2*22 by my reading of `mod.rs:793-830`; R0 >= 38 + n_0),
with `Sum_mu e0[mu] c_mu = 0` (so m1 and the whole level-1 view are unchanged) and c in the kernel of the 8
level-0 fold-coefficient rows, shows d_x >= 16 - 1 - 8 = 7 for unopened level-0 rows whose evaluation of w is
nonzero. Gaps: (a) DEEP samples of folds >= 1 use twisted bases, so they are not point evaluations of the lane
polynomial and w may vanish at up to n_0 further domain points (needs a Schwartz-Zippel step in the DEEP points
or a larger R0); (b) **level 1 does not fit**: dedicated level-1 low coefficients would need about
28 + 17 + 1 blocks of pads (128 words each, about 5,900 words) against PAD_WORDS = 2,048, and they are also
seen by level-0 rows; (c) it removes those pads from the mixer and so weakens the (open) clear-view argument A4.
Not a small change.

**P3: a "queries + 1" budget rule.** Necessary for Hall: `view_count + lanes <= PAD_WORDS` for both trees
(a transversal has at most 2,048 elements). It is far from sufficient (section 5) and I do not recommend
presenting it as a proof obligation that implies anything by itself.

**P4: structured pad assignment** (choosing pi so that an explicit transversal information set exists for all
positions) would turn Hall into a deterministic statement. I have no construction.

## 8. Explicit list of gaps

1. `Pr_omega[not Hall(omega)]`: OPEN. This is all of beta that Theorem R does not cover.
2. Theorem T / C require scale-free functionals. For gamma_0 q != 0 only the one-sided bound (*) is proved; it
   uses the known identities as an upper bound b_up on the generic view rank and therefore proves d >= 1 only
   if there are no further identities and delta(T'_{0,x}) is small enough.
3. Rado's theorem (defect form) is cited, not reproved; both inequalities that bracket it are proved here and
   the equality was brute-force checked on 300 toy instances.
4. Fact 1 (degree <= 1 in the scales) is from my reading of `prove_or_verify`; it relies on folds being local
   to L-blocks and on P, M being unions of L-blocks. Not machine-checked and not asserted in the harness.
5. Theorem R is a statement about D_int (scales independent of challenges and positions, uniform nonzero),
   i.e. after the synthesis's game hops; it inherits A1-A3.
6. Nothing here was run on the real protocol. Toys: `la.py`, `lovasz_check.py`, `final_only.py`,
   `class_b_control.py` in `/tmp/claude-0/s/819529963963/scratchpad/beta/`.
7. P1 is proved as stated but is a design proposal: no implementation, no measurement, soundness argued only
   informally ("like a salt").

## 9. Suggested use in the main theorem

Replace hypothesis A5's beta by: **A5' (Hall)** `Pr_omega[not Hall(omega)] <= eps_comb`, and state
`beta <= eps_comb + 2062 (1 + n_un)/(2^128 - 1)`. A5' is strictly cleaner (finite, scale-free, data-free), is
the natural target for a Lean statement of the abstract part (Theorem R is Schwartz-Zippel on a minor of degree
<= 2048; Theorem T's lower bound is one multilinear-coefficient extraction), and makes the harness check
meaningful per omega: a measured full rank at the real scales certifies a_gen(omega). It does not make the
claim proved.
