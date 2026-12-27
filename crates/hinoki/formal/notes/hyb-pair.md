# hyb-pair: the level-0 pair clause and the inner nodes, for a position-free leaf hash

Scope: the HYBRID (level-0 tree unsalted, level-1 tree salted as today), Recovery stand-in
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, 2,048 pad words (and 2,560 where stated), single proof,
honest prover, stock prover path, ideal-hash model (M) of `target100.md` 1.1. Question of this note: the
implemented leaf hash is position-free (`H_L(row)`); the earlier notes (`docs/zk-unsalted.md` 2.7, 4.3
step (b), 4.6; `t100-indep.md` 7; `target100.md` 3) put a *pair clause* into the bad event ("two hidden
rows of one tree have pair rank <= 1") and had no bound for it. What is really needed, and can it be
proved for the level-0 tree?

Read for this note: `target100.md`, `t100-lvl0.md`, `row-condition.md` (all), `t100-indep.md` 6-7, `k0.md`
(0, Lemma 4.4), `docs/zk-unsalted.md` 2-4.6, `formal/HinokiZK/LeafHiding.lean` and `Main.lean` (statements
only), `src/pcs/commitment.rs` l.190-310, 440-470, 580-625, `src/pcs/beep/compact_mask.rs` l.1-112.
No Rust, Lean, doc or repo file was changed. Scripts and logs:
`/tmp/claude-0/s/819529963963/scratchpad/hyb/pair/`.

Status words as in `target100.md`: PROVED, PROVED-MOD (named hypotheses or inherited results), INHERITED,
MEASURED (exact computation at finitely many sample points; in no proof), READ, OPEN.

Notation. F = GF(2^128), rho := 1/(2^128 - 1). Level-0 row x (x in [0, 2^17)): lane l is
m -> sum_a m[16a + l] X_a(alpha_x), alpha_x = from_bits(x), X_a the novel basis, a < 2,048, l < 16.
ev_x := (X_a(alpha_x))_a. m = G r + iota(D), G = G(pi, s) (pad selection pi, scales s). V = the clear
view (1,164 rows), R_x = the 16 lanes of x. For x != y:

    d_x     := rank[VG; R_x G] - rank(VG)                (excess of the row)
    pr_xy   := rank[VG; (R_x + R_y) G] - rank(VG)        (pair rank of the document, 2.6; char 2)
    rho_xy  := rank((R_x + R_y) G)                        (difference rank; NO view)          rho_xy >= pr_xy.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**Not proved, first.**

1. Nothing here touches A4 (clear-view zero knowledge, OPEN), the hybrid's composed two-tier theorem
   (another task; section 6.3 only says how the level-0 hop plugs into it), several proofs under one
   oracle, a prover that chooses its seeds, or BLAKE2s as it is. Everything is in model (M) with A2.
2. Theorem PR (section 3) is PROVED-MOD exactly the hypotheses and inherited results of Theorem L0+
   (`target100.md` 1.1, 4): Theorem F, the matching bound (float summation), Lemma 5.1 / Proposition 4.3
   of `k0.md`, the row and lane tables, dim D1 <= 106, Proposition C, Theorem R+. I re-read the proofs that
   I modify (Lemma 5.2, 2.1, 6.2 of `t100-lvl0.md`) and did not re-derive the others. It has had no review.
3. Theorem PF (section 2) is elementary and complete on paper, but it is PAPER: the Lean development
   bounds the collision count from the pair rank modulo the view (`Main.card_collision_mul_le`); the
   unconditional form used here is not in Lean (the Lean theorem `Main.unsalted_leaf_hiding_weighted`
   leaves the collision count explicit, so nothing in Lean has to change for it to be applied).
4. The model runs (section 4) are evidence only; the model `rkp.c` shares its row builder with `rkx.c` and
   was not compared with the executing prover.

**Proved.**

| statement | status | number |
|---|---|---|
| Reconstruction: the pair clause enters in exactly one place, the distinctness hypothesis of Lemma L5 (hop G_2 -> G_3); it is a collision probability over the pads, NOT a condition given the view | PROVED (section 1) | |
| Lemma C: for fixed (omega, D), Pr_r[X_x = X_y] is 0 or \|F\|^-rho_xy; rho_xy depends on the mixer (pi, s) only; rho_xy >= pr_xy | PROVED | |
| Lemma KP: for EVERY pair x != y of level-0 rows and EVERY pad selection, Pr_s[rho_xy <= k - 1] <= (k rho)^floor(16/k), k = 1..16 | PROVED (code facts READ; all pairs, no positional exception) | rank <= 1: 2^-1016; E\|F\|^-rho_xy <= 2^-886.63 |
| **Theorem PF: with the position-free hash the pair clause is unnecessary.** The collision term of the level-0 hop is delta_0 := Pr[two distinct level-0 rows are equal] | PROVED in (M), A2 (PAPER) | **delta_0 <= 2^-853.6** (salts: 2^-223.0) |
| Theorem PR: Pr[some pair of distinct unopened level-0 rows has pair rank pr_xy <= 1] (the document's clause, restricted to level 0) | PROVED-MOD as Theorem L0+ | <= 2^-114.13 (2,048 pads), <= 2^-114.27 (2,560); the union with the event of Theorem L0+ has the same bound |
| Pair lane lemma: on Sigma* the 16 difference lanes gain >= 15 over nc + O (>= 12 on E_D(x,y)), for every pair, every position set | PROVED (3.1) | |
| Inner nodes: no term in the leaf hop; the Fiat-Shamir term is 17 Q_N / 2^256 per use of L7 (path length), and a simulator that draws inner sibling digests directly pays at most (Q_N + 2^18) 2^18 / 2^256 | PROVED (section 5; PAPER) | |

**Bottom line.** For the hybrid the level-0 leaf hop, outside the bad event
E_0 := {some unopened level-0 row has d_x <= 1} (Pr <= 2^-114.13 + eps_coll, Theorem L0+), costs

    (Q_L + 37) * 131,035 * 2^-256  +  delta_0   <=   (Q_L + 37) 2^-239.0 + 2^-853.6

with the hash exactly as implemented (no position, no level). The first term is what 32-byte salts give
for the same tree (2^17 * 2^-256 per query); the collision term is far below the salted one. **No pair
clause is needed in the bad event, and a position-bound leaf hash is not needed for the hybrid's
tier 2.** It remains a cheap hardening (section 6.2).

---------------------------------------------------------------------------------------------------
## 1. Where the pair clause comes from

### 1.1 The hop

The only step of the proof of Theorem 1 / Theorem 2T that looks at two rows at once is G_2 -> G_3
(document 4.3), which is Lemma L5 (document 4.2; Lean `LeafHiding.leafHiding_abs`):

    | Pr[A^H(z, (H(X_i))_{i in J_H}, ..) = 1] - Pr[A^H(z, (u_i)_{i in J_H}, ..) = 1] |
        <=  (q + |J_S|) sum_{i in J_H} eps_i  +  delta_coll,
    eps_i >= max_sigma Pr[X_i = sigma | z],        delta_coll := Pr[the X_i, i in J_H, are not pairwise distinct].

Its proof fixes the prover randomness, and for randomness with pairwise distinct hidden rows uses the
involution Phi(H, u) = (H with H(X_i) replaced by u_i, (H(X_i))_i). Phi is well defined only if i -> X_i is
injective: if X_i = X_j, the real game shows two EQUAL digests and the ideal game two independent ones,
and no reprogramming of H at the single point X_i = X_j reconciles them. That event is "charged in
full". Two things follow from the hash being position-free:

* (union) a query sigma may equal the row of ANY hidden leaf, so the guess term is the sum over the
  hidden leaves, sum_i eps_i, instead of max_i eps_i (Lemma L5p, position-bound);
* (collision) delta_coll.

Nothing else in the proof involves a pair: L7 (freshness of the transcript points) uses one fixed leaf
j_0 and Lemma K; step (d) uses one class-H leaf; L6 (inner nodes) is post-processing (section 5); the PRG
hop and A4 do not see the hash. Every other hash query "involves the joint distribution of rows" only
through the hit count of L5, which is a union bound over (touched point, hidden leaf) and uses the
MARGINAL guessing bounds eps_i alone (Lean `hit_count`): the touched points of the ideal run are a
function of (z, H, u), independent of X given z.

### 1.2 What the earlier notes required, and why it was more than needed

delta_coll is a probability over the prover's randomness. It is not conditioned on the view. In the Lean
statement it is the count `collCount = #{(D, r) : the hidden rows are not injective}`, explicit in
`Main.unsalted_leaf_hiding` and `unsalted_leaf_hiding_weighted`.

The document (4.3 step (b)) bounded this count through the view: L1' applied to R_x - R_y gives
Pr[X_x = X_y | D, Vm] <= |F|^-pr_xy, hence delta(omega) = sum |F|^-pr_xy, and Good(omega) (resp. E_2^pf) was
defined to contain "pr_xy >= 1 (resp. >= 2) for all same-tree pairs of hidden rows". That is sufficient
but uses a stronger quantity than the hop needs: averaging over the view,

    Pr[X_x = X_y | omega, D] = E[ Pr[X_x = X_y | omega, D, Vm] ]   and   it equals |F|^-rho_xy or 0   (Lemma C),

with rho_xy = rank((R_x + R_y)G) >= pr_xy. The pair rank modulo the view would be needed only for a
statement that is conditional on the VALUE of the clear view; neither Theorem 1 nor Theorem 2T is of
that form (their conditioning event E_2 is a function of the public datum omega).

**Weakest sufficient condition.** For the hop: delta_0 := Pr_{D_int}[X_x = X_y for some pair x != y of
hidden level-0 leaves] is small. Per public datum: delta_0(omega) <= sum_{pairs} |F|^-rho_xy(pi, s). It is
also necessary in the obvious sense: a pair of visible sibling leaf digests of equal rows is detected by
comparing them, and the simulator Pi of the document draws them independently.

**Lemma C (collision law; PROVED).** Fix a public datum omega and data D. For level-0 leaves x != y,
over r uniform on F^2048: X_x + X_y = (R_x + R_y) G r + (R_x + R_y) iota(D) is uniform on a coset of the
image of (R_x + R_y) G, so Pr_r[X_x = X_y] is 0 or |F|^-rho_xy. R_x involves no challenge (the level-0
codeword is the encoding of the masked message; `commitment.rs` `evaluate_rows`), so rho_xy is a function
of (pi, s) only. rho_xy >= pr_xy because rank[A; B] - rank(A) <= rank(B). QED

---------------------------------------------------------------------------------------------------
## 2. The pair clause is unnecessary: Lemma KP and Theorem PF

### 2.1 Code facts (READ)

* `commitment.rs` l.204-219: row at position x, lane l = sum over a of m[16a + l] * weights[a],
  weights = `NovelBasis::at(11, F::from_bits(x))`.
* `commitment.rs` l.262-304: X_a = product over the set bits i of a of S_i; S_i = normalised subspace
  polynomial, zero on from_bits([0, 2^i)), S_i(from_bits(2^i)) = 1; `normalizers[0] = from_bits(1) = 1`, so
  **X_0 = 1 and X_1(alpha) = S_0(alpha) = alpha**.
  CHECKED (`basischeck.py`, own field code): X_1(alpha_x) = from_bits(x) for all 2^17 points; S_i(2^i) = 1.
* `compact_mask.rs` l.47-97: m[p] = r_p for p < 2,048 (= words a < 128, all 16 lanes); m[pos] = D[pos] +
  s(pos) r_{pi(pos)} for the mixed positions; the scales are consecutive 16-byte XOF outputs with zero
  rejected, so in (M) they are independent and uniform on F \ {0}, independent of the index draws that
  give pi, of the pads and of the data (A2; Proposition IND).

### 2.2 Lemma KP

**Lemma KP (difference rank; PROVED).** Let x != y be two level-0 rows (opened or not), pi ANY map from
the mixed positions to the pads, and let the scales be independent and uniform on F \ {0}. Then for
k = 1, .., 16

    Pr_s[ rho_xy <= k - 1 ]  <=  (k rho)^floor(16/k).

In particular Pr_s[rho_xy <= 1] <= (2 rho)^8 < 2^-1016, and

    E_s[ |F|^-rho_xy ]  <=  |F|^-16 + sum_{k=1..16} (k rho)^floor(16/k) |F|^-(k-1)  <  2^-886.63 .

Proof. Put u_a := X_a(alpha_x) + X_a(alpha_y). u_0 = 0 and u_1 = alpha_x + alpha_y = from_bits(x xor y) != 0.
The coefficient of lane l of R_x + R_y at pad p is

    c_{l,p}(s) = [p mod 16 = l] u_{p >> 4} + sum over mixed pos with pos mod 16 = l and pi(pos) = p of s(pos) u_{pos >> 4}.

Split the lanes into g = floor(16/k) disjoint groups L_1, .., L_g of k lanes. Let M_j be the k x k minor on
the lanes of L_j and the pads {16 + l : l in L_j} (word 1). Row l of it involves only the scales of the
mixed positions with pos mod 16 = l, each entry is affine in them, so M_j is a polynomial of total degree
<= k in the scales of the positions with pos mod 16 in L_j; at s = 0 the matrix is u_1 times the identity,
so M_j(0) = u_1^k != 0 and M_j is not the zero polynomial. Schwartz-Zippel on (F \ {0})^n:
Pr[M_j = 0] <= k/(2^128 - 1). The variable sets of different j are disjoint and the scales independent, so
the events {M_j = 0} are independent; rho_xy <= k - 1 forces all of them. The expectation:
|F|^-rho <= |F|^-16 + sum_k 1[rho <= k - 1] |F|^-(k-1). Arithmetic: `pairnumbers.log`. QED

Remarks.
* No positional exception: the proof uses one coordinate (word 1), which is nonzero for every pair of
  distinct points. Word 0, which Lemma K uses for a single row, is useless for a pair (u_0 = 0).
* The difference vector u can be very sparse: for (x, y) = (0, 1) it is the unit vector at word 1 (rows 0
  and 1 are pads in clear: row 0 = (r_0..r_15), row 1 = (r_l + r_{16+l})_l), for (2, 3) it has two nonzero
  entries, for adjacent rows in general exactly the even words vanish (`basischeck.log`). The lemma does
  not care.
* It does not use the law of pi at all (no D_int for pi, no matching, no reserve) and holds for every pad
  count >= 32 (pads 16..31 must exist).
* The same argument with word 0 upgrades Lemma K: Pr_s[rank(R_x G) <= k - 1] <= (k rho)^floor(16/k), so
  2^-k0 <= 2^-886.63 in eps_fs. Not needed anywhere.
* The exponent is a proof artefact (disjoint minors); the true E|F|^-rho is presumably about |F|^-16.
  MEASURED: rho_xy = 16 in every pair of section 4.

### 2.3 Theorem PF

Hypotheses: (M), (A2), (A3-read) as in `target100.md` 1.1; D_int in the sense of Proposition IND (scales
uniform nonzero and independent of the pads and of the data; nothing about pi or the challenges).
Variant: level-0 leaf digest H_L0(row), row = the 256 bytes of the 16 lanes, no position, no level, no
salt; H_L0 is a random function that is evaluated on level-0 rows only (own personalisation), or the
same oracle as the salted level-1 leaves, whose inputs have a different length (32 + 128 bytes) in this
profile.

**Theorem PF (position-free level-0 hop; PROVED in (M), A2; PAPER).** Let E be any event that is a
function of the public datum omega and outside which every unopened level-0 leaf has d_x >= d (for the
hybrid: E_0 := {some unopened level-0 row has d_x <= 1}, d = 2). For a distinguisher that outputs 0 on E
(the D' of Theorem 2T) the hop that replaces the digests of the unopened level-0 leaves by uniform
strings changes the acceptance probability by at most

    (Q_L + 37) * 131,035 * |F|^-d  +  delta_0,
    delta_0 := Pr_{D_int}[ X_x = X_y for some level-0 rows x != y ]  <=  C(2^17, 2) * 2^-886.63  <  2^-853.6 .

No condition on pairs enters E. (Placement in the hybrid: the algorithm A of Lemma L5 must be computable
from the data, the clear view and randomness independent of the pads. So either the digests of the
unopened level-1 leaves have already been replaced by uniform strings by the salted hop, or both trees
are treated in one application of L5 as in section 6.3. That composition is the other task's theorem;
the statement here is about the level-0 leaves.)

Proof. Fix (omega, D) with omega not in E. Every unopened level-0 leaf has d_x >= d >= 1, so all of them
are class H and J_S is the set of the 37 opened leaves. Lemma L5 in the form
`Main.unsalted_leaf_hiding_weighted` (the Lean statement is for a fixed public datum and leaves the
collision count explicit) gives (Q_L + 37) sum_x |F|^-d_x + Pr_r[the hidden rows are not pairwise distinct].
By Lemma C the last term is at most sum_{x != y} |F|^-rho_xy(pi, s). Average over (omega, D) restricted to
omega not in E: the first term is at most (Q_L + 37) 131,035 |F|^-d; the second is at most
E[sum_{pairs} |F|^-rho_xy] over ALL public data (the summand is nonnegative), which by Lemma KP, applied
for each pi with the scales independent of pi, is at most C(2^17, 2) 2^-886.63. On E both games output 0. QED

Variants of the statement, all immediate:
* (event form) E_pair0 := {some pair x != y of level-0 rows has rho_xy <= 1} is a function of the mixer
  alone, Pr[E_pair0] <= C(2^17, 2)(2 rho)^8 < 2^-983, and outside E u E_pair0 the collision term of every
  single public datum is at most C(131,035, 2) 2^-256 < 2^-223.0 (the salted figure for 2^17 leaves).
* (Theorem 1 form) in Theorem 1 and Theorem 2T of the document, for the level-0 tree, delta may be
  replaced by delta_0 and the clause "pr_xy >= 1" (resp. the pair part of E_2^pf) deleted.
* Collision of a hidden row with an OPENED row of the same tree is not a pair event: the opened rows are
  among the |J_S| = 37 touched points of L5 and are paid in the guess term.

What it does not give: a bound conditional on the value of the clear view (for that, Theorem PR); the
level-1 tree unsalted (there the single-row excess already fails, Proposition FL; and Lemma KP's
analogue would have to deal with 8 lanes and the fold, not examined); two profiles whose two trees have
equal row byte lengths.

---------------------------------------------------------------------------------------------------
## 3. The document's pair clause holds anyway for level 0: Theorem PR

This section proves the clause that the earlier notes asked for (pair rank modulo the view >= 2), because
it was asked for and because it is the right statement if one ever wants a bound given the view. It is
NOT used by Theorem PF.

Setting, notation, conditions and inherited results: exactly those of `t100-lvl0.md` sections 1, 4, 5
(T := nc + O, scale-free and free of any row; conditions (N), (A), (B7), (C), (D2), (D3), G_5 != 0,
g' != 0; Sigma* containing all 16 lanes of the words A0 = [0, 62); the 61 slice vectors v_i; eta: F^16 ->
F^15 with kernel F e0; matching deficiency t(pi); p_t its tail).

For unopened level-0 rows x != y let Dl(x,y) := the 16 functionals lane_l(x) + lane_l(y) (type 0, lane
slice ev_x + ev_y in lane l and 0 in the others).

### 3.1 Pair lane lemma

E_D(x,y) := { (ev_x + ev_y) restricted to A0 lies in the span of the v_i restricted to A0 }.

**Lemma 5.2P (PROVED; the proof of Lemma 5.2 of `t100-lvl0.md` with ev_x + ev_y for ev_x).** Assume (N),
(A). Let Lam_xy := {lambda in F^16 : (sum_l lambda_l (lane_l(x) + lane_l(y))) restricted to Sigma* lies in
T restricted to Sigma*}. Then
(i)  outside E_D(x,y): Lam_xy is contained in F e0, dim Lam_xy <= 1;
(ii) always: dim Lam_xy <= 4.
Hence rank((T + Dl(x,y)) restricted to Sigma*) = rank_U(T) + 16 - dim Lam_xy >= rank_U(T) + 15, resp. + 12.

Proof. Let f = sum_l lambda_l (lane_l(x) + lane_l(y)) - tau vanish on Sigma*, tau in T; on the words of A0,
tau = sum_i lam_i (x) v_i + e0 (x) g. Apply eta lane-wise; all 16 lanes of the words of A0 are in Sigma*:

    eta(lambda) (x) (ev_x + ev_y) = sum_i eta(lam_i) (x) v_i      on A0.

(i) If ev_x + ev_y is not in the span of the v_i on A0, eta(lambda) = 0, lambda in F e0 by (N).
(ii) Otherwise ev_x + ev_y = sum_i c_i v_i on A0 with unique c ((A)), and c_i eta(lambda) = eta(lam_i) for
all i. Some challenge index has c_i != 0: the 39 evaluation vectors ev_x, ev_y, ev_p (p opened; x, y
unopened and distinct) at 39 distinct points are independent on a prefix of 62 >= 39 words (deg X_a = a),
so ev_x + ev_y is not in the span of the 37 positional v_i alone. For that i, lambda is in Lambda_i^T + F e0,
of dimension <= 4 (the count of Lemma 5.2 (ii), unchanged). The rank formula: rank(T restricted to Sigma*) =
rank_U(T) is Theorem F applied to T (INHERITED), and the 16 generators of Dl add 16 - dim Lam_xy. QED

Remark (why 62 words suffice for two rows). A joint statement about the 32 lanes of x and y would need
ev_x, ev_y and the 61 v_i independent on A0, 63 vectors on 62 words, which is impossible; the reserve
would have to grow. The difference needs one vector only. The joint excess is not needed by any hop.

### 3.2 E_D for pairs

**Lemma EDP (PROVED-MOD H-ind; the count of `t100-lvl0.md` 2.1).** Condition on the 13 untwisted challenge
values being pairwise distinct and distinct from all 2^17 row points (failure <= 2^-107.30 + 78/2^128,
one event for all pairs). Then for every pair, Pr[E_D(x,y)] <= 2,074/2^128, and

    Pr[E_D(x,y) for some pair of unopened rows] <= C(131,035, 2) * 2,074/2^128 + 2^-107.30 + 78/2^128 < 2^-83.98.

Proof. The 50 untwisted v_i (13 challenge, 37 positional) and ev_x, ev_y are evaluation vectors at 52
distinct points, independent on the prefix a < 62; so the 51 vectors (50 untwisted v_i, ev_x + ev_y) are
independent there. Add the 11 twisted vectors one at a time with Lemma 4.4 of `k0.md` (entries
X_{2^c a}(z), a < 62, pairwise distinct degrees; the span so far has dimension <= 61 < 62): the 62 x 62
determinant is a nonzero polynomial in the 11 twisted points of degree <= 6 * 244 + 5 * 122 = 2,074. QED

2^-83.98 is far above 2^-100, and it does not matter: as in Theorem L0+, E_D(x,y) is not a failure, it
only lowers the gain from 15 to 12 and so occurs multiplied by the matching tail p_11.

### 3.3 Theorem PR

**Theorem PR (PROVED-MOD D_int, H-ind and the inherited results of Theorem L0+).** Recovery stand-in,
2,048 pads.

(a) For every position set, every pi, all scales, every q and gamma_0, and all challenge values
    satisfying (N), (A), (B7), (C), (D2), (D3), G_5 != 0, g' != 0, every pair x != y of unopened level-0
    rows has

        pr_xy >= 16 - dim Lam_xy - t(pi) - delta_s(x,y) - delta_d(x,y),

    dim Lam_xy <= 1 outside E_D(x,y) and <= 4 always; delta_s, delta_d >= 0 the rank losses of Theorem R+
    (for T + Dl(x,y) and the transversal Sigma) and of Proposition C (with nc + Dl(x,y) for N_x), with
    Pr[delta_s(x,y) + delta_d(x,y) >= j | pi] <= C(1192, j) rho^j.

(b) Pr[some pair of distinct unopened level-0 rows has pr_xy <= 1]
       <= 13,768 rho + (1 + 2^-37)( p_14 + sum_{j=1..14} p_{14-j} Q'_j + Pr[E_D pair] p_11 + sum_{j=1..11} p_{11-j} Q'_j )
       <  2^-114.13,
    Q'_j := C(131,035, 2) C(1192, j) rho^j   (Q'_1 = 2^-84.78, Q'_2 = 2^-203.56).

(c) The union of this event with the event of Theorem L0+ (some unopened row has d_x <= 1) has
    probability < 2^-114.13 as well: the challenge event (13,768 rho) and {t >= 14} are the same events in
    both theorems. At 2,560 pads (layout of `target100.md` 1.2): 13,528 rho + .. < 2^-114.27, and no bound
    on E_D pair is needed (p_11 = 2^-146).

Proof. (a) T'' := T + Dl(x,y) is scale-free. With Sigma := Sigma* minus the t unmatched coordinates (free
of x, y):

    rank(T'' on Sigma) >= rank(T'' on Sigma*) - t = rank_U(nc) + 13 + 16 - dim Lam_xy - t     (Lemma 5.2P, Lemma 5.1 of t100-lvl0)
    rank(T'' G(s)) >= rank(T'' on Sigma) - delta_s(x,y)                                         (Theorem R+, k <= 1,179)
    rank((V + Dl(x,y)) G) >= rank(T'' G(s)) - delta_d(x,y)                                      (Proposition C)
    rank(VG) <= rank_U(nc) + 13                                                                 (t100-lvl0 section 4).

Proposition C is stated for N_x = nc + lanes(x); its proof uses of N_x only that R := row space of
N_x G(s) contains nc G and does not involve the 13 scalars d_s, and that
rank((V + lanes)G) = rank(N_x G) + rank(coef G modulo R). All three hold for nc + Dl(x,y). Subtract.
(b) as 6.2 (c) of `t100-lvl0.md` with the union over the C(131,035, 2) pairs in place of the 131,035 rows:
outside the challenge event a pair with pr <= 1 needs t + delta_s + delta_d >= 14, or >= 11 on E_D(x,y).
Every term that carries the union over pairs is multiplied by a matching tail or is of second order:
sum_j p_{14-j} Q'_j = 2^-192.98; E_D branch 2^-164.83 (dominated by p_10 Q'_1; Pr[E_D pair] p_11 = 2^-173.3).
(c) by inspection of the two sums. Arithmetic: `pairnumbers.py`, `pairnumbers.log` (exact rationals; p_t
from the logs of `models/t100/lvl0/mbp_*.log` as floats; where a p_t is not in the log the next smaller t
is used, an upper bound). QED

Without a bound on E_D pair the total at 2,048 pads would be p_11 = 2^-89.3 (as for rows).

Cross-check. The parallel note `hyb-thm.md` (section 7, Proposition PAIR; read after this section was
written, statement and numbers only) derives the same statement independently with the same figures:
Pr[E_0 or E_0^pair] <= 2^-114.131 (2,048 pads), 2^-114.276 (2,560), Q_1^pair = 2^-84.78, E_D pair by a
determinant of degree 2,074. That note keeps E_0^pair in the bad event of the position-free form; by
Theorem PF it can be dropped there and the collision term 2^-223.0 replaced by delta_0.

Consequence: E_2^pf of the document, restricted to the level-0 tree, has the same proved bound as E_2
restricted to it, 2^-114.13. So the earlier formulation is also closed for level 0; Theorem PF makes it
unnecessary.

---------------------------------------------------------------------------------------------------
## 4. Structured pairs, and the model runs

### 4.1 The cases the task names

* **Same fold fibre / coset.** Rows of one octet (x >> 3 equal; the fibre of the level-1 row) or differing
  in one bit. Lemma KP and Lemma 5.2P make no distinction: both need only alpha_x != alpha_y (u_1 != 0,
  resp. 39 distinct points). The fibre structure shows in the JOINT excess: with 6 of the 8 rows of
  octet 0 (or octet 1) opened, the two remaining rows have joint excess 31, not 32 (MEASURED, seeds 202,
  203: pairs (6,7), (14,15)); the missing dimension is the e0-combination that the alias row of the
  level-1 tree ties to the octet. Their pair rank is still 16 and each d_x is 16. The lemma's worst case
  is this direction: Lam_xy = F e0, pair rank on Sigma* >= 15. It is attained, and not rarely: if level-1
  row 0 is opened (probability about 2^-11.2; row 0 or row 1: 2^-10.2), the e0-combination of every level-0
  row of octet 0 is in the view, each of these rows has d_x = 15 and each pair of them pr_xy = 15
  (MEASURED, seed 301). So "pair rank 16 for all pairs" is false with probability about 2^-10; "pair
  rank >= 2" is what Theorem PR proves, with 13 units of slack as for single rows.
* **One row class S.** Outside E_0 no unopened level-0 row is class S (d_x >= 2 for all of them), so the
  case does not occur in the hybrid; an opened row (class S) against a hidden row is the guess term, and
  pr_xy = d_x for y opened. Lemma KP covers all pairs regardless of class.
* **Sibling leaves under an opened authentication path.** The digest of y = p xor 1 (p opened) is shown
  directly. (p, y): guess term, d_y >= 2 by Theorem L0+ (every position set; MEASURED d = 16 for all
  siblings of opened leaves in the random battery, 15 in the clustered special runs: row 37 in run 201,
  rows 807, 1039 in run 211, rows 15, 31, 71 in run 212). Two such siblings
  (y, y'): an ordinary pair of unopened rows; Theorem PF / PR.
* **A challenge point on a row point** (the real sub-events of E_D): d_x drops to 14 (MEASURED, seeds 204,
  206, 207) or 15 (205), the pair rank of that row with every other sampled row stays 16.

### 4.2 The model

`rkp.c` = `models/t100/lvl0/rkx.c` with its row builder unchanged and a new pair section. Per transcript it
builds the echelon form of VG (1,164 rows on the 2,048 pads; a = 1,126 on random transcripts) and of
nc + O on a Sigma*-type column set (all lanes of the words < 62 and one coordinate of every other nonzero
word; 2,946 columns), reduces the 16 lanes of each row of a row set X against both, and for every pair of
X computes

    pr     = rank of the 16 reduced difference lanes on the pads          (= pr_xy)
    joint  = rank of the 32 reduced lanes of x and y                      (joint excess)
    uncond = rank of the 16 raw difference lanes through G                (= rho_xy)
    prU    = rank of the difference lanes modulo nc + O on the column set (the quantity of Lemma 5.2P).

Default row set per transcript (about 120 rows, about 7,000 pairs): a random base b with b xor 2^h for
h = 0..16 and b xor e for e < 16 (adjacent, same octet, same 16-block, one-bit pairs); the siblings
p xor 1 of all 37 opened leaves; the octets of three opened leaves; the rows 0..15 (alias region); 20
random rows; the probe row.

MEASURED (`bat_rand*.log`, `bat_special.log`, `bat_alias.log`, `summary.log`; 42 complete transcripts,
247,634 pairs; the random battery was stopped after 26 of the 50 planned seeds for lack of machine time,
three interrupted runs left a header without results in the logs):

| battery | transcripts | pairs | pr_xy | joint excess | rho_xy | prU |
|---|---|---|---|---|---|---|
| random positions, seeds 101-118, 121-128 (gamma_0 and q random) | 26 | 188,282, of which 648 adjacent, 3,890 same octet, 3,326 same 16-block, 359 one-bit (bit >= 4), 180,059 other; 97,976 involve a sibling of an opened leaf, 46,736 a row < 16 | **16 in all** | 32 in all | 16 in all | 16 in all |
| special (seeds 201-215: clustered positions 0..36; 6 opened in octet 0, in octet 1; a challenge point forced onto a row point in four ways; q = 0; gamma_0 = 0; 128 consecutive rows 1000..1127, 0..127, 65536..65663; 7 of 8 and 15 of 16 opened in a block with the remaining row probed; 13 batching scalars zeroed) | 15 | 59,052 | 16, except 4 pairs with 15 | 30..32 | 16 in all | 15 or 16 |
| level-1 rows 0 and 1 opened, level-0 rows 0..23 probed (seed 301) | 1 | 300 | 15 for all 120 pairs inside [0,16); 16 otherwise | 30, 31, 32 | 16 in all | = pr |

All 3,142 rows of the random battery have d_x = 16. What the special runs show:

* pr_xy = 15 occurs, and only in the form the lemma allows (Lam_xy = F e0): when the e0-combination of
  BOTH rows is in the view. Seed 301: with level-1 row 0 (resp. 1) opened, every level-0 row of octet 0
  (resp. 1) has d_x = 15 (the alias c(P) = b(P)), and every pair inside [0,16) has pr = 15, joint 30. This
  is not rare: Pr[level-1 row 0 or 1 is opened] = 1 - C(65534, 28)/C(65536, 28), about 2^-10.2. Seeds 211, 212:
  the last unopened row of an octet with 7 opened rows, or of a 16-block with 15 opened, has d_x = 15, and
  two such rows have pr = 15. In all these cases prU = pr: the bound "gain >= 15" of Lemma 5.2P (i) is
  attained and nothing else is lost.
* Two unopened rows of an alias octet with 6 opened rows (seeds 202, 203): d = 16 each, pr = 16, joint 31.
* A challenge point on a row point (seeds 204-207): d_x = 14 or 15 for that row (laneU 13 or 14), its pair
  rank with each of the 17 other sampled rows is 16 (prU 15 or 16).
* rho_xy = 16 in every pair, including (0, 1), whose difference is the 16 pads of word 1.
* In no run is pr_xy below 15, against the 2 that the hop would need if it needed the pair rank at all.

These runs test Lemma 5.2P (prU), the chain of Theorem PR (pr >= prU - (losses), with no loss observed)
and Lemma KP (rho) at sample points. They are evidence, not proof.

---------------------------------------------------------------------------------------------------
## 5. Inner nodes of the unsalted tree

The level-0 tree has 2^17 leaves, 2^17 - 1 inner nodes, depth 17; node digest H_N(left || right) under its
own personalisation `HinokiN1`, position-free (`commitment.rs` l.445-456, 591-600). A multiproof for 37
leaves shows at most 434 sibling digests (document 2.4), at heights 0..16; a shown sibling at height h is
the root of a subtree of 2^h leaves none of which is opened (otherwise the node would be on a path and
not shown).

**(a) In the theorem as proved the inner nodes cost nothing in the leaf hop (PROVED; this is L6).** The
simulator Pi and the real prover apply the SAME procedure (build the tree with H_N, emit the multiproof)
to the vector of leaf digests. The hop G_2 -> G_3 compares two leaf-digest vectors against an algorithm A
that includes this procedure; the 2^17 - 1 node hashes are queries to H_N, not to H_L, so they do not
enter the hit count of L5 (which counts H_L points). "Hashes of hashes" are post-processing. A shown
sibling at height h >= 1 is a function of 2^h leaf digests; that the node hash is position-free is
irrelevant here, because nothing is claimed about the node digests beyond what is true of the leaf
digests.

Equal inner digests. With a position-free node hash two inner nodes have equal digests iff their
children pairs are equal (or H_N collides). In the real proof that needs equal leaf rows somewhere below
(two hidden rows equal: delta_0; a hidden row equal to an opened row: guess term), or a digest collision,
at most C(2^18, 2)/2^256 < 2^-221 in both games alike. No new term.

**(b) The Fiat-Shamir term (PROVED; a sharpening of L7, not needed).** L7 walks from the root R_0 to the
leaf j_0: by backward induction, if the digest of the path node at height i is uniform given the
distinguisher's earlier queries, an earlier H_N query equals the input of its parent (which contains that
digest) with probability <= Q_N/2^256, and otherwise the parent's digest is uniform given them. The path
has 17 nodes above the leaf, so the node part of the term is 17 Q_N/2^256 for the level-0 tree; the
document writes N Q_N/2^256 (N < 2^18.6 all nodes), an over-count. The leaf part is Q_L 2^-k0 with Lemma K
(unsalted level-0 leaf j_0), unchanged by the hybrid because every transcript absorbs R_0, the level-0
root.

**(c) If one wants a simulator that does not build the tree (PROVED; PAPER).** Suppose the simulator
draws the shown sibling digests at heights >= 1 as uniform strings instead of hashing 2^h uniform leaf
digests. After the leaf hop (all unopened level-0 leaf digests uniform, independent, never output unless
shown), the two experiments are identical unless the distinguisher makes an H_N query whose input is the
children pair of some node inside a shown sibling subtree while that pair is still unknown to it, or
two node inputs of the tree coincide. A children pair consists of two digests that are uniform given
everything the distinguisher has seen (leaf digests: by the leaf hop; node digests: random-oracle values
at inputs not yet queried, by induction from the leaves), so each query hits a fixed node with
probability <= 2^-256 (in fact 2^-512 while both halves are unseen). With fewer than 2^18 nodes:

    term  <=  Q_N * 2^18 / 2^256  +  C(2^18, 2) / 2^256   <   Q_N 2^-238 + 2^-221 .

This is the same expression as for the salted tree: below the leaves the salts play no role. It is not
needed by Theorem 2T, whose simulator builds the tree (2^17 uniform digests and 2^17 - 1 hashes).

**(d) Domain separation (READ).** Leaf and node hashes have different personalisations, and a node input
is 64 bytes against 256 for a level-0 row, so a row is never a node input. The crate has an unsalted
leaf hasher only under `cfg(test)` (`LEAF_HASHER`, personalisation `HinokiL1`, `commitment.rs` l.451-452);
the hybrid should use a personalisation of its own for the unsalted level-0 leaves. If it reused
`HinokiA1` (the salted leaf), the inputs would still differ in length in this profile (256 bytes against
32 + 128), but not in every profile: 16 L0 = 32 + 16 L1 for lane counts (L0, L1) = (4, 2).

---------------------------------------------------------------------------------------------------
## 6. Final condition, bound, and the recommendation

### 6.1 Clean statement for the level-0 tree of the hybrid

Bad event (tier 1), a function of the public datum, computable from a proof:

    E_0 := { some unopened level-0 row has d_x <= 1 },     Pr_real[E_0] <= 2^-114.13 + eps_coll     (Theorem L0+, Proposition IND).

Nothing about pairs. Outside E_0 (tier 2), for the leaf hash as implemented (position-free, unsalted,
level 0), the leaf hop costs at most

    (Q_L + 37) * 131,035 * 2^-256 + delta_0,       delta_0 <= 2^-853.6          (Theorem PF)

against (Q_L + 37) * 2^17 * 2^-256 + 2^-223.0 for the same tree with 32-byte salts, and
(Q_L + 37) 2^-256 for a position-bound unsalted hash. Inner nodes: no further term in the hop; node
part of eps_fs as in the document (17 Q_N/2^256 would do).

Optional stronger statement, same bad-event bound: outside E_0' := E_0 u {some pair of unopened level-0
rows has pr_xy <= 1}, Pr <= 2^-114.13 (Theorem PR (c)), the collision probability of every pair is at most
2^-256 GIVEN the clear view and the data.

### 6.2 Is a position-bound leaf hash still recommended?

Not required. What it would still buy for the hybrid:
* the factor 131,035 = 2^17.0 in the per-query guess term (2^-256 instead of 2^-239.0 per query); with it
  the unsalted tree would be 17 bits better than the salted one, without it equal;
* the hop becomes the Lean theorem `Main.unsalted_leaf_hiding_position_bound` verbatim (no collision
  count, no Lemma KP on paper);
* robustness outside the scope of this study: several proofs under one oracle (a query can then match a
  hidden row of any proof and any position), profiles whose two trees have rows of equal byte length,
  and any future change that makes two leaves of one tree equal by design.
What it costs: 4 to 12 more input bytes per leaf. A level-0 row is exactly 4 BLAKE2s blocks, so an index
appended to the input costs a fifth compression per leaf (about +25% leaf hashing for 2^17 leaves); an
index placed in the per-leaf parameter block would cost none but gives up the shared initial state.
Neither was measured. Recommendation: a separate personalisation for the unsalted leaf is REQUIRED
(section 5 (d)); position binding is OPTIONAL hardening and no longer a precondition of the two-tier
statement for level 0.

### 6.3 How this plugs into the hybrid's hop (for the task that writes that theorem; not a theorem here)

Lemma L5 is abstract in the hidden "rows" X_i. Take J_H := the unopened leaves of BOTH trees, with
X_i := row_i for level 0 (256 bytes) and X_i := salt_i || row_i for level 1 (160 bytes); J_S := the 65
opened leaves (their salts are in the proof). Then eps_i = |F|^-d_i <= 2^-256 for level 0 outside E_0 and
eps_i = 2^-256 for level 1 (the salt of an unopened leaf is uniform and independent of everything in the
clear view), and the hidden inputs are pairwise distinct unless two level-0 rows collide (delta_0) or two
level-1 salts collide (C(65,508, 2) 2^-256 < 2^-225.0). One application gives

    (Q_L + 65) * 196,543 * 2^-256 + 2^-225.0 + 2^-853.6 ,

with no class-S recomputation for level 1 and no condition on level-1 rows at all. This uses that the
salts are independent of the pads, the data and the mixer (A2-type; the salt seed is one more seed), and
it has not been checked against the code path that derives the salts.

---------------------------------------------------------------------------------------------------
## 7. Computations (all in `/tmp/claude-0/s/819529963963/scratchpad/hyb/pair/`)

| file | content | result |
|---|---|---|
| `basischeck.py`, `.log` | own GF(2^128) code: X_0 = 1, X_1(alpha_x) = from_bits(x) for all 2^17 points; S_i(2^i) = 1; support of ev_x + ev_y for ten pairs | ok; (0,1): one nonzero word; adjacent pairs: half the words |
| `pairnumbers.py`, `.log` | exact rationals: Lemma KP table, delta_0, E_D pair, Theorem PR totals at 2,048 and 2,560 pads, union with L0+ | 2^-886.634; 2^-853.634; 2^-83.983; 2^-114.131; 2^-114.276 |
| `rkp.c` | pair model (see 4.2); build `gcc -O3 -march=native -fopenmp -o rkp rkp.c` | |
| `bat_special.sh`, `.log`; `bat_rand.sh`, `bat_rand*.log`; `bat_alias.log`; `summ.py`, `summary.log` | 15 special configurations, 26 random transcripts, the alias run; aggregation | section 4.2: 247,634 pairs, min pr 15, min rho 16 |

---------------------------------------------------------------------------------------------------
## 8. Gaps

1. Theorem PF and Lemma C are PAPER. A Lean version needs one lemma: collCount * |F|^p <= n_H^2 |Dat x E|
   from p <= rank((A_x - A_y) o G) (it is `Main.card_guess_mul_le` with the zero view), and Lemma KP itself
   (Schwartz-Zippel on (F \ {0})^n for a minor) is outside what the Lean development contains. Not done:
   the task did not allow Lean changes.
2. Theorem PR inherits everything Theorem L0+ inherits and adds no new inherited result; like L0+ it has
   one author and, for this extension, no reviewer. Its 2,560-pad figure relies on the transfer of 7.3 of
   `t100-lvl0.md`.
3. Lemma KP's independence hypothesis (scales uniform nonzero, independent of pads and data) is
   Proposition IND in (M); for a prover that chooses the mixer seed it is false, and such a prover can
   presumably not make rows collide either (it would need rho_xy small, an event of the scales), but
   nothing is proved for chosen seeds.
4. Section 6.3 is a plan for the composed hop, not a proof; the independence of the level-1 salts from
   the rest was not read in the code here.
5. Level 1 unsalted is out of scope; nothing here helps it.
6. The models were not compared with the executing prover; one profile, one data size. The random
   battery has 26 transcripts (planned 50); pairs were sampled (about 7,000 of 2^33 per transcript), so
   "min pr = 15" is a statement about the samples. The pad count 2,560 was not run.
7. The remark on hashing cost in 6.2 is arithmetic on block counts, not a measurement.
