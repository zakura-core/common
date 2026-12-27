# cv-rank: the rank theorem (CV) for the opening view, pinned Recovery, 3,072 pads

Task: attack clear-view zero knowledge (A4) of the SALTED protocol at the real geometry, `PAD_WORDS = 3072`
only; this note is the linear-algebra core: is every pad-free combination of the opening's view rows a
public relation? Nothing under `crates/hinoki/src`, other crates, Lean or docs was changed; nothing
committed. `PAD_WORDS = 3072` exists only in my model (and in the scratch builds of earlier rounds whose
dumps I read). Everything of mine: `/tmp/claude-0/s/819529963963/scratchpad/cv/rank/` (section 12).

Status words. PROVED: complete argument in this note from the stated model. PROVED-MOD: complete except for
the named hypothesis. INHERITED: taken from `r3k-rederive.md` (re-read by me; its numeric hypotheses
re-measured with my own code where said). READ: read in the code. RUN / MEASURED: exact computation on
finitely many transcripts; evidence, used in no proof.

---------------------------------------------------------------------------------------------------
## 0. Verdict

**No violation of (CV) found.** In every exact computation (section 10: 1 transcript of the real prover,
synthetic transcripts with random and with 14 families of adversarial position sets, adversarial pad
selections with up to 8 forced dead words) the left kernel of V G was exactly the public space: the
identities valid for every message plus the one claim relation.

**Not proved / gaps, first.**

G1 (the main gap). The strong bound (2^-110.5) is proved **only for position sets whose positional
   distance d_pos (definition 5.1, a function of the two position sets alone) is at least 7**. I can prove
   d_pos >= 1 for every position set, hence for EVERY position set only the weak bound **2^-15.57**
   (probability over the pad selection that some mixed word has all 16 of its pads in the 973-pad reserve).
   d_pos >= 7 is certified by exact computation for every position set I tried (section 10.3: 8,000 random
   sets, 18 adversarial families; certified values 7 to 11, generic true value about 200). **d_pos = 7 is
   attained** by a constructed position set (5.3: a full 32-coset of level-0 classes plus the 16 lowest
   level-1 positions), so the hypothesis is at its edge; I know of no position set with d_pos < 7, but I
   have NO proof that none exists and NO rigorous bound on the
   probability that a uniformly random position set has d_pos < 7. The exact obstruction is stated in 5.4:
   linear independence of block slices of level-0 and of level-1 positions on arbitrary block subsets; the
   two families are evaluations in two different novel bases (the level-1 code is a fresh code, not the fold
   of the level-0 code), so no Vandermonde argument applies across the families. Within one family I prove
   it (Proposition W, 5.3).
   Consequence for (A4): (CV) with eps = 2^-110.5 is PROVED-MOD "d_pos >= 7 for the sampled positions";
   unconditionally in the positions it is proved with eps = 2^-15.57 only.
G2. All probabilities are in the product experiment of Proposition IND (INHERITED, `t100-indep.md`): pad
   selection pi, scales, positions, field challenges independent; challenges uniform. Not re-derived.
G3. Lemma 5.1, Proposition C, Theorem R+, Lemma P/T, the upper bound 5.1 and the event E_ch of
   `r3k-rederive.md` are INHERITED (I re-read the proofs and found no error; I re-measured their numeric
   hypotheses, section 10.2; I did not re-prove them here). In particular "(D3) is a nonzero polynomial" rests
   on that note's sample-point argument.
G4. The matching tails p_t are float sums (log-sum-exp in long double, every term raised by 2^(1e-6)),
   not exact rational sums; the largest term is checked against exact rationals.
G5. The proof design covers data 30,916 directly; for 34,525 / 51,931 / 62,280 the same proof needs a
   selected block set (section 8); for those sizes only the composition and the matching numbers are done,
   and the end-to-end rank equality is MEASURED; the design itself (matching, Sigma, conditions) was
   exercised by my model only for 30,916.
G6. This note is about the BEEP opening's linear view only (1,438 functionals of the committed message).
   It does not treat the other layers, the Merkle data, nor the passage from "uniform on a public affine
   space" to a simulator in the random-oracle model (programming, adaptivity): that is the rest of (A4).
G7. Nothing is machine-checked.

**Proved (PROVED-MOD G2, G3).** Geometry G16 = `Policy::new(15,[6,8],18,3,30916,Some([14,10]))` with
`PAD_WORDS = 3072`: N = 2^16, 1,438 view rows V (1,424 non-coefficient rows "nc" + 14 fold coefficients),
G the pad embedding, U the 34,048 coordinates outside the zero region.

Theorem CV-rank (section 7). For every pair of position sets with d_pos >= d (1 <= d <= 8), in the product
experiment,

    Pr[ rank(V G) != rank_U(nc) + 13 ]  <=  (24,305 + 2,508 + 443 (352 + d) + 1,437 + 13) / (2^128 - 1)
                                             + (1 + 2^-37.5) p_d ,

    d            1        2        3        4        5        6         7         8
    log2 p_d    -15.574  -32.190  -49.387  -66.998  -84.930  -103.126  -121.544  -140.156
    log2 bound  -15.574  -32.190  -49.387  -66.998  -84.930  -103.117  -110.484  -110.482

and on the complement: rank(V G) = rank_U(V) - 1, the left kernel of V G is
`leftker_U(nc) (+) F lambda_claim` (every pad-free combination of view rows is an identity valid for every
message, or the claim relation), and V m is uniform on the public affine space
{ y : kappa . y = 0 for kappa in leftker_U(nc), lambda_claim . y = c_ext * target }.
Exact numbers for generic positions (identities PROVED, their completeness MEASURED on every transcript):
rank_U(nc) = 1,145, rank_U(V) = 1,159, rank(V G) = 1,158; public relations 279 + 1 (246 final words of the
zero region, 28 level-1 rows against final words, 5 fold-6 DEEP pairs against final words; the claim).

Margin (section 9). By counting, (CV) must fail only when rank_U(V) - 1 > 3,072; the view uses 1,158 of
3,072 pad dimensions (1,403 for the largest data size). `Policy::new` enforces `view_count() <= PAD_WORDS`,
i.e. 1,410 wire elements <= 3,072, a necessary condition with 1,662 elements to spare; it enforces nothing
that implies (CV).

---------------------------------------------------------------------------------------------------
## 1. Setting and the exact statement

Geometry, layout, mixer, trees, basis: as in `r3k-rederive.md` section 1 (READ again in
`pcs/beep/mod.rs` l.79-135, l.143-163, l.769-1005, `pcs/commitment.rs` l.262-303, `compact_mask.rs`).
In short: message index j = 128 k + 16 l' + l (block k < 512, level-1 lane l' < 8, level-0 lane l < 16), word
a = 8k + l'. Pads P = [0, 3072) (blocks [0,24), words [0,192)); zero region blocks [24, kb); mixed blocks
[kb, 512), kb = first_block/128 = 270 for 30,916 data words (B = 242 mixed blocks, 1,936 mixed words);
U = P u M, |U| = 34,048. m = iota(D) + G r, (G r)[j] = r_j on P, s(j) r_{pi(j)} on M; pi maps each of the 128
final lanes injectively into its 3,048 candidate pads (pad mod 128 != lane). Cluster of pad rho =
{rho} u pi^-1(rho). Novel basis X_n = prod_{b in bits(n)} S_b, S_b the normalised subspace polynomial of
span(1, x, .., x^(b-1)) in GF(2^128) = F_2[x]/(x^128 + x^7 + x^2 + x + 1); S_b(from_bits(q)) = 0 iff q < 2^b.
Level-0 row p: lanes sum_a m[16a + l] X_a(alpha_p), alpha_p = from_bits(p), p < 2^18. Level-1 row q: lanes
sum_k m_4[8k + l'] X_k(beta_q), beta_q = from_bits(q), q < 2^17 (`basis.at(log, F::from_bits(i))`, l.936,
l.955, l.993: the SAME basis object at both levels; the level-1 code is a fresh code on m_4).

**The view** (re-derived from `prove_or_verify`; my row model `cv.c` agrees with the executing prover on all
1,438 x 3,072 entries of V G for the real transcript of seed 7101, section 10.1). 1,438 linear functionals of m:

| rows | number | weight at (k, l', l), a = 8k + l' |
|---|---|---|
| header binding values, point z | 2 | z^l X_a(z^16) |
| DEEP pairs of fold 0 (6 points), b = 0/1 | 12 | [l mod 2 = b] z^(l >> 1) X_a(z^8) |
| DEEP pairs of folds 1, 2, 3 (6, 6, 5 points) | 34 | eq_f(l mod 2^f) [bit_f(l) = b] X_{l >> (f+1)}(z) X_{2^(3-f) a}(z) |
| fold coefficients c0_f, c1_f, f = 0..6 | 14 | pairings of m_f with the running weight vector w_f |
| level-1 pin values | 2 | e0(l) X_a(z) |
| opened level-0 rows | 38 x 16 = 608 | [l = l0] X_a(alpha_p) |
| DEEP pairs of folds 4, 5, 6 (5, 5, 5 points) | 30 | e0(l) eq'_{f-4}(l' mod 2^(f-4)) [bit_{f-4}(l') = b] X_{l' >> (f-3)}(z) X_{2^(6-f) k}(z) |
| final message | 512 | e0(l) e1(l') [k = k0] |
| opened level-1 rows | 28 x 8 = 224 (7 per row on the wire, the eighth reconstructed) | e0(l) [l' = l'0] X_k(beta_q) |

e0 = eps_0 (x) .. (x) eps_3, e1 = eps_4 (x) eps_5 (x) eps_6, eps_g = (1 + x_g, x_g). Everything else on the wire is
not a linear function of m (nonces, level-1 root, siblings, salts). `view_count()` = 1,410 = 1,438 - 28.

**(CV), exact form.** V := the 1,438 x N matrix of the rows, V_U its restriction to U. The view of an honest
proof is V m = V iota(D) + (V G) r with r uniform on F^3072 (for a fixed public datum). So it is uniform on
V iota(D) + col(V G), and col(V G) is the annihilator of K := leftker(V G). For lambda in K,
lambda . (V m) = (lambda V) . iota(D): a deterministic function of the data. (CV) says that this function is
public for every lambda in K:

    (CV)   K = K_id (+) F lambda_claim ,   K_id := leftker(V_U) restricted to combinations of nc rows,

where lambda_claim is the verifier's own final check (below). Equivalently rank(V G) = rank_U(nc) + 13.

**Upper bound and the claim relation** (INHERITED 5.1 of `r3k-rederive.md`; all challenge values). With
L_f := <m_f, w_f>: c0_f + x_f (L_f + (x_f + 1) c1_f) = <m_{f+1}, bind w_f>, L_{f+1} = G_f (that) + (nc rows),
L_0 = gamma_0 <ext_s(q), m> + (2 header rows), <m_7, w_7> = (final words). Hence there is lambda_claim with
coefficient 1 on c0_6, supported on c0_6, the other 13 coefficient rows and nc rows, such that
lambda_claim V = c_ext * ext_s(q) on F^N, c_ext := gamma_0 g' prod_f G_f (a public scalar), and
ext_s(q) G = 0, <ext_s(q), iota(D)> = <q, D> = target (the public claim). So
rank(V G) <= rank_U(nc) + 13 always, lambda_claim is in K, and K contains K_id (+) F lambda_claim, of dimension
(1,424 - rank_U(nc)) + 1 = 1,438 - (rank_U(nc) + 13). Therefore:

    rank(V G) = rank_U(nc) + 13   <=>   K = K_id (+) F lambda_claim   <=>   (CV),

and then for lambda = kappa + c lambda_claim: lambda . (V m) = c c_ext target. (If c_ext = 0 the relation is an
identity for every message; nothing changes.) Also then rank_U(V) = rank_U(nc) + 14 if q != 0 on the data
(the claim relation is not an identity), i.e. rank(V G) = rank_U(V) - 1.

**Identities valid for every message** (PROVED; they bound rank_U(nc) from above and are the generic K_id):
* (Z) final word k, 24 <= k < kb: zero on U (m_7[k] = 0 for every honest message). kb - 24 = 246.
* (L1) for each opened level-1 row q: sum_{l'} e1[l'] (lane l') = sum_k X_k(beta_q) (final word k). 28.
* (D6) for each fold-6 DEEP point z: (1 + x_6)(even row) + x_6 (odd row) = sum_k X_k(z) (final word k). 5.
  (Weights: e0 (l) eq'_2(l' mod 4) eps_6(bit_2 l') X_k(z) = e0(l) e1(l') X_k(z).)
They are independent in leftker (each involves a private row). So rank_U(nc) <= 1,424 - 279 = 1,145 for
kb = 270, for all challenges and positions. MEASURED: equality for every random position set; strictly
smaller for position sets with low or aliased positions (section 10.2: e.g. 1,079 for the 38 + 28 lowest
positions); the extra identities are then again identities valid for every message, and (CV) is stated
with rank_U(nc), whatever it is.

---------------------------------------------------------------------------------------------------
## 2. The chain (what is inherited, what is new)

T := span(nc) + span{O_s : s in S*} (13 chosen sources; `r3k-rederive.md` section 2), scale-free.

    rank(V G) <= rank_U(nc) + 13                                (inherited 5.1; always)
    rank(V G) >= rank(T G) - delta_d                            (inherited Proposition C, with R = row space of nc G)
    rank(T G) >= rank(T restricted to Sigma) - delta_s          (inherited Theorem R+, Sigma a partial transversal)
    rank(T restricted to Sigma) = rank_U(T)                     (NEW: Theorem M, sections 3-6)
    rank_U(T) = rank_U(nc) + 13                                 (inherited Lemma 5.1; (A), (B7), (C))

The earlier rounds needed the third and fourth line only up to a loss t(pi) (they had 12 units of slack for
the event "some unopened row has excess <= 1"). The rank theorem has **zero slack**: one lost unit is a
pad-free combination that is not accounted for. Their Sigma* loses one unit with probability 2^-14.4 (one
dead word), and with a rigid reserve of about 1,000 pads a mixed word that the design cannot do without is lost with
probability about (1/3)^16 = 2^-25 (all its 16 pads in the reserve), so any design with hundreds of
indispensable words fails with probability about 2^-15. Theorem M therefore (i) covers ALL mixed
words, so that no particular word is indispensable, and (ii) shows that up to d_pos - 1 uncovered words are
harmless, by a distance property of the positional block slices.

Proposition C in the form used: fix everything but the 13 chosen scalars, outside E_ch. R := row space of
nc G, I a maximal subset of S* with (O_s G)_{s in I} independent modulo R, so |I| = rank(T G) - dim R. The
proof of Proposition C gives rank(coef G mod R) >= |I| - delta_d with Pr[delta_d >= b] <= C(13,b) 2^(-128 b),
and rank(V G) = dim R + rank(coef G mod R).

---------------------------------------------------------------------------------------------------
## 3. Theorem M, stage 1 (lanes): the reserve

Slice vectors (functions of the word a), `r3k-rederive.md` section 3: 38 positional ev_p = (X_a(alpha_p))_a;
25 challenge: header (2) X_a(z^16), fold 0 (6) X_a(z^8), fold 1 (6) X_{4a}(z), fold 2 (6) X_{2a}(z), fold 3
(5) X_a(z). D := their span. Every type-0 generator of T (header rows, DEEP rows of folds 0..3, opened
level-0 lanes, O_s of level <= 3) is (lane vector in F^16) (x) (slice vector); all other generators are
e0 (x) (functional of m_4). The lane vectors of a fold-3 point lie in eps_0 (x) eps_1 (x) eps_2 (x) F^2.

eta : F^16 -> F^15, eta(mu)_l := e0[0] mu_l + e0[l] mu_0 (l = 1..15); ker eta = F e0 under (N).

**Observation (fold-3 lanes).** If mu = E (x) y, E = eps_0 (x) eps_1 (x) eps_2, y in F^2, then eta(mu)_l = 0 for
l = 1..7. (e0 = E (x) eps_3; for l < 8: e0[0] mu_l + e0[l] mu_0 = E[0] eps_3[0] E[l] y_0 + E[l] eps_3[0] E[0] y_0 = 0.)

**Conditions.** (N), (A) as in `r3k-rederive.md` ((A): the 63 slice vectors are independent on the words
[0,63)). New:

* (A7) the 58 slice vectors other than the 5 fold-3 ones are independent on the words [0, 58).

(A7) is a nonzero polynomial condition for every position set: the 38 positional columns are independent
on [0,38) (deg X_a = a, distinct points); add the 20 challenge columns one at a time with Lemma 4.4
(entries of pairwise distinct degrees; span so far of dimension <= 57 < 58). (A7) depends on the header
points through zeta = z^16 and on the fold-0 points through z^8 (uniform, Frobenius is a bijection); in
these variables the degree is <= 57 (2 + 6 + 6*4 + 6*2) = **2,508**.

**Reserve.** R0 := { 16a + l : a < 63, l in {0, 8, .., 15} } u { 16a + l : a < 58, 1 <= l <= 7 }: 63*9 + 58*7 =
**973 pads**, each its own cluster.

**Lemma S1** (PROVED). Assume (N), (A), (A7). If f in T vanishes on R0 then f = e0 (x) g on U for a
functional g of m_4, and g(a) = 0 for the words a < 63.

Proof. f = sum_p lam_p (x) ev_p + sum_i tau_i (x) v_i + e0 (x) g1 on U (lam_p, tau_i in F^16; tau_i in
E (x) F^2 for the fold-3 points). For a word a with (a,0), (a,l) in R0:
0 = e0[0] f(a,l) + e0[l] f(a,0) = sum_p eta(lam_p)_l ev_p(a) + sum_i eta(tau_i)_l v_i(a). For l in 1..7 this holds
for a < 58 and the fold-3 terms vanish (Observation): (A7) gives eta(lam_p)_l = 0 and eta(tau_i)_l = 0 for
the 20 other challenge points. For l in 8..15 it holds for a < 63: (A) gives eta(.)_l = 0 for all 63. So
eta(lam_p) = 0, eta(tau_i) = 0 for all, i.e. lam_p = t_p e0, tau_i = t_i e0, and f = e0 (x) g with
g = sum_p t_p ev_p + sum_i t_i v_i + g1. For a < 63: f(a,0) = e0[0] g(a) = 0. QED

The 35 pads (a, l), 58 <= a < 63, 1 <= l <= 7, are not in the reserve; they are what makes the matching of
section 4 possible at all (973 + 129 + 1,936 = 3,038 <= 3,072; with the full words [0,63) it would be 3,073).

---------------------------------------------------------------------------------------------------
## 4. Theorem M, the matching design (data 30,916: all mixed words)

Bipartite graph H(pi). Left: the 129 pad words a in [63,192) and the 1,936 mixed words (2,065 vertices).
Right: the 2,099 pads outside R0. A pad word is joined to its own 16 pads; a mixed word a to pi(16a + l),
l < 16, when that pad is not in R0 (its 16 coordinates lie in 16 distinct final lanes).

The pad words alone can be matched (private pads). The left sets saturated by matchings are the
independent sets of a matroid, so there is a maximum matching saturating every pad word; fix one.
t(pi) := number of unmatched (mixed) words = the deficiency of H(pi). "Dead word": a mixed word all of whose
16 pads lie in R0 (an isolated left vertex).

Sigma(pi) := R0 u {the matched pad of each pad word} u {the matched coordinate 16a + l of each matched mixed
word}. It has 3,038 - t coordinates in pairwise distinct clusters, none of them twice a reserve cluster: a
partial transversal. A word is "covered" if one of its coordinates is in Sigma: all 192 pad words (words
< 63 through lane 0), all matched mixed words.

**Tail of the deficiency** (PROVED for the ideal law of pi; same argument as `r3k-rederive.md` 9.2,
re-derived for this graph). Deficiency >= t iff some left set S has |N(S)| <= |S| - t; an inclusion-minimal
one has |N(S)| = |S| - t and every vertex of N(S) has >= 2 neighbours in S. Let S have i pad words and j
mixed words, T := N(S), tau := |T| = i + j - t. Then T contains the 16 i own pads, all 16 j coordinates of the
mixed words land in R0 u T, and counting adjacencies 2 tau - 16 i <= 16 j. In one final lane the at most 242
coordinates of S receive a uniform injection into 3,048 candidates of which at most 966 + tau are in R0 u T
(R0 has 973 pads, 7 or 8 of them in each residue class mod 128, so at most 966 candidates of a lane are
reserved), independently across lanes, and prod_{c<m} (s - c)/(n - c) <= (s/n)^m. So

    Pr[t(pi) >= t] <= p_t := sum over 0 <= i <= 129, 0 <= j <= 1,936, (i,j) != 0, 16 i <= tau <= 2,099, 2 tau - 16 i <= 16 j
                         of  C(129, i) C(1,936, j) C(2,099 - 16 i, tau - 16 i) min(1, ((966 + tau)/3,048)^(16 j)).

Numbers (`match.py`, `match3.c`; two independent implementations agree to 4 decimals; G4):

    t           1        2        3        4        5        6         7         8         9         10
    log2 p_t   -15.5741 -32.1904 -49.3873 -66.9980 -84.9303 -103.1259 -121.5442 -140.1557 -158.9377 -177.8723

The largest term is always "t dead words" (i = 0, tau = 0): C(1,936, t) (966/3,048)^(16 t), exact rationals
2^-15.6054 (t = 1), 2^-121.5528 (t = 7); it is 98% of p_t. Real law of the mixer: factor <= 1 + 2^-37.5
(`r3k-rederive.md` 1.3).

---------------------------------------------------------------------------------------------------
## 5. Theorem M, stage 2 (blocks): the positional distance

### 5.1 Block slices and d_pos

Functions of the block k in K_U = [0,24) u [kb,512):
* 42 challenge block slices b_i(k) = X_{c_i k}(zeta_i): header (2; zeta = z^16, c = 8), fold 0 (6; zeta = z^8,
  c = 8), fold 1 (6; c = 32), fold 2 (6; c = 16), fold 3 (5; c = 8), level-1 pins (2; c = 8), fold 4 (5; c = 4),
  fold 5 (5; c = 2), fold 6 (5; c = 1). Sum of the c_i: 16 + 48 + 192 + 96 + 40 + 16 + 20 + 10 + 5 = **443**.
* 66 positional: V'_p(k) := X_{8k}(alpha_p) (38, level 0) and V_q(k) := X_k(beta_q) (28, level 1).
  P := their span, as functions on K_U.

For every g arising in Lemma S1 (PROVED; `r3k-rederive.md` section 3, re-derived): for each lane l',

    g(8k + l') = sum_{i <= 42} tau_i[l'] b_i(k) + pos_{l'}(k) + e1[l'] h(k),      pos_{l'} in P, tau_i in F^8, h in F^(K_U).

(u in D: X_{c(8k + l')} = X_{c l'} X_{8ck}, disjoint bits, so every word slice is (lane' factor)(l') times its
block slice; the type-1 generators: pins, DEEP rows of folds 4..6, O_s of levels 4, 5, opened level-1 lanes
[l' = l'0] V_q(k); final words e1 (x) delta_k.)

**Definition (positional distance).** d_pos := min { |B| : B a set of mixed blocks such that some e in P is
nonzero on K_U and zero on K_U \ B } (the least number of mixed blocks that can carry the whole support of a
nonzero element of P; infinity if there is none, e.g. when all positions are low). It depends on the
38 + 28 positions and on kb only (not on challenges, pi, scales). d_pos >= 1 trivially. Equivalently: for
every set B of fewer than d_pos mixed blocks, the restriction P -> F^(K_U \ B) is injective.

### 5.2 Stage 2

**(B\*)(S')** for a set S' of 108 blocks of K_U: the 42 challenge block slices are linearly independent
modulo P on S'. For every S' and every position set this is a nonzero polynomial condition in the 42 points:
add the 42 slices one at a time to P restricted to S' with Lemma 4.4 (entries X_{c_i k}(zeta_i), k in S':
nonzero polynomials of pairwise distinct degrees c_i k; span so far of dimension <= 66 + 41 = 107 < 108).
Degree <= 443 max(S'). Given S' (and the positions) the 42 points are uniform and independent, so
Pr[not (B*)(S')] <= 443 max(S') / 2^128.

**Theorem M** (PROVED). G16, data 30,916. Assume (N), (A), (A7). Let t(pi) < min(d_pos, 8), let B be the set
of (mixed) blocks containing an unmatched word, S := K_U \ B, S' := [0,24) u (the 84 smallest blocks of
S n [kb,512)), and assume (B*)(S'). Then every f in T vanishing on Sigma(pi) vanishes on U:
rank(T restricted to Sigma(pi)) = rank_U(T).

Proof. Lemma S1: f = e0 (x) g, and g vanishes on every covered word (e0 has no zero entry): on all 8 words
of every block of S, and on at least one word of every block of K_U (t < 8). Let psi be a functional on F^8
with psi(e1) = 0. Applying psi over the lanes l' of each block of S (all 8 words covered):

    0 = sum_i psi(tau_i) b_i(k) + e_psi(k)   for k in S,      e_psi := sum_{l'} psi_{l'} pos_{l'} in P.

S' is contained in S, so (B*)(S') gives psi(tau_i) = 0 for all i, and then e_psi = 0 on S = K_U \ B with
|B| <= t < d_pos, so e_psi = 0 on K_U. Hence (psi (x) id) g = 0 on K_U for every psi orthogonal to e1: for
each block k of K_U, g(k, .) is a multiple of e1; it vanishes at a covered word and e1 has no zero entry
((N)), so g(k, .) = 0. QED

max(S') <= kb + 83 + t <= 352 + d when t < d (kb = 270), so the degree in (B*) is <= 443 (352 + d).
S' is a function of (pi, positions): the challenge points are independent of it, so one polynomial
condition suffices (no union over block sets).

### 5.3 What is proved about d_pos

**Proposition W (one family; PROVED, kb = 270).** If e = sum_q c_q V_q (level-1 slices alone) is not
identically zero on the mixed blocks, then e is nonzero on at least 7 mixed blocks, one in each window
W_u := 256 + 32u + [0, 28), u = 1..7. If e = sum_p c_p V'_p (level-0 slices alone) is not identically zero
on the mixed blocks, it is nonzero on at least 3 of them, one in each window 256 + 64u + [0, 38), u = 1, 2, 3.

Proof. For k = 256 + 32u + k'', k'' < 32: V_q(k) = S_8(beta_q) X_{32u}(beta_q) X_{k''}(beta_q). For q < 256 this is 0
on all mixed blocks. For q >= 256 the multiplier S_8 X_{32u} is nonzero (S_b(beta_q) != 0 iff q >= 2^b, b <= 8).
The vectors (X_{k''}(beta_q))_{k'' < 28} at <= 28 distinct points are independent (deg X_{k''} = k''). So if e
vanishes on W_u, then c_q = 0 for all q >= 256 and e vanishes on all mixed blocks. Level 0: V'_p(k) =
X_{8k}(alpha_p) is, in k, the novel-basis evaluation for the tower S_{b+3}, at the point S_3(alpha_p)
(distinct for distinct p >> 3; equal slices for equal p >> 3), nonzero multipliers iff p >= 2^11. QED

So elements of P supported on <= 6 mixed blocks cannot be pure level-1 combinations, nor (<= 2 blocks) pure
level-0 combinations.

Structured position sets do lower d_pos far below the generic value (about 201 = 242 - 42 + 1 for an
MDS-like code of dimension rank(P) - 24 = 42 on 242 blocks). Example (PROVED upper bound d_pos <= 16):
level-1 positions = 7 of the 8 cosets q0 + 4c + [0,4) of one 32-coset, q0 >= 256 (28 positions). Then
V_q(k) = w_q(k mod 4) v_c(k >> 2); the four points of a coset span all of F^4 in k mod 4; the 6 conditions
"zero on the pad blocks" (k >> 2 < 6) leave one combination kappa of the 7 cosets, and sum_c kappa_c v_c(k >> 2)
is a common nonzero factor times the value at (k >> 2) mod 8 of a function that vanishes for 0..5: support
(k >> 2) mod 8 in {6, 7}, one value of k mod 4: 2 blocks in each of the 8 windows [256 + 32u, 256 + 32u + 32),
16 mixed blocks. (Both remaining values are nonzero: the top Lagrange coefficients; so the support is
exactly 16 for this element.) My certificate (5.5) certifies d_pos >= 7 or 8 for this family (10.3), so it is
inside the scope of the strong bound.

Sharper example, **d_pos = 7 exactly** (upper bound PROVED, lower bound by certificate, 10.3): level-0
positions containing a full 32-coset of classes p >> 3 (32 of the 38 positions; classes >= 2^8), level-1
positions containing q = 0..15. V'_p(k) = w_p(k mod 32) v(k >> 5) with a common v on the coset (the
multiplier S_{b+3} factors), and the 32 points span all functions of k mod 32: P contains
delta_{kappa0}(k mod 32) v(k >> 5) for each kappa0. Its support in K_U: the pad block kappa0 (if kappa0 < 24;
cancelled by the level-1 slices q < 16, which span all functions supported on blocks < 16, if
kappa0 < 16) and the mixed blocks kappa0 + 32 h >= 270: 7 blocks for kappa0 <= 13 (h = 9..15), 8 for
kappa0 >= 14. Without the low level-1 positions: 8 blocks (kappa0 >= 24). The value 7 comes from
kb = 270 = 256 + 14; for the larger data sizes the same family gives 8 (34,525: kb = 242), 12 to 13
(51,931) and 15 to 16 (62,280) blocks.

### 5.4 The obstruction (why "for every position set" stops at d_pos >= 1)

d_pos >= 7 needs: no combination of level-0 slices X_{8k}(alpha_p) and level-1 slices X_k(beta_q) together is
supported on <= 6 mixed blocks. In k, the first family is a polynomial evaluation in the basis built from
S_3, S_4, .. and the second in the basis built from S_0, S_1, ..; hinoki's basis is the monomial-basis
tower (S_b vanishes on span(1, x, .., x^(b-1))), not a Cantor tower, so S_{b+3}(alpha_p) is not S_b of a
domain point and the two families are not evaluations of one polynomial basis. A dependency between the
two families on a block set is a system of GF(2^128)-equations in which the positions are the only freedom
(2^1,160 position pairs); by counting (66 unknown coefficients, >= 236 equations on 242 - 6 mixed blocks)
none should exist except where both sides vanish structurally (low positions: p < 2^11, q < 256, which
vanish on all mixed blocks and do not enter d_pos), but I have no proof. What I tried: (a) windows: works
inside one family only; (b) the lane structure (the level-0 folds enter g with the rank-one lane vector
(X_{l'}(alpha_p))_{l'}): it reduces "supported on <= 5 blocks" to the absence of relations sum_p c_p V'_p in
span{V_q} on ALL of K_U plus a finite ratio check, i.e. to cross-family independence on the full block set,
still unproved; (c) exhaustive search is impossible (the property quantifies over all position sets).
Hence gap G1. The property is decidable for a given position set, and cheaply certifiable (5.5).

What a violation would need, and its probability (see also 10.4, where the configuration was forced and
(CV) still held): a position set with d_pos = d' < 7 does not by itself
break (CV); the proof then only gives 2^(-15.6 d') (d' dead words inside the support of a short positional
codeword are needed), and a real failure needs in addition that the unlucky words carry such a codeword.
For d_pos >= 1 (always) the bound is 2^-15.57.

### 5.5 Certificate for d_pos > tau (exact, per position set)

Split the mixed blocks into 11 consecutive groups (22 blocks each for B = 242). If for every choice of tau
groups, rank(P restricted to K_U minus these groups) = rank(P restricted to K_U), then no nonzero element
of P is supported inside tau groups, in particular none on tau blocks: d_pos >= tau + 1. C(11, tau) exact rank
computations of a 66 x (<= 266) matrix (`cv.c`, `pos_cert`). Results: section 10.3.

---------------------------------------------------------------------------------------------------
## 6. Scales

Sigma(pi) is a partial transversal and a function of (pi, positions); T does not depend on the scales.
Theorem R+ (inherited) with k = rank(T restricted to Sigma) = rank_U(T) <= 1,437:
Pr[rank(T G) < rank(T restricted to Sigma) | pi, positions, challenges] <= 1,437/(2^128 - 1).

---------------------------------------------------------------------------------------------------
## 7. Theorem CV-rank

**Theorem CV-rank (G16, data 30,916, 3,072 pads; PROVED-MOD G2, G3).** Fix the two position sets, and let
1 <= d <= min(d_pos, 8). In the product experiment (pi with the law of `Layout::visit`, scales uniform
nonzero, the 138 field challenges uniform, x_0 != 0; all independent),

    Pr[ rank(V G) != rank_U(nc) + 13 ]
        <= ( c_E + 2,508 + 443 (352 + d) + 1,437 ) / (2^128 - 1) + 13 / 2^128 + (1 + 2^-37.5) p_d ,

c_E = 24,305 (the constant of E_ch of `r3k-rederive.md` with its substitution 6.3; 28,769 without).
On the complement: (CV) of section 1 holds, rank(V G) = rank_U(nc) + 13, and the view V m is uniform on the
affine space { y in F^1438 : kappa . y = 0 (kappa in leftker_U(nc)), lambda_claim . y = c_ext target }, which is
determined by the public datum (challenges, positions, pi, scales, q, target).

Proof. Bad events: E_ch (inherited: (N), (A), (B7), (C), (D2), (D3), G_5 != 0, g' != 0), not (A7), {t(pi) >= d},
not (B*)(S'(pi)) on {t(pi) < d}, delta_s >= 1, delta_d >= 1. Outside them the chain of section 2 holds with
equality: Theorem M applies (t < d <= min(d_pos, 8)). Probabilities: E_ch <= c_E rho; (A7) <= 2,508/2^128;
t(pi) >= d: (1 + 2^-37.5) p_d, pi independent of the rest; (B*): conditionally on (pi, positions),
<= 443 (352 + d)/2^128; delta_s: section 6, conditionally on (pi, positions, challenges); delta_d:
Proposition C, conditionally on everything but the 13 chosen scalars, outside E_ch (which does not involve
them). QED

Numbers (exact rationals for the challenge part, `nums` in section 12):

| d | challenge + scale constant | log2 | log2 p_d | log2 bound |
|---|---|---|---|---|
| 1 (every position set) | 184,642 | -110.506 | -15.574 | **-15.574** |
| 2 | 185,085 | -110.502 | -32.190 | -32.190 |
| 3 | 185,528 | -110.499 | -49.387 | -49.387 |
| 4 | 185,971 | -110.495 | -66.998 | -66.998 |
| 5 | 186,414 | -110.492 | -84.930 | -84.930 |
| 6 | 186,857 | -110.488 | -103.126 | -103.117 |
| 7 | 187,300 | -110.485 | -121.544 | **-110.484** |
| 8 | 187,743 | -110.482 | -140.156 | -110.482 |

(with c_E = 28,769: -110.450 for d = 7.) The strong line is 2.7 bits weaker than the tier-1 bound 2^-113.19
of `real3072.md`: the cost is (B*), 42 block slices on 108 blocks that must reach block 353 + d because the
zero region separates the 24 pad blocks from the mixed blocks (fold 1 alone, c = 32, is 43% of it).

Remarks.
1. The statement is per position set; no property of the position sets other than d_pos is used, and the
   probability is over (pi, scales, challenges) only.
2. For the honest prover add eps_coll of Proposition IND (inherited).
3. The bound does not depend on q or target. q = 0 is allowed.
4. A flexible reserve (only the 608 pads of the words [0,38) are rigid: the positional Vandermonde needs an
   initial segment; the challenge slices can be pinned on any words by Lemma 4.4) would improve the
   every-position-set line from 2^-15.6 to about 2^-26 (1,936 (600/3,048)^16). Not done; it does not
   close G1.

---------------------------------------------------------------------------------------------------
## 8. The other three data sizes of N = 2^16 (34,525 / 51,931 / 62,280; kb = 242 / 106 / 25; B = 270 / 406 / 487)

All mixed words cannot be covered (973 + 129 + 8B > 3,072). Design: a block set K_sel of n_sel = 180 mixed
blocks, K_sel := [kb, kb + 180); left vertices: 129 pad words, the 1,440 words of K_sel, one block vertex
(128 coordinates) for each other mixed block. Changes:
* d_pos is replaced by d_sel := min{ |B| : B in K_sel, rank(P on [0,24) u K_sel \ B) < rank(P on K_U) }
  (d_sel = 0 if P is not injective on [0,24) u K_sel). Theorem M: t < min(d_sel, 8), S := [0,24) u K_sel \ B,
  and all block vertices matched; proof unchanged (e_psi = 0 on S implies e_psi = 0 on K_U by d_sel; every
  block of K_U has a covered word).
* The pad words and block vertices together can be matched except with probability p_blk (they are then
  saturated by some maximum matching, and the unmatched vertices are words of K_sel).
* p_t: the sum of section 4 with a third index h (block vertices): C(B - 180, h), exponent 16 j + 128 h,
  tau = i + j + h - t, 2 tau - 16 i <= 16 j + 128 h (`match3.c`).

    t                  1        2        3        4        5        6         7         8
    log2 p_t (all 3)  -16.0092 -33.0501 -50.6732 -68.7109 -87.0708 -105.6943 -124.5409 -143.5810
    log2 p_blk        -205.70 (B = 270), -204.37 (406), see `logs/match3_487_blk.log` (487)

(identical to 4 decimals for the three B: terms with h >= 1 are negligible.) Bound: as in section 7 with
c_E replaced by the E_ch constant of `r3k-rederive.md` 10.4 for that size (27,089 / 18,929 / 14,069, without
substitution; INHERITED), kb + 82 + d in place of 352 + d, p_d from this table, plus p_blk:

| data | kb | d = 1 | d = 6 | d = 7 |
|---|---|---|---|---|
| 34,525 | 242 | 2^-16.01 | 2^-105.65 | 2^-110.56 |
| 51,931 | 106 | 2^-16.01 | 2^-105.66 | 2^-111.26 |
| 62,280 | 25 | 2^-16.01 | 2^-105.68 | 2^-111.94 |

Status: PROVED-MOD G2, G3 and the hypothesis d_sel >= d (same gap G1; d_sel >= 1 is NOT automatic for the
fixed K_sel: for an every-position-set statement choose K_sel, depending on the positions, to contain a
column basis completion of P, then d_sel >= 1 and the d = 1 column holds with 443 * 511 in place of
443 (kb + 82 + d), which does not change 2^-16.01). Generic identities: kb - 24 + 33, so rank(V G) =
1,404 - (kb - 24) = 1,186 / 1,322 / 1,403 (MEASURED, section 10.2). The design for these sizes was not
exercised by my model (G5).

---------------------------------------------------------------------------------------------------
## 9. Margin: counting, and what the code checks

rank_U(V) for generic positions with Q0 level-0 and Q1 level-1 queries (same fold samples):
606 rows other than openings, minus 5 (D6), minus (kb - 24) (Z), plus 16 Q0, plus 8 Q1 - Q1 (L1):

    rank_U(V) = 601 - (kb - 24) + 16 Q0 + 7 Q1          (1,159 at Q0 = 38, Q1 = 28, kb = 270).

(CV) needs rank(V G) = rank_U(V) - 1 and rank(V G) <= 3,072, so by counting (CV) MUST fail as soon as

    16 Q0 + 7 Q1 > 2,472 + (kb - 24).

| data | kb | rank(V G) now | free pad dimensions | max Q0 at Q1 = 28 | max Q1 at Q0 = 38 |
|---|---|---|---|---|---|
| 30,916 | 270 | 1,158 | 1,914 | 157 (now 38) | 301 (now 28) |
| 34,525 | 242 | 1,186 | 1,886 | 155 | 297 |
| 51,931 | 106 | 1,322 | 1,750 | 147 | 278 |
| 62,280 | 25 | 1,403 | 1,669 | 142 | 266 |

So about 104 to 119 more level-0 rows, or 238 to 273 more level-1 rows, could be opened before counting
forbids (CV); the view uses 38% to 46% of the pad dimensions. I found no finer counting obstruction: a
sub-family of rows supported on few clusters would be one (Rado's condition: the generic rank of T G is the
largest rank of T on a partial transversal, and it drops iff some set of c clusters carries more than c
independent elements of T); the smallest supports in T are single blocks (final words: 128 coordinates in
about 128 clusters, 1 element) and, for adversarial positions, single words.

What the code enforces (READ `beep/mod.rs` l.126-135, l.143-163): `Policy::new` rejects iff
`data_words.div_ceil(final_lanes) > PAD_WORDS - PAD_WORDS.div_ceil(final_lanes)` (242 <= 3,048: the per-lane
injection exists) or `view_count() > PAD_WORDS`. `view_count()` = 2 + sum over folds (2 samples + 2) +
queries * lanes (minus 1 lane at the last level) + 2 pins + 512 final words = 1,410: the number of field
elements on the wire. So the check is "wire elements <= pads" (1,410 <= 3,072; 1,662 to spare): exactly the
counting NECESSARY condition (rank <= count), with a slack of 6 + (kb - 24) rows over the true rank + 1. It
is not sufficient for (CV) and the code checks nothing about the pad selection. With `PAD_WORDS = 2048` the
same check passes (1,410 <= 2,048) and counting still leaves 890 dimensions; not analysed further here.

---------------------------------------------------------------------------------------------------
## 10. Exact computations (own model `cv.c`, `gf.h`)

Own GF(2^128) arithmetic (carry-less multiplication; self-test against a bit-serial reference, 3,000
products, X^128 = X^7 + X^2 + X + 1, inverse), own novel basis, rows from the table of section 1, coefficient
rows from the weight recursion of `prove_or_verify`. Ranks by exact Gaussian elimination. rank_U of a row
family: elimination of a sketch (pad columns kept, mixed columns summed into 2,048 random buckets), then
EVERY vector of the sketch's left kernel is verified to annihilate the rows on all of U; if one fails, full
elimination on the 34,048 columns. "squeeze": when rank(V G) equals the proved upper bound
1,438 - 279 - 1, rank_U(V) = rank(V G) + 1 follows without computing it. Synthetic public data: challenges
uniform, pi with the ideal law (uniform injection per final lane), scales uniform nonzero, q uniform.

No computation contradicted a statement of this note; no (CV) violation in any run (0 lines "VIOLATED" in
all logs). Runs still in the queues when this note was written are not counted.

### 10.1 Real prover (dump of the executing prover built with `PAD_WORDS = 3072`, seed 7101; RUN)

* My rows composed with my G against the prover's harness matrix: 1,438 x 3,072 entries, 0 mismatches.
* rank(nc G) = 1,145, rank(V G) = 1,158; rank_U(nc) = 1,145, rank_U(V) = 1,159 by full exact elimination on
  the 34,048 columns. Left kernel of V G: dimension 280 = 279 + 1. For each of the 280 basis vectors
  lambda (as produced by the elimination, not reduced), lambda V on the data coordinates was computed: zero
  for 246, a nonzero multiple of q (i.e. of ext_s(q) on the data) for 34, anything else (a leak): 0.
* [5.1] rank_U(T) = 1,158 = rank_U(nc) + 13; [M] reserve 973, 2,065 left vertices, deficiency 0,
  |Sigma| = 3,038, partial transversal: yes, rank(T on Sigma) = 1,158 = rank_U(T) = rank(T G);
  (A) 63, (A7) 58, (B*) rank P on S' 66 and the 42 challenge slices add 42 (S' = 108 blocks, max 353).

### 10.2 Synthetic transcripts, end to end ("CV holds" = rank(V G) = rank_U(nc) + 13 = rank_U(V) - 1; RUN)

| data | positions | transcripts | rank(nc G) / rank(V G) / rank_U(nc) / rank_U(V) | CV |
|---|---|---|---|---|
| 30,916 | random | 38 (+1 with q = 0: rank_U(V) not separately computed) | 1,145 / 1,158 / 1,145 / 1,159 | holds, all |
| 34,525 | random | 5 | 1,173 / 1,186 / 1,173 / 1,187 | holds |
| 51,931 | random | 5 | 1,309 / 1,322 / 1,309 / 1,323 | holds |
| 62,280 | random | 5 | 1,390 / 1,403 / 1,390 / 1,404 | holds |
| 30,916 | 2: the 38 + 28 lowest | 2 | 1,079 / 1,092 / 1,079 / 1,093 (exact on U) | holds |
| 30,916 | 3: low (p < 2^11, q < 256) | 1 | 1,079 / 1,092 / 1,079 / 1,093 | holds |
| 30,916 | 11: p = 8i, q = i | 1 | 1,079 / 1,092 / 1,079 / 1,093 | holds |
| 30,916 | 10: half lowest, half random | 1 | 1,126 / 1,139 / 1,126 / 1,140 | holds |
| 30,916 | 1: clusters; 7: first high; 9: top | 1 each | 1,141 / 1,154 / 1,141 / 1,155 | holds |
| 30,916 | 14: sparse bit patterns | 1 | 1,143 / 1,156 / 1,143 / 1,157 | holds |
| 30,916 | 4: alias octets | 1 | 1,141 / 1,154 / 1,141 / 1,155 | holds |
| 30,916 | 5: related p >> 3 = q; 6: cosets; 8: related + cosets; 12: 24 lowest level-1; 13: equal top bits | 1 to 2 each | 1,145 / 1,158 / 1,145 / 1,159 | holds |
| 30,916 | 15, 16: 7 full 4-cosets at level 1 (5.3) | 2 + 2 | 1,145 / 1,158 / 1,145 / 1,159 | holds |
| 30,916 | 17: full 32-coset at level 0, q = 0..15 (d_pos = 7) | 3 | 1,145 / 1,158 / 1,145 / 1,159 | holds |
| 34,525 | 2: lowest | 1 | 1,107 / 1,120 / 1,107 / 1,121 | holds |
| 34,525 | 15 | 1 | 1,173 / 1,186 / 1,173 / 1,187 | holds |

For the non-generic rows, rank_U was computed exactly (sketch + verification of every kernel vector on U).
Low and aliased positions create extra identities valid for every message (e.g. a level-0 position
p < 2^11 only sees pad words and zero-region words), which lower rank_U(nc) and rank(V G) by the same
amount: the kernel grows, by identities, and (CV) holds with the smaller rank.

### 10.3 Positional distance certificates (5.5; RUN, exact ranks)

| positions | sets | rank P on K_U | certified d_pos >= |
|---|---|---|---|
| random | 8,000 | 65 to 66 | 10: all 8,000 |
| 1 clusters | 300 | 33 to 34 | 10: 187, 11: 113 |
| 2 lowest, 3 low, 4 alias octets, 11 | 300 each | 24 / 24 / 33 / 24 | 11: all |
| 5 related, 6 cosets, 7, 9, 12, 13, 14 | 300 each | 36 to 66 | 10: all |
| 10 half lowest | 300 | 46 to 47 | 10: 292, 11: 8 |
| 8 related + cosets | 300 | 56 to 60 | 8: 275, 7: 25 |
| 15: 7 full 4-cosets at level 1 + 9 full 4-cosets of level-0 classes | 200 | 66 | 7: all |
| 16: 7 full 4-cosets at level 1, level 0 related | 200 | 65 to 66 | 8: all |
| 17: full 32-coset of level-0 classes, q = 0..15 | 10 | 66 | 7: all; **d_pos = 7 exactly** |
| 18: full 32-coset of level-0 classes, level 1 random | 10 | 66 | 8: all; d_pos = 8 exactly |

(The certificate with 11 groups cannot certify more than 11 and is coarse: it certifies "no positional
codeword inside any 7..10 of the 11 groups of 22 blocks". 10 for random sets is the certificate's limit for
rank 66, not the distance.) Exactness for 17 / 18 (`w7`): removing the 7 mixed blocks = kappa0 mod 32
(kappa0 <= 13) drops the rank of P by one and removing any 6 of them (tested: all but the first) does not;
for 18, the 8 blocks of a residue 24..31. Family 16 (`w16`): removing the 16 blocks of 5.3 drops the rank
by 2, removing 15 by 1 (3 seeds, each value of k mod 4; printed interactively, the queued log `logs/w16.log` may be missing) (so a codeword of weight <= 16 and in fact two independent ones on 16 blocks, hence
one of weight <= 15: d_pos <= 15 for this family; certified >= 8).

**So d_pos = 7 is attained (family 17): the hypothesis "d_pos >= 7" of the strong bound is exactly at the
edge for the worst position set I could construct; I could not construct d_pos <= 6 (two level-0
32-cosets would need 64 > 38 positions; one 32-coset of level-1 positions needs 32 > 28), and I cannot
prove that none exists (G1).**

### 10.4 Attacks on the pad selection (forced dead words; RUN, `full=1`)

| transcript | forced | t | rank(T on Sigma) vs rank_U(T) | rank(T G) / rank(V G) | CV |
|---|---|---|---|---|---|
| seed 31, random positions | 3 dead words (3 blocks) | 3 | 1,158 = 1,158 | 1,158 / 1,158 | holds |
| seed 34, random positions | 7 dead words (7 blocks) | 7 | 1,158 = 1,158 | 1,158 / 1,158 | holds |
| seed 32, random positions | all 8 words of one block dead | 8 | 1,157 < 1,158 (LOSS, as Theorem M's hypothesis t < 8 predicts) | 1,158 / 1,158 | holds |
| seed 33, lowest positions | none | 0 | 1,092 = 1,092 | 1,092 / 1,092 | holds |
| seed 9201, family 15 | 6 dead words | (line not reached) | - | - / 1,158 | holds |
| seed 37, family 13 | 5 dead words | (line not reached) | - | - / 1,158 | holds |
| seed 9401, family 17 (d_pos = 7) | word 0 of each of the 7 blocks = 3 mod 32 (the support of a positional codeword) dead: t = d_pos | 7 | 1,158 = 1,158 | 1,158 / 1,158 | holds |
| seed 9402, family 17 | ALL 56 words of these 7 blocks dead | 56 | 1,151 < 1,158 (LOSS 7) | 1,158 / 1,158 | holds |

In all [5.1] lines: rank_U(T) = rank_U(nc) + 13, rank_U(T + coef) = rank_U(nc) + 27; in all [cond] lines:
(A) 63, (A7) 58, (B*) adds 42, (B7) adds 7.

Reading: the last two rows are the configurations that my proof cannot handle (t >= d_pos on the support
of a positional codeword; probability over pi about 2^-121.5 * (7 specific words among C(1936,7) choices)
for the first, far below 2^-800 for the second). (CV) still held: Sigma(pi) lost rank in the second, but
another transversal does not (dead words have all pads in the reserve; their coordinates still share
clusters with reserve pads and the scales make the 2 x 2 minors generic; Theorem R+ only needs SOME
partial transversal of full rank, and my Sigma is one particular choice). So even the conditional
obstruction of 5.4 is an obstruction of the proof technique (fixed reserve + one coordinate per word), not
a leak: I have no example where rank(V G) < rank_U(nc) + 13, at any probability.

Why t = d_pos on the codeword's blocks did not even lose rank on Sigma (seed 9401; PROVED remark): a loss
needs g = (positional) + e1 h supported on the 7 dead words, i.e. for the 6-dimensional space of psi with
psi(e1) = 0 and psi_0 = 0: sum_p t_p psi(x_p) V'_p in span{V_q}, x_p := (X_{l'}(alpha_p))_{l' < 8} the fixed lane
vector of the level-0 position p, while the codeword needs t_p != 0 for all 32 positions of the coset; the
V'_p being independent of span{V_q} here, psi(x_p) = 0 for these psi, i.e. x_p in span(e1, delta_0) for 32
distinct points, impossible for generic e1. So d_pos overestimates the danger: the level-0 lane vectors
are rigid. I did not turn this into a theorem for all position sets (it again needs cross-family
independence).

### 10.5 Matching sums

`match.py` (Python, lgamma) and `match3.c` (C, long double) agree to 4 decimals on p_1..p_10 (B = 242, all
words); largest terms equal the exact rationals C(1936,t)(966/3048)^(16t). `match3.c` for n_sel = 180 and
B = 270 / 406 / 487: t = 1..8 as in section 8; p_blk = 2^-205.70 / 2^-204.37 / 2^-203.93.

### 10.6 Not reproduced

The task text quoted view ranks "1,158 / 1,462 / 1,816 (N = 2^13 / 2^16 / 2^17)". For N = 2^16 I get
rank(V G) = 1,158 (30,916 data words), 1,186, 1,322, 1,403 (the other three sizes); 1,462 does not occur.
1,438 is the number of rows. I did not model N = 2^13 or 2^17.


---------------------------------------------------------------------------------------------------
## 11. Answers to the questions of the task

* "left kernel of V G = left kernel of V restricted to an explicit public space": yes on the complement of
  the event of Theorem CV-rank: leftker(V G) = leftker_U(nc) (+) F lambda_claim; generic dimension 279 + 1.
* "rank_pads(V) = rank_U(V) for the whole view, no loss through the mixer, for every position set":
  rank(V G) = rank_U(V) - 1 (the claim) with probability >= 1 - 2^-15.57 for every position set, and
  >= 1 - 2^-110.48 for every position set with d_pos >= 7. Not proved: d_pos >= 7 for every position set.
* "challenge event's degree count": c_E (24,305 or 28,769; inherited) + (A7) 2,508 + (B*) 443 (352 + d).
* "exact margin": section 9.
* "a position set or challenge configuration violating (CV)": none found (section 10); the only
  configurations in which my PROOF fails are (i) t(pi) >= d_pos (probability <= p_{d_pos} over pi), where
  the measured rank was still correct in every forced instance (10.4), and (ii) the measure-zero challenge
  events.

---------------------------------------------------------------------------------------------------
## 12. Files (`/tmp/claude-0/s/819529963963/scratchpad/cv/rank/`)

* `gf.h`, `cv.c` (model; modes `run` with `data= pos= seed= n= full= kernel= uexact= dead= deadsame= dump=`,
  and `poscert`), binaries `cv6` (final source: adds position families 15..18, `w16`, `w7`, `deadres= deadlanes=`), `cv3` (the build used for the long queues; same model), `cv`, `cv2`, `cv4`, `cv5` (intermediate builds).
* `match.py`, `match_242.log` (p_t, Python); `match3.c`, `logs/match3_*.log` (p_t with block vertices, C).
* `q_adv.sh`, `q_gen.sh`, `q_full.sh`, `q_misc.sh`, `q_pos.sh`, `logs/adv_*.log`, `logs/gen_*.log`,
  `logs/full_w*.log`, `logs/attack17_*.log`, `logs/poscert_*.log`. (The real-transcript run of 10.1 was
  printed interactively in the first half of the session; rerun: `./cv6 run dump=<dump> full=1 kernel=1 uexact=1`.)
* Real-prover dumps read (not mine): `/tmp/claude-0/s/819529963963/scratchpad/r3k/rederive/dump/`.
