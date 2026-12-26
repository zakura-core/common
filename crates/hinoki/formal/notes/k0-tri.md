# k0-tri: (K0) by the triangular route

Task: proof attempt A for (K0) of `row-condition.md` section 7. Profile: Recovery stand-in
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only.
Scripts and logs: `/tmp/claude-0/s/819529963963/scratchpad/k0/tri/` (`tri.c`, `bat.sh`, `bat3.sh`, `bat1.log`, `bat2.log`,
`bat3.log`, `run_seed41_c4000.log`, `spec2_seed41.log`, `kx_seed52.log`, `A3072_full.log`, `ident.py`, `ident.log`,
`coef65.py`, `coef65.log`, `degree.py`, `degree.log`). Nothing in the repo was changed. Rust was read, not run.

Status words as in `row-condition.md`: PROVED (complete argument here), MEASURED (exact GF(2^128) computation on
the structural model, finitely many transcripts), OPEN.

---------------------------------------------------------------------------------------------------
## 0. Result

**Theorem C (section 8; PROVED under the stated hypotheses).** For every pair of opened position sets
(Q0, Q1) of the profile's sizes 37 and 28 (more generally any sizes with 252 - |Q1| - |Q0| >= 79, with the
degree changed accordingly) there is a nonzero polynomial
Delta_{Q0,Q1} over F in the challenge variables, of total degree <= D = 2,689,786 < 2^21.4, such that whenever
Delta does not vanish at the transcript's challenges, the 14 fold-coefficient rows of T_0 have rank >= 13
modulo the nc rows as functionals on F^U. (Rank <= 13 is Lemma 4.2's relation; so kappa_0 = 0.)
If the challenges are uniform in F, mutually independent and independent of the positions, then

    Pr[(K0) fails] <= D / 2^128 < 2^-106.6.

Folds covered: all. Folds 1..6 give 2 each by a per-fold argument (Theorem A, r = 12). The thirteenth dimension
is NOT a fold-0 dimension seen on W_0 or W_1; it appears on W_2, where the six rows of folds 0, 1, 2 have rank 5
(Theorem B). Full rank = 5 + 2 + 2 + 2 + 2.

The same proof gives (K_x) for a fixed unopened row x of either tree (Corollary 8.2), because lanes of x are
rows of the same shape as opened rows.

Hypotheses that are NOT proved here and that the reader must accept or reject:
* H-ind: the two header binding points, the fold challenges, the DEEP points, the level-1 binding points and
  the batching scalars are uniform, mutually independent, and independent of the opened positions. This is
  the D_int idealisation. The header binding points are H(root, seed), not transcript challenges
  (`mod.rs` l.259-263), and the proof uses them as Schwartz-Zippel variables in an essential way (section 9).
* The row model of section 1 was derived by reading the Rust; it was checked by an independent Python
  re-implementation of the weights and coefficient formulas (`ident.py`), not by instrumenting the prover.

What changed relative to `row-condition.md` section 7: the per-fold ranks 0,2,2,2,2,2,2 are confirmed
(section 10) and now proved for folds 1..6; "fold 0 contributes its one dimension
non-triangularly" is replaced by a precise block statement on W_2; and the reason the earlier single-DEEP-source
specialisation failed is explained (section 4: with header sources only the rank is exactly capped at 12).

---------------------------------------------------------------------------------------------------
## 1. Rows, from the code

All line numbers: `crates/hinoki/src/pcs/beep/mod.rs` unless another file is named.

Message m = m_0 in F^N, N = 2^15, zero on [2048, 2560) (`compact_mask.rs` l.47-50, 83-96: pads are
[0,2048), `message.resize` fills zeros, mixing starts at first_block = 2560). U = [0,2048) u [2560,N).
Functionals on F^U = functionals on {m : m = 0 on [2048,2560)}.

Fold (l.742-747, `binary_field.rs` l.373): m_{f+1}[i] = (1+x_f) m_f[2i] + x_f m_f[2i+1], f = 0..6.
Weights are folded by the same `bind_low` (l.874). Write bind(v, x).

Novel basis (`commitment.rs` l.266-304): X_n(y) = product over the set bits b of n of S_b(y), S_b the
normalised subspace polynomial of span(1, X, .., X^(b-1)), deg S_b = 2^b, S_0(y) = y. So deg X_n = n.

**nc rows** (1,150 in the 8-lane form):
* opened level-0 rows (l.938-947, `commitment.rs` l.204-217): for p in Q0 and lane l < 16,
  m -> sum_{a<2048} m[16a + l] X_a(alpha_p). The only facts used below: each lane l is a functional of the
  lane vector (m[16a+l])_a alone, and it is the same functional lambda_p for every l.
* opened level-1 rows: the same on m_4 (length 2^11) with 8 lanes: m_4 -> sum_{k<256} m_4[8k + l'] X_k(beta_p).
  On the wire one lane is omitted and reconstructed from the final message (l.634-672); the omitted lane has
  nonzero fold weight, so the 7-lane rows plus the final words span the same space as the 8-lane rows.
* header pins (l.265-272, 797-811; BINDING_SAMPLES = 2, l.28): Pi_k[16i + j] = X_i(zeta_k^16) zeta_k^j, k = 1, 2.
* DEEP rows (l.818-849): at fold f, for each sample z, two rows: <D, m_f^e> and <D, m_f^o>, where
  m^e[i] = m[2i], m^o[i] = m[2i+1] and D is a weight vector on pair indices: fold 0:
  D[8i + j] = X_i(z^8) z^j (l.830, `interleaved_evaluation_weights` l.499-528); folds 1..6: D[t] = X_t(z) (l.832).
* level-1 pins (l.915-923): X_t(zeta') on m_4, two of them.
* final words (l.900-901): all 256 coordinates of m_7.

**Coefficient rows** (l.851-859): with w_f the weight vector at the start of fold f,
c0_f(m) = <w_f^e, m_f^e>, c1_f(m) = <w_f^e + w_f^o, m_f^e + m_f^o>.

**Weights at gamma_0 = 0** (l.801-811, 880-896, 983-996). "Private" scalars are batching scalars that multiply
one source only; "common" scalars multiply the whole running weight.
* w_0 = g_1 Pi_1 + g_2 Pi_2 (gamma[0] = gamma_0 = 0 kills the statement weights).
* after fold f: w <- Gamma_f bind(w_f, x_f) + sum_s g_{f,s} D_{f,s} (Gamma_f = gamma[0] of l.880, common;
  g_{f,s} private; D_{f,s} the DEEP weights of fold f, now read as weights on m_{f+1}).
* after fold 3 only (l.983-996): w <- Gamma' w + sum of private multiples of the two level-1 pins and of the
  37 query vectors X_a(alpha_p).

The claim recursion l.873, 881-884, 985-987 is the functional identity <w_{f+1}, m_{f+1}> = Gamma_f h_f(x_f) + nc,
not needed below except for the count "rank <= 13" (Lemma 4.2 of `row-condition.md`).

Sample counts used only in degree and dimension counts: DEEP samples 6,6,5,5 (level 0) and 5,5,5 (level 1),
taken from the earlier models and consistent with `view_count` = 1,136; I did not recompute them from
`Policy::security`. The proof needs only: two header pins, at least one DEEP sample in fold 0.

**Tensor weights.** Call a vector w on indices n "tensor with factors (t_b)" if w[n] = product of t_b over the
set bits b of n. Then (i) w^o = t_0 w^e, (ii) bind(w, x) = (1 + x + x t_0) w' with w' tensor with factors
(t_{b+1}), (iii) w^e = w'. Every source above is tensor in its own variable Y with deg_Y t_b = 2^b:
Pi_k: t_b = Y^(2^b) for b < 4, t_{4+b} = S_b(Y^16); fold-0 DEEP: t_b = Y^(2^b) for b < 3, t_{3+b} = S_b(Y^8);
other DEEP and level-1 pins: t_b = S_b(Y). Consequence used repeatedly: for a tensor source T with
deg t_b = 2^b and any shift s, the map u -> sum_n u[n] prod_{b in n} t_{b+s}(Y) is injective into F[Y]
(the term of index n has degree 2^s n; distinct degrees).

Checked: `ident.py` (independent of the C model) verifies (i)-(iii) for the header pins through six folds with
the explicit tau_f = zeta^2, zeta^4, zeta^8, zeta^16, X_2(zeta^16), X_4(zeta^16), for the fold-0 DEEP source
through two folds, and every expansion of c0_f, c1_f (f = 0, 1, 2) used in section 7, on a random m in F^N:
31 identities, all ok (`ident.log`).

---------------------------------------------------------------------------------------------------
## 2. The triangular lemma (PROVED; pure linear algebra, no genericity)

Fix any values of all challenges. V_f = {m in F^U : m_{f+1} = 0}, W_f = V_f ∩ ker(nc). W_0 ⊂ W_1 ⊂ .. ⊂ W_6
= ker(nc) (m_7 is an nc row). c0_g, c1_g depend on m only through m_g, so they vanish on V_f for g > f.

**Lemma 2.1.** (a) For any set S of folds, rank(coef mod nc) >= sum_{f in S} rank(rows of fold f on W_f).
(b) rank(coef mod nc) >= rank(rows of folds 0,1,2 on W_2) + sum_{f=3..6} rank(rows of fold f on W_f).

Proof. (a) Choose for each f in S rows independent on W_f. A relation sum_{f in S} r_f = 0 on ker(nc) with
r_f in the span of the chosen fold-f rows: let f be the least index with r_f != 0; restrict to W_f; all r_g,
g > f, vanish there, so r_f = 0 on W_f, contradiction. (b) Same with the block {0,1,2} as the first step:
restricted to W_2 the relation involves the block only. QED

Validation of the parametrisation used numerically for V_f (drop the last coordinate of every group of
2^(f+1) words and substitute m[last] = sum_c (eq[c]/eq[last]) m[c]): for f = 0..6 a random parameter vector
was expanded and folded f+1 times: m_{f+1} = 0 exactly, no entry in the zero region, and the number of
parameters equals |U|(1 - 2^-(f+1)) (`run_seed41_c4000.log`, CHECK lines). So the parametrisation is all of V_f.

---------------------------------------------------------------------------------------------------
## 3. Generic independence lemma (PROVED)

**Lemma G.** Let L_0 be a field, Y_1..Y_n independent transcendentals over L_0, V a finite-dimensional
L_0-space. For i = 1..n let phi_{i,1}, .., phi_{i,k_i} : V -> L_0[Y] be L_0-linear maps and
S_{i,1}, .., S_{i,k_i} ⊂ V subspaces with
  (tri) phi_{i,j'} = 0 on S_{i,j} for j' > j;
  (dim) dim S_{i,j} - dim(S_{i,j} ∩ ker phi_{i,j}) > k_1 + .. + k_{i-1}.
Then the k_1 + .. + k_n functionals ev_{Y_i} o phi_{i,j} are linearly independent on V ⊗ L_0(Y_1..Y_n).

Proof. Induction on i. Let L_{i-1} = L_0(Y_1..Y_{i-1}) and K the common kernel in V ⊗ L_{i-1} of the functionals
of groups < i; codim K <= C := k_1 + .. + k_{i-1}. For each j, (S_{i,j} ⊗ L_{i-1}) ∩ K has codimension <= C in
S_{i,j} ⊗ L_{i-1}, while ker phi_{i,j} has codimension > C there (dimensions do not change under base
extension). So there is v_j in K ∩ S_{i,j} with phi_{i,j}(v_j) != 0 in L_{i-1}[Y]. By (tri) the matrix
(phi_{i,j'}(v_j))_{j,j'} is lower triangular with nonzero diagonal; its determinant is a nonzero element of
L_{i-1}[Y] and stays nonzero at Y = Y_i, which is transcendental over L_{i-1}. Hence the functionals of group i
are independent on K ⊗ L_i, i.e. independent modulo the earlier ones; the earlier ones are independent by
induction. QED

Use: V will be a space K' cut out by rows that do not contain Y_1..Y_n; the conclusion gives that chosen
"wanted" functionals are independent on the kernel of the remaining nc rows.

---------------------------------------------------------------------------------------------------
## 4. What the rows look like on W_f, and three structural facts

On V_f put u = m_f^e; then m_f^o = c_f u with c_f = (1+x_f)/x_f, so 1 + c_f = 1/x_f.

Let a source sigma be tensor on m_s (s = 0 for header pins, s = g+1 for a fold-g DEEP source, s = 4 for
level-1 pins and queries), with factors t_b. For f >= s: bind^(f-s)(sigma) = eps_sigma^(f) T_sigma^(f),
eps = prod_{b<f-s} (1 + x_{s+b} + x_{s+b} t_b), T^(f) tensor with factors (t_{b+f-s}),
tau_sigma^(f) := t_{f-s}. On V_f:

    <T^(f),e, m_f^e> =: a_sigma(u),   <T^(f), m_f> = (1 + c_f tau_sigma^(f)) a_sigma(u).                    (4.1)

w_f = sum over sources with s <= f of kappa_sigma eps_sigma T_sigma^(f), kappa_sigma = (private scalar of sigma)
times common scalars. Hence on V_f

    c0_f = sum_sigma kappa eps a_sigma,   c1_f = (1 + c_f) sum_sigma kappa eps (1 + tau_sigma) a_sigma.     (4.2)

**Fact 4.1 (sources of stage s = f die on W_f).** If sigma is an nc source with s = f (header pins for f = 0;
fold-(f-1) DEEP; level-1 pins and queries for f = 4), then <sigma, m_f> is an nc functional (for DEEP:
(1+x) even + x odd; for queries: the eq-combination of the lanes), so by (4.1) (1 + c_f tau) a_sigma = 0 on W_f.
Generically a_sigma = 0 on W_f. In particular both fold-0 rows vanish on W_0: this is the measured "0 of 2".

**Fact 4.2 (header sources alone give at most 12).** If all private scalars except g_1, g_2 are zero, every
coefficient row lies, modulo nc, in the span of the 12 functionals beta_k^(f) = <T_k^(f), m_f>, f = 1..6,
k = 1, 2 (beta^(0) = pin, beta^(7) is a combination of final words). Proof: with E = <T^e, m_f^e>,
O = <T^e, m_f^o>: beta^(f) = E + tau O, beta^(f+1) = (1+x_f) E + x_f O, and c0_f, c1_f are combinations of
E_k, O_k. So the 13th dimension needs a DEEP source. Measured: `spec2_seed41.log`, total rank exactly 12 with
header sources only, 13 as soon as one fold-0 DEEP source is switched on (`bat2.log`).

**Fact 4.3 (on W_1 the rows of folds 0 and 1 have rank 2, not 3).** On W_1 the live functionals are a_1, a_2
(header sources) only, and c0_0 = sum_k g_k rho_k a_k with rho_k = zeta_k (1 + c_1 zeta_k^2)/(x_0 + zeta_k + x_0 zeta_k).
Measured "2 of 4" in every run. So there is no fold-0 dimension on W_1 either.

---------------------------------------------------------------------------------------------------
## 5. Positional subspaces (valid for every position set)

P_0 := {c in F^2048 : c_a = 0 for a in [128,160), lambda_p(c) = 0 for p in Q0}; dim P_0 >= 2016 - q0.
P_1 := {c in F^256 : c_k = 0 for k in [16,20), lambda'_p(c) = 0 for p in Q1}; dim P_1 >= 252 - q1.
(q0 = |Q0|, q1 = |Q1|. Nothing about the points alpha_p, beta_p is used: no distinctness, no coset structure.)

For lam in F(x)^16 and c in P_0 let (lam ⊗ c)[16a + l] = lam_l c_a. It lies in F^U, all opened level-0 lanes
vanish on it, and m_g = bind^g(lam) ⊗ c for g <= 4 (the first four folds act on the lane index).
For mu in F(x)^8 and c in P_1 let (mu ⊗_1 c)[8k + l'] = mu_{l'} c_k, a candidate m_4; the zero region of m_4 is
k in [16,20), i.e. a in [128,160), consistent with P_0.

Phi := {m in F^U : all opened rows of both trees vanish}.

**Lemma 5.1 (three families inside Phi ∩ V_f).** e_i = unit vectors, c_g = (1+x_g)/x_g.
(a) m_1 = 0: (e_0 + c_0 e_1) ⊗ c, c in P_0. Dimension >= 2016 - q0. All rows except header pins, fold-0 DEEP
    rows and opened level-0 rows vanish on it (and the last vanish by c in P_0).
(b) f <= 3, m_f^e injective image: lam = (e_0 + c_f e_{2^f}) / prod_{b<f}(1+x_b); then bind^f(lam) = e_0 + c_f e_1
    (as a vector of length 2^(4-f)), bind^(f+1)(lam) = 0, m_4 = 0. Dimension >= 2016 - q0; c -> m_f^e injective.
(c) f = 4, 5, 6: take c in P_1 with the q0 extra conditions lambda_p(mu ⊗_1 c) = 0 (p in Q0), where
    mu = e_0 + c_f e_{2^(f-4)}; put m_4 = mu ⊗_1 c and m = (1/prod_{b<4}(1+x_b)) e_0 ⊗ m_4. Then m is in F^U,
    its level-0 lanes are multiples of m_4 in P_0, its level-1 lanes are multiples of c in P_1, m_{f+1} = 0,
    and c -> m_f^e is injective. Dimension >= 252 - q1 - q0 (= 187 for the profile).
Proof: direct from bind on unit vectors. QED

---------------------------------------------------------------------------------------------------
## 6. Theorem A: each of folds 1..6 has rank 2 on W_f (PROVED, generic in the challenges)

Let L be the field of rational functions over F in all challenge variables (gamma_0 := 0).

**Theorem A.** Let f in {1,..,6}, and assume 2016 - q0 >= 79 and, for f >= 4, 252 - q1 - q0 >= 79.
Then over L the rows c0_f, c1_f are linearly independent on W_f.

Proof. W_f is cut out by rows free of batching scalars, so rank(c0_f, c1_f on W_f) over L is at least the
rank after specialising private scalars. Set every private scalar to 0 except g_1, g_2. By (4.2)

    c0_f = G (g_1 e_1 a_1 + g_2 e_2 a_2),  c1_f = G (1 + c_f)(g_1 e_1 (1+tau_1) a_1 + g_2 e_2 (1+tau_2) a_2)

on V_f, with G a product of common scalars, e_k = eps_k^(f) != 0, tau_k = tau^(f)(zeta_k) a non-constant
polynomial in zeta_k (tau^(f) = t_f of the header tensor, degree 2^f). The 2x2 coefficient determinant is
G^2 g_1 g_2 e_1 e_2 (1 + c_f)(tau_1 + tau_2) != 0 in L. So it suffices that a_1, a_2 are independent on W_f.

K' := Phi ∩ V_f ∩ ker(all DEEP rows, both level-1 pins), a space over L' = F(x, DEEP points, level-1 pins);
at most c' = 2*37 + 2 = 76 rows are imposed on Phi ∩ V_f. Every other nc row except the two header pins
vanishes on Phi ∩ V_f, so W_f = K' ∩ ker(pi_1, pi_2).
Apply Lemma G to V = K', variables zeta_1, zeta_2, groups (pi_k, a_k):
phi_pi(m) = sum m[16i+j] X_i(Y^16) Y^j (injective on F^N: degrees 16i + j);
phi_a(m) = <T^(f),e(Y), m_f^e> (injective in m_f^e, section 1).
S_pi = K' ∩ (family (a)): phi_a = 0 there (m_f = 0), phi_pi injective, dimension >= 2016 - q0 - 76 >= 3.
S_a = K' ∩ (family (b) or (c)): phi_a injective, dimension >= 79 - 76 = 3.
(tri) holds with the order (pi, a); (dim) needs > 2. Lemma G: pi_1, a_1, pi_2, a_2 are independent on K',
so a_1, a_2 are independent on W_f. QED

**Corollary 6.1 (r = 12).** Over L, rank(coef mod nc) >= 12, from folds 1..6 (Lemma 2.1(a)).

---------------------------------------------------------------------------------------------------
## 7. Theorem B: the rows of folds 0, 1, 2 have rank 5 on W_2 (PROVED, generic)

**Theorem B.** Assume 2016 - q0 >= 39 and at least one DEEP sample in fold 0. Over L, the five rows
c0_0, c1_0, c0_1, c1_1, c0_2 are independent on W_2 (so the six rows of folds 0, 1, 2 have rank >= 5 there).

Proof. Specialise every private scalar to 0 except g_1, g_2 and the scalar g_* of one fold-0 DEEP sample z
(weights D on m_1). Notation (all vectors tensor, section 1): Pi'_k = Pi_k^e, Pi''_k = Pi'_k^e, D' = D^e;
zeta = zeta_k.

    p_k = <Pi'_k, m_0^e>, q_k = <Pi'_k, m_0^o>;   p'_k = <Pi''_k, m_1^e>, q'_k = <Pi''_k, m_1^o>;
    e = <D, m_0^e>, o = <D, m_0^o>;   d_e = <D', m_1^e>, d_o = <D', m_1^o>.

Exact identities on F^N (all verified by `ident.py`), eps_k = 1+x_0+x_0 zeta, eps'_k = 1+x_1+x_1 zeta^2,
eta = 1+x_1+x_1 z:

    pin_k = p_k + zeta q_k,   (1+x_0) p_k + x_0 q_k = p'_k + zeta^2 q'_k,
    (1+x_0) e + x_0 o = d_e + z d_o,
    c0_0 = sum g_k p_k,   c1_0 = sum g_k (1+zeta)(p_k + q_k),
    c0_1 = Gamma_0 sum g_k eps_k p'_k + g_* d_e,
    c1_1 = Gamma_0 sum g_k eps_k (1+zeta^2)(p'_k + q'_k) + g_* (1+z)(d_e + d_o),
    <Pi''_k, m_2> = (1+x_1) p'_k + x_1 q'_k,   <D', m_2> = (1+x_1) d_e + x_1 d_o,
    c0_2, c1_2 = (4.2) with sources k = 1, 2 and *, coefficients Gamma_1 Gamma_0 g_k eps_k eps'_k and Gamma_1 g_* eta,
    tau = zeta^4 resp. z^2.

On W_2: pin_k = 0, e = o = 0, m_3 = 0. Hence q_k = p_k/zeta, p_k = (p'_k + zeta^2 q'_k)/nu_k with
nu_k = 1 + x_0 + x_0/zeta, d_o = d_e/z, a_k = ((1+x_1) p'_k + x_1 q'_k)/(1 + c_2 zeta^4),
a_* = (1 + x_1 + x_1/z) d_e/(1 + c_2 z^2). So on W_2 the six rows are C times the column
(p'_1, q'_1, p'_2, q'_2, d_e), with a 6x5 matrix C over F(x_0,x_1,x_2,zeta_1,zeta_2,z,g,Gamma) that does not
depend on the positions.

Step 1: rank C = 5, and rows 1..5 of C are independent. Certificate: exact evaluation at 5 random points of
GF(2^128) gives rank 5 for the 6x5 matrix and for its first five rows (`coef65.py`, `coef65.log`; a rank at a
specialisation is a lower bound for the rank over the function field; the script builds C from the formulas
above). Analytic cross-check: rows 1, 2 span the two functionals beta_k = p'_k + zeta^2 q'_k
(determinant proportional to (1+zeta_1)^2/zeta_1 + (1+zeta_2)^2/zeta_2); modulo beta_1, beta_2 the rows 3, 4, 5
in the basis (q'_1, q'_2, d_e) have a determinant whose only term with a pole at z^2 = 1/c_2 is
(entry of row 5 in column d_e) times the 2x2 minor (zeta_1+zeta_2)^2 (1+zeta_1^2 zeta_2^2) != 0.

Step 2: p'_1, q'_1, p'_2, q'_2, d_e are independent on W_2. Let K'_2 := Phi ∩ V_2 ∩ ker(DEEP rows of folds
0, 1, 2 except the two rows of the sample z); at most 32 rows; a space over L' not containing zeta_1, zeta_2, z.
W_2 = K'_2 ∩ ker(pin_1, pin_2, e, o). Lemma G on V = K'_2 with three groups:
  zeta_k: (pin_k, p'_k, q'_k), maps phi_pi (injective in m_0), <Pi''(Y), m_1^e>, <Pi''(Y), m_1^o>
          (injective in m_1^e, m_1^o);
  z:      (e, o, d_e), maps <D(Y), m_0^e>, <D(Y), m_0^o>, <D'(Y), m_1^e> (injective in m_0^e, m_0^o, m_1^e).
Subspaces, all of the form K'_2 ∩ (lam_i ⊗ P_0) with lam_i := e_i + c_2 e_{i+4} in F(x)^16, i = 0..3.
bind^2(e_i) = k_i e_0 and bind^2(e_{i+4}) = k_i e_1 (length 4) with the same factor k_i != 0 (it depends on
the two low bits of i only), so bind^3(lam_i) = k_i ((1+x_2) + x_2 c_2) e_0 = 0: lam_i ⊗ P_0 ⊂ Phi ∩ V_2.
Parities: lam_0: m_0 in even lanes, m_1 in even lanes (m_0^o = 0, m_1^o = 0);  lam_1: m_0^e = 0, m_1^o = 0;
lam_2: m_0^o = 0, m_1^e = 0;  lam_3: m_0^e = 0, m_1^e = 0.
  S_pin: (e_0 + c_0 e_1) ⊗ P_0 (m_1 = 0; p', q' vanish; phi_pi injective).
  S_p':  lam_0 (m_1^o = 0, so q' vanishes; m_1^e = k c on lanes 0 and 2, phi_p' injective).
  S_q':  lam_2 (m_1^o != 0, phi_q' injective).
  S_e:   lam_2 (m_0^o = 0 and m_1^e = 0, so o and d_e vanish; phi_e injective).
  S_o:   lam_3 (m_1^e = 0, so d_e vanishes; phi_o injective).
  S_d:   lam_0 (m_1^e != 0, phi_d injective).
The named map is injective on lam ⊗ P_0, so each S has dimension >= 2016 - q0 - 32 > 6, which is (dim).
(tri) holds with the orders (pin, p', q') and (e, o, d_e). Lemma G: the nine functionals are independent on
K'_2; hence the five are independent on W_2.

Steps 1 and 2 give rank >= 5 for the specialised scalars, hence over L (as in the proof of Theorem A).
Rank <= 5 follows from Lemma 4.2 (total <= 13) and Theorem A (folds 3..6 contribute 8). QED

---------------------------------------------------------------------------------------------------
## 8. Theorem C: from the function field to a Schwartz-Zippel event

For f in {2,..,6} let M_f be the matrix over F[challenges] with columns U and rows
  N_f: the nc rows, and the rows m -> m_{f+1}[i] (i outside the folded zero region);
  J_f: target rows: c0_0, c1_0, c0_1, c1_1, c0_2 for f = 2; c0_f, c1_f for f = 3..6.
Theorems A, B say rank_L [N_f; J_f] = rank_L N_f + |J_f|. Choose a set I_f of rows of N_f that is a basis of
the row space of N_f over L, and columns such that the square minor Delta_f on rows I_f u J_f is a nonzero
polynomial. Delta := Delta_2 Delta_3 Delta_4 Delta_5 Delta_6.

**Theorem C.** If Delta(y) != 0 at the challenge values y, then at y the 14 coefficient rows have rank >= 13
modulo the nc rows on F^U. deg Delta <= 2,689,786.

Proof. At y: rank [N_f(y); J_f(y)] >= |I_f| + |J_f| = rank_L N_f + |J_f| >= rank N_f(y) + |J_f|, because the rank
of N_f can only drop under specialisation. So the target rows are independent modulo N_f(y), i.e. on W_f(y).
This is the direction in which rank modulo a subspace IS safe: the minor contains a generic basis of the
subspace. Lemma 2.1(b) gives 5 + 2*4 = 13. Degree: a minor's total degree is at most the sum of the total
degrees of its rows. Row degrees (entries as polynomials in the challenges, pull-back to m_0 by eq_g has
degree g): opened level-0 lanes 0; header pins 32767; fold-0 DEEP 16383; fold-g DEEP 2^(14-g) - 1 + g;
level-1 pins 2051; level-1 lanes 4; final words 7; rows of m_{f+1}: f+1; coefficient rows of fold f:
<= 32768 + 3f + 1. Summing over ALL nc rows (446,734), all fold rows and the targets, over the five blocks:
2,689,786 (`degree.py`). Without using the split of the 37 DEEP samples over folds: <= 6,881,673 < 2^22.72. QED

**Corollary 8.1 ((K0)).** Under H-ind, for the Recovery stand-in,
Pr[rank(coef mod nc) < 13] <= 2,689,786 / 2^128 < 2^-106.6 (the conditioning x_0 != 0 of l.867 changes the
denominator to 2^128 - 1). With Lemma 4.2: kappa_0 = 0 outside this event and the event "a batching scalar is 0".

**Corollary 8.2 ((K_x) for one row).** Fix an unopened row x of the level-0 (resp. level-1) tree. Its lanes
have the form of opened rows, so adding them to nc is the same as replacing q0 by 38 (resp. q1 by 29) in
sections 5-8 (the weights w_f are unchanged; only Phi shrinks). Hence rank(coef mod nc + lanes of x) = 13
outside a Schwartz-Zippel event of the same degree. A union over all 2^16 level-1 rows costs 2^16 D / 2^128
< 2^-90.6. This removes hypothesis (K_x) from Theorem 5.2 of `row-condition.md` for this profile; it does not
supply the missing description of d_x^U.

**Effect on `row-condition.md`.** Corollary 6.2 becomes unconditional under H-ind:
Pr[some unopened level-0 row is class B] <= 2^-106.6 + 2^-127.4 + Pr[E_D] + Pr[not N] + Pr[scalar = 0] + 2^-99.4,
i.e. about 2^-98, dominated by the inherited terms E_D (about 2^-100) and Theorem R (2^-99.4), neither
re-derived here.

Profile dependence. The dimension conditions are 2016 - q0 >= 79 and n_1 - q1 - q0 >= 79, where n_1 is the
number of nonzero final blocks (252 here). For data size 3072, n_1 = 40 and the second condition fails
(40 - 28 - 37 < 0): Theorem A is then unproved for f = 4, 5, 6. This is consistent with the earlier
observation that (K_x1) fails there; (K0) itself still measured 13 at A = 3072 and 3200 (section 10), so the
condition is sufficient, not necessary.

---------------------------------------------------------------------------------------------------
## 9. Gaps and caveats

1. **H-ind.** Theorem C is a statement for each fixed (Q0, Q1). In the protocol the positions are drawn after
   most challenges. The step to a probability needs positions independent of the challenge values
   (random-oracle idealisation, as in D_int); a union bound over position sets is not available. Grinding
   (`transcript.work`) and the x_0 != 0 rejection are assumed not to bias the challenges beyond 2^-128 effects.
2. **Header pins as random variables.** zeta_1, zeta_2 = H(root, seed) are used as the two independent sources
   in every fold (Theorem A) and in Theorem B. For f >= 2 one could use DEEP samples of folds <= f-2 instead
   (they are tensor sources with the same properties), but fold 1 has no other live source (Fact 4.1), and
   Fact 4.2 shows that the rank really does depend on the header pins being two distinct sources. If the
   binding points are not accepted as uniform and independent of the rest, folds 2..6 can be redone with DEEP
   sources (not written out), fold 1 and the 13th dimension cannot by this method.
3. **gamma_0 = 0 only.** Everything is for T_0, as (K0) is stated.
4. **Not re-derived:** Lemma 4.2 (rank <= 13), E_D, Theorem R, the matching bound.
5. **Degree count** uses the sample split 6,6,5,5 / 5,5,5 from the models; the split-free bound is 2^22.72.
6. **Review.** No second reader. The proof is short; the places most worth an adversarial check are
   (i) Lemma 5.1(c) (compatibility of the two trees: only q0 extra conditions on c), (ii) the claim that
   on Phi ∩ V_f the only surviving nc rows are header pins, DEEP rows and level-1 pins, (iii) Step 1 of
   Theorem B (numerical certificate for a position-free rational matrix).
7. The numerical runs use a random subset of 4,000 (or 3,000) parameter columns of V_f, i.e. messages
   supported on those parameters. Ranks of coefficient rows modulo nc measured this way are rigorous LOWER
   bounds for the ranks on W_f; they equal the proved upper bounds (5 of 6 on W_2, 13 of 14 on W_6) so they are
   exact there. "0 of 2" for fold 0 and "2 of 4" on W_1 are lower-bound measurements plus Facts 4.1, 4.3.

---------------------------------------------------------------------------------------------------
## 10. Exact computations (`tri.c`; GF(2^128); gamma_0 = 0)

Output per fold f: rank of the two fold-f rows on W_f ("own"), and rank of all rows of folds 0..f on W_f ("cum").

| configurations | private scalars | columns | own rank, f = 1..6 | cum on W_1, W_2, .., W_6 |
|---|---|---|---|---|
| seed 41 (also f = 0: own 0, cum 0) | all random | 4,000 | 2,2,2,2,2,2 | 2, 5, 7, 9, 11, 13 |
| seeds 42..49 (8 random position sets) | all random | 4,000 | 2,2,2,2,2,2 | 2, 5, 7, 9, 11, 13 |
| 11 exceptional position sets (list below) | all random | 3,000 | 2,2,2,2,2,2 | 2, 5, 7, 9, 11, 13 |
| data size 30720; 3200 | all random | 3,000 | 2,2,2,2,2,2 | 2, 5, 7, 9, 11, 13 |
| data size 3072 (Theorem A's hypothesis fails) | all random | all 5,120 U coords | 2,2,2,**0**,2,2 | 2, 5, 7, **7**, 11, 13 |
| seeds 41..45, the 11 exceptional sets, 30720, 3200 | header pins + one fold-0 DEEP sample (Theorem B's specialisation) | 4,000 | f = 2..6: 2,2,2,2,2 | 5, 7, 9, 11, 13 |
| data size 3072 | same | 4,000 | f = 2..6: 2,2,0,2,2 | 5, 7, 7, 11, 13 |
| seed 52 with 38 / 29 opened rows (the (K_x) shape) | same | 3,000 | f = 2: 2; f = 6: 2 | W_2: 5 |
| seeds 41, 42 and four exceptional sets | header pins only (Theorem A's specialisation) | 4,000 / 3,000 | 2,2,2,2,2,2 | 2, 4, 6, 8, 10, **12** |

Exceptional position sets (from `batK.sh` plus one): p0 = 0-6; 0-3; {17} with p1 = {2,3}; 8000-8007; 8000-8006;
{3} with p1 = {0}; 17-23 with p1 = {3}; all 37 level-0 positions 0-36; all 28 level-1 positions 0-27;
32-38,40-46 with p1 = {4,5}; both 0-36 and 0-27.

Reading:
* The per-fold ranks 0,2,2,2,2,2,2 of `tri.log` are reproduced in every configuration of the profile.
* The cumulative ranks 2, 5, 7, 9, 11, 13 show where the 13th dimension lives: W_2, as Theorem B says.
* With header sources only the total is 12 (Fact 4.2), with one fold-0 DEEP source added it is 13: the two
  specialisations used in the proofs behave as proved, on every position set tried.
* Data size 3072: the two fold-4 rows vanish identically on W_4 (exact, all columns), although the total rank
  is still 13. So for small data the triangular route itself breaks at fold 4, in the regime where the
  hypothesis 252 - q1 - q0 >= 79 of Theorem A (here 40 - 28 - 37 < 0) fails. The hypothesis is not an artefact.
* "rank nc" printed in the logs is the rank on the column subset, not the true rank of nc (for instance 298
  for positions 0-36 / 0-27, where the opened rows are supported on few of the sampled columns). Only the
  coefficient-row counts are used.

Other exact checks: `ident.log` (31 identities, section 1 and Theorem B), `coef65.log` (rank 5 of C at five
random points), `run_seed41_c4000.log` CHECK lines (parametrisation of V_f, f = 0..6), `degree.log`.

Runs are deterministic in the seed; command lines are in `bat.sh` (stream 1 was stopped after seeds 42..49 and
replaced by `bat3.sh`), `bat3.sh` and at the head of each log. `tri.c` reuses the row builder of
`formal/experiments/models/consolidate/rk.c`; `ident.py` is independent of it.
No run contradicts any statement above. These are finitely many transcripts; the theorems do not rest on them
except for Step 1 of Theorem B, which is a position-free certificate.
