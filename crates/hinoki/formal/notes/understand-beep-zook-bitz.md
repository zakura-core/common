# understand-beep-zook-bitz: what BEEP / Zook / BitZ say about ZK, and what carries over to unsalted Hinoki

Sources (text dumps, line numbers refer to these files):
- `/tmp/claude-0/s/819529963963/scratchpad/papers/zook.txt` (Chiesa-Fenzi-Weissenberg, "Zero-Knowledge IOPPs for Constrained Interleaved Codes", = [CFW26] = "Zook")
- `/tmp/claude-0/s/819529963963/scratchpad/papers/beep.txt` (BEEP)
- `/tmp/claude-0/s/819529963963/scratchpad/papers/bitz.txt` (BitZ)
- Hinoki: `/home/user/common/crates/hinoki/src/pcs/beep/mod.rs`, `.../pcs/beep/compact_mask.rs`, `.../pcs/commitment.rs`, `/home/user/common/crates/hinoki/docs/protocol.md`

Status of every claim below: "PAPER" = stated/proved in the paper; "DERIVED" = my own short proof (elementary linear algebra); "OPEN" = not proved by anyone, not verified by me. Nothing here was machine-checked or numerically tested by me.

---------------------------------------------------------------------------------------------------

## 0. Headline findings

1. **Zook already contains exactly the wanted theorem for its own protocol**: Appendix B, "Hiding Merkle commitments without salts" (zook.txt:5124-5225), Lemma B.1 (residual entropy) + Lemma B.2 (random-oracle hiding). Zook's implementation commits without salts (zook.txt:497, 4433-4437). So "unsalted is fine if unopened leaves keep min-entropy" is an established pattern, not a new idea.
2. **But Zook pays for it**: one *extra* uniformly random seed coordinate per row beyond the query count (`t_i + 1` instead of `t_i`), and its proof uses three structural facts that Hinoki does NOT have (section 5 below): independent per-row seeds in dedicated low-degree coefficients; fresh seeds in every newly committed oracle; position-bound leaf hash `H(x, f(x))`.
3. **BEEP has no ZK at all** (beep.txt:1024-1027, 1053-1054, 1119-1120: "we do not consider zk", "without zero-knowledge"). **BitZ has no ZK at all** (bitz.txt:3832 "BitZ currently does not support zero-knowledge"; 3742-3743). Neither paper contributes any hiding lemma. Everything ZK in Hinoki is Hinoki's own (compact mask + masked sumchecks + salts), and `docs/protocol.md` section 10 (lines 334-363) says ZK with the compact mask "remains open" even with salts.
4. With exactly as many random coordinates as queries (Zook's salted setting, `r = t`), an unopened symbol is a **deterministic function of (opened symbols, message)** - this is precisely the "dangerous middle case". That is why Zook needs `t+1`. The slogan "a random polynomial is uniform outside what was queried" has a sharp threshold and is false at the threshold.
5. For Hinoki the right statement is rank-based (Lemma G in section 4, DERIVED): an unopened leaf `x` has conditional min-entropy `128 * (rank[V;A_x] - rank V)` bits given (view, witness), where `V` is the matrix of all disclosed linear functionals restricted to the 2,048 pad coordinates and `A_x` the 16 (or 8) row functionals. Unsalted hiding needs this to be >= 1 for every unopened leaf at both Merkle levels (or the leaf to be computable from the view alone). Counting (1,136 disclosed functionals <= 2,048 pads, checked in `Policy::new`, mod.rs:131-134) is necessary but NOT sufficient. This per-leaf rank condition is OPEN; it is a strictly additional condition on top of the (also open) salted-ZK rank condition.

---------------------------------------------------------------------------------------------------

## 1. Zook: how ZK is achieved (PAPER)

### 1.1 Model and definitions
- HVZK for IOPPs, Def 2.1 (zook.txt:801-806): simulator `S^y(x)` with query access to the implicit input, `zeta`-close in statistical distance to the verifier's view (verifier randomness + query answers).
- HVZK for IORs, Def 2.4 / Def 4.1-4.3 (zook.txt:863-875, 2179-2215): simulator must also simulate *future* queries to the output oracle (distinguisher `D`), because Def 2.1 does not compose (counterexample zook.txt:844-859).
- Composition: Lemma 2.5 / Theorem 4.7 (zook.txt:879-900): errors add (`zeta1 + zeta2`).
- Distinguisher class `D<=t` = at most `t` queries at independent uniform locations (Def 4.9, zook.txt:2365); encodings only need to be ZK for uniform queries.
- "Fresh input" (Def 4.2, zook.txt:910-923, 2202): the input oracle is an encoding with *uniform* randomness (mask sigma and all row seeds). Sumcheck IOR is HVZK only on fresh inputs; code switch "has fresh output" (Def 4.5) so iteration works.
- Compilation to a ZK argument: BCS [BCS16] with **salted** Merkle leaves by default (zook.txt:5127-5130: "the leaf at position x is the hash of the symbol at x together with a fresh random string, which the prover reveals when x is queried"). Appendix B removes the salts.

### 1.2 Zero-knowledge encodings (the bounded-independence lemma)
- **Def 3.21** (zook.txt:1917-1930): `Enc_C : R^l x R^r -> Sigma^m` is a *t-query zero-knowledge encoding with error zeta_C* if for every message `v`, `(Q, Enc(v, r)[Q])` for uniform `Q in [m]^t`, `r <- R^r` is `zeta_C`-close to `(Q, Sim(Q))`. "Strong" if for every fixed `Q`.
- **Claim 3.24** (zook.txt:1961-1984): K-interleaving with independent per-row randomness is t-query ZK with error `K * zeta_C`. One column query reveals K symbols (one per row) and consumes one unit of each row's budget.
- **Def 3.25 / Claim 3.26** (zook.txt:1985-2020): "p spare coordinates": randomness = (mask s in R^p, seed r in R^r); still t-query ZK when the mask is regarded as message. `C^{+p}` = same code, mask counted as message.
- **Lemma 3.29** (zook.txt:2044-2075) - THE standard lemma. `L` strong sampling set (for a field: distinct points), `t <= l <= |L|`. The encoding `(v, r) -> f^(X) = sum_{j in [t]} r_j X^{j-1} + sum_i v_i X^{t+i-1}` evaluated on `L` is a **strong t-query ZK encoding with error 0** for `RS[R, L, l]`: any `s <= t` distinct evaluations are jointly uniform in `R^s`, whatever `v` is. Proof: the map `(r_1..r_s) -> (sum_j r_j x_i^{j-1})_i` is a bijection (Vandermonde); remaining terms are an independent shift. NOTE the random coefficients are the *lowest-degree* ones and each row has its own.
- Lemma 3.34 / Claim 2.8 (zook.txt:1034, 2129-2175): `Fold(Enc_{C^{==2^k}}(f, r), gamma) = Enc(Fold(f, gamma), Fold(r, gamma))`: the folded (virtual) oracle is an encoding of the folded message under the folded seed `r-bar = sum_b eq(b, gamma) r_b`.

### 1.3 ZK sumcheck (Construction 2.9 / 6.4; Lemma 6.2, Lemma 2.10 / 6.5)
- Mask polynomial Def 6.1 (zook.txt:2511-2530), `U^sigma(X_1..X_k) = s^_0 + sum_{e=1}^{d_s-2} s^_e * (X_1^e + ... + X_k^e)`, described by `(k+1)(d_s-1)` field elements (for `d_s = 3`: `2(k+1)`). The rows of the input codeword *share* sigma: mask of row b is `(s^_e(b))_e` (derandomized mask, zook.txt:1065-1071).
- **Lemma 6.2** (zook.txt:2536-2556): (1) `Fold(s, gamma) = sum_i sigma_i gamma_{i+1}...gamma_k`, `U(gamma) = <sl_U(gamma), Fold(s, gamma)>`; (2) if sigma is uniform, the sumcheck transcript `pi_gamma(sigma)` (claimed sum + k round polynomials) is **uniform over the set of consistent transcripts**. Counting (zook.txt:1086-1091): a consistent transcript is `k(d_s-1)+1` field elements, a surjective linear image of the `(k+1)(d_s-1)` coordinates of sigma.
- **Lemma 6.5** (zook.txt:2753-2843): if `Enc_C` is t-query ZK with p spare coordinates, Construction 6.4 is HVZK on fresh inputs for `D<=t`, error `2^k * zeta_C`, simulator makes `<= t` column queries. Key step: opened answers `f[Q] = A(f, s) + B(r)` with `B(r)` uniform on a subgroup; joint uniformity of (transcript, coset) is argued by group-homomorphism counting. The prover does NOT reveal `U(gamma)`; it becomes a linear constraint on (folded message, folded mask) under `C^{+p}`.

### 1.4 ZK code switching (Construction 2.14 / 9.9; Lemmas 9.4, 9.5, 9.10)
- New oracle `g := Enc_{C'}((f, r, r_ood), r')` with **fresh** `r_ood <- R^{r_ood}`, `r' <- R^{r'}` (zook.txt:3618-3623). The old randomness `r` (folded mask and folded seed) becomes part of the new *message*.
- OOD answer `y = ze_ood(rho) * g` (zook.txt:3626-3628) leaks a linear functional of the message; it is hidden by the OOD pad: **Def 9.2** `(r, zeta_ze)`-private zero-evader (zook.txt:3323-3333); **Lemma 9.4** (zook.txt:3345-3378): any zero-evader with t outputs becomes `(r, 0)`-private by appending a random `M in M_{t,r}` when `r >= t * d_M`; error `max{eps_zero, eps_mat}`; **Lemma 9.5**: `eps_mat <= 1/(|F|^t - 1)`.
- **Lemma 9.10** (zook.txt:3640-3683): HVZK for `D<=t'` with error `zeta_{C'} + zeta_ze`, simulator makes `t` uniform queries to the input oracle; **fresh output** because `r'` is used only to compute `g`, which the verifier does not query in this IOR.
- In-domain query answers `f(x_i)` are NOT hidden by this IOR; they are answered by the simulator's own queries to the input oracle and are covered by the t-query ZK of the *input* encoding (previous stage).

### 1.5 Base case (Construction 2.2 / 7.2; Lemma 2.3 / 7.3)
- Prover sends an oracle to a fresh full-size mask codeword `g = Enc(g, r')` and `mu~ = <g, v>`; after challenge gamma sends `f* = g + gamma f`, `r* = r' + gamma r` **in the clear**; verifier spot-checks `f*(x_i) = g(x_i) + gamma f(x_i)` (zook.txt:810-822). Perfect HVZK with query complexity t; "No zero-knowledge property of the encoding is needed" (zook.txt:833). The final cleartext message is one-time-padded by a fresh mask as long as the remaining message.

### 1.6 Full RS instantiation and the randomness budget (Section 10.1 and Section 11)
(zook.txt:4150-4200, 4405-4437)
- Per stage i: `d_s = 3`, mask `p_i = 2` coordinates per row; seed length `r_i = t_i` (= number of column queries to that oracle); `t_ood,i = 1`, OOD pad `r_ood,i = 2^{k_{i+1}} a_{i+1} - (a_i + t_i + 2) >= 1`.
- Row polynomial: `ev(r, X) + s_0 X^{t_i} + s_1 X^{t_i+1} + X^{t_i+2} ev(w, X)` (zook.txt:4418-4422): seed in the lowest `t_i` coefficients, mask next, message on top. "By Lemma 3.29, this is a t_i-query perfect zero-knowledge encoding with two spare coordinates."
- Result: perfect HVZK on fresh inputs.
- Unsalted variant: `t_i + 1` seed coordinates per row (zook.txt:4433-4437).

Zook budget in one line: **per oracle, per row: (#column queries) seed coordinates + 2 mask coordinates; per code switch: 1 OOD pad coordinate per OOD answer; base case: a fresh mask as long as the final message; unsalted: +1 seed coordinate per row.**

---------------------------------------------------------------------------------------------------

## 2. Zook Appendix B verbatim: the unsalted theorem (PAPER)

### Lemma B.1 (residual entropy; zook.txt:5139-5176)
Let `R` be finite, `L` a strong sampling set, `t < l <= |L|`, and `Enc_C : R^{l-t-1} x R^{t+1} -> R^L` the encoding of Lemma 3.29 with randomness length `t+1`. Fix `K >= 1`, messages `v_1..v_K`, coefficients `c in Z(R)^K`, a set `S subset L` with `|S| <= t`, and `x in L \ S`. Sample `r_1..r_K <- R^{t+1}` independently, `f_i := Enc_C(v_i, r_i)`. **Conditioned on the opened columns `(f_i[S])_i` and on the combination `sum_i r_i c_i` of the seeds, the column `(f_i(x))_{i in [K]}` is uniform over a coset of `N_c := { y in R^K : sum_i y_i c_i = 0 }`.** In particular it takes every value with conditional probability at most `|N_c|^{-1} <= |R|^{-(K-1)}`.

Proof idea: write `r^_i = q^_i Z + rho^_i` with `Z = prod_{a in S}(X - a)`; conditioning on `f_i[S]` fixes `rho^_i` and leaves `q^_i` (degree `< t+1-|S|`, at least a constant) uniform; conditioning on the seed combination conditions on `sum q^_i c_i`; evaluation at x maps the remaining subgroup onto `N_c`; multiply by `Z(x) != 0`.

Things to notice:
- messages `v_i` are *fixed* (i.e. the entropy is conditional on the witness) - correct notion.
- the conditioning set is "opened columns + ONE linear combination of the rows' seeds". The paper justifies this by: "The linear combination accounts for the folded codeword, which determines everything that later messages reveal about the oracle" (zook.txt:5133-5137) and "The view of the verifier depends on the seeds r_i only through the at most t_i opened columns of f_i and through the folded seed r-bar_i" (zook.txt:5212-5214). This is true in Zook because sumcheck messages are functions of message+mask only (not of seeds), and everything downstream is a function of the folded row.
- needs `K >= 2` for any entropy: `|N_c| >= |R|^{K-1}`. With K = 1 the folded row IS the row and it is fully determined. Entropy comes from interleaving: (K-1) field elements per unopened column.
- needs `t + 1` seeds: with `t` seeds and `|S| = t`, `q^_i` has no freedom and `f_i(x)` is a deterministic function of `(f_i[S], v_i)`: the dangerous middle case.

### Lemma B.2 (hiding; zook.txt:5183-5203)
`H` a random oracle, leaf digest at position x is **`H(x, f(x))`**. Let `f in Sigma^m` and `z` be jointly distributed and independent of `H`, where `z` determines a set `S subset [m]`, and `kappa >= 0` such that `Pr[f(x) = sigma | z] <= 2^{-kappa}` for every `x not in S`, every `sigma`, every value of `z`. Let `h_x := H(x, f(x))` and `(u_x)_{x not in S}` independent uniform strings. For every algorithm `A` making at most `T` queries to `H`, the outputs of `A^H(z, (h_x)_{x not in S})` and `A^H(z, (u_x)_{x not in S})` have statistical distance at most **`T * 2^{-kappa}`**.

Then (zook.txt:5205-5208): internal Merkle nodes, root, authentication paths are computed from leaf digests, so "the commitment to f and the openings of the positions in S can be simulated from z and uniform strings, provided that z contains the opened symbols f[S]."

Application (zook.txt:5209-5220): with `K = 2^{k_i} >= 2`, every unopened column takes each value with probability `<= |F|^{-1}`; with `kappa = log2|F|` "the commitment to each f_i is hiding without salts". Last oracle: lemma applied to `2^{k_n} + 1` rows including the base-case mask row.

Notes on B.2 (DERIVED remarks):
- `z` must be the *entire* rest of the view (and, for ZK, the witness, since the distinguisher knows it). B.1 supplies min-entropy conditional on exactly that.
- Error is `T * 2^{-kappa}`: computational-flavoured (query-bounded) statistical ZK, same shape as BCS with salts (`T * 2^{-saltbits}`). With `kappa = 128` (one field element of residual entropy) this is `T / 2^128`; a 32-byte salt gives `T / 2^256`. If the residual rank is `rho` field elements, `kappa = 128 * rho`.
- The position `x` inside the hash is used: each oracle query can hit at most one leaf, and equal symbols at different positions give independent digests. Without the position (Hinoki's `hash_salted_leaf(row, salt)` = BLAKE2s(personal; salt || row), commitment.rs:607-611, no index), the statement must change: bound becomes `T * m * 2^{-kappa}` (a query can match any of the m leaves; m = 131,072 and 65,536 in Hinoki = 17 and 16 bits) PLUS the probability that two distinct unopened positions carry equal rows (digest equality would be visible in real, absent in simulated), which needs the pairwise condition `Pr[f(x) = f(x') | z] small`, i.e. `(A_x - A_x')` restricted to `ker V` nonzero. Cheap fix: put the row index (and level) into the leaf hash, as Zook does. **Recommended protocol tweak if salts are removed.**

---------------------------------------------------------------------------------------------------

## 3. BEEP and BitZ (PAPER)

### BEEP
- Construction 4.1 (beep.txt:909-953): IOR from `R_{C^{==2}}` to `R_C`. Round 1: verifier sends `z`, prover replies `b_1 = phi_z(f_1*)`, `b_2 = phi_z(f_2*)` in `F^m` (DEEP/zero-evader evaluations of the two half-messages, **in the clear**). Round 2: prover sends quadratic `h(X) = sum_b MLE[f](X,b) MLE[v](X,b)` in the clear; verifier checks `h(0)+h(1) = mu`, sends alpha; `g = (1-alpha) f_1* + alpha f_2*`. Round 3: batching `gamma in F^{m+1}`.
- Construction 4.5 (beep.txt:1032-1090): log k folds, then code switching "[CFW26, Construction 9.9], **without zero-knowledge**": prover sends `g' = Enc_{C'}(g)` (deterministic, **no fresh randomness, no OOD pad**), OOD answer `b' = phi'_{z'}(g)` in the clear, `Q` in-domain queries `g(x_i)` obtained by querying `f` and folding.
- Theorem 4.6 (beep.txt:1097-1127): completeness + RBR knowledge soundness only, errors `kappa_{j,1} = (M L_j)^3 eps_j / (delta n + 1)^2`, `kappa_{j,2} = (delta n + 1 + 2 L_{j-1})/|F|`, `kappa_{j,3} = L_j/|F|`, `kappa'_1 = (L')^2 eps'/2`, `kappa'_2 = (1-delta)^Q`, `kappa'_3 = L'/|F|`. No ZK statement anywhere in the paper (grep: the only occurrences of "zero-knowledge"/"zk" are the three disclaimers and two bibliography entries).
- What a BEEP opening reveals (all in the clear, all F-linear in the committed message): per fold `2m` DEEP evaluations + the round polynomial (2 free coefficients); per code switch `m'` OOD evaluations of the folded message + `Q` opened columns (K symbols each); at the end the final message.
- What BEEP keeps from Zook: fold-by-interleaving + sumcheck-claim batching + code switching blueprint (Zook Thm 9.12). What it drops: mask polynomial, spare coordinates, row seeds, private zero-evader/OOD pad, fresh randomness in the switched oracle, masked base case. What it adds: a DEEP round before every fold.

### BitZ
- Section 7.3 (bitz.txt:3829-3850): SHA-256 + ECDSA benchmark; "BitZ currently does not support zero-knowledge". Also bitz.txt:3740-3743.
- PCS (bitz.txt:265-268, 2177-2180; Table 10 at 3768-3795): commit to `Pack_nu(bits(f))` over `F_{2^nu}` with a hash-based scheme (WHIR / Ligerito columns in the tables); ring switching [DP23, DP24] turns claims on bits into a packed inner-product claim `<u, g> = mu` (relation (42)); Phase 4 runs an IOPP. No masking, no salts, no hiding lemma.

Consequence: "it should follow the way BCS and BEEP argue ZK" - BEEP does not argue ZK. The relevant precedent is BCS (salts) and Zook (masks, seeds, Appendix B).

---------------------------------------------------------------------------------------------------

## 4. The standard lemmas, stated precisely (DERIVED unless marked)

Let `F` be a finite field, `p` uniform in `F^n` (the random coordinates), everything else fixed (public data and witness).

**Lemma U (joint uniformity).** If `view = V p + c` with `V in F^{s x n}` of full row rank `s`, then `view` is uniform in `F^s`, for every `c` (so independent of the witness-dependent shift). In general `view` is uniform on the coset `c + im V`, so the view distribution is witness-independent iff `c(w) - c(w')` in `im V` for all witnesses `w, w'` of the same statement.
- RS special case = Zook Lemma 3.29 (PAPER): polynomial of degree `< d` whose `t` lowest coefficients are uniform: any `t` evaluations at distinct points are jointly uniform, because the `t x t` Vandermonde block is invertible. Same for any MDS code with the random coordinates forming an information-set-like block: any `t` codeword symbols restricted to `t` random message coordinates form an invertible matrix. For *non-evaluation* functionals (DEEP at out-of-domain points, sumcheck coefficients, folds) there is no automatic guarantee; one needs the actual rank.

**Lemma G (residual entropy; generalizes Zook B.1).** Let `leaf = A p + a` with `A in F^{k x n}`. Conditioned on `view = v` (any `v` in the support), `leaf` is uniform on a coset of `A(ker V)`, a subspace of dimension `rho := rank [V; A] - rank V`. Hence `Pr[leaf = sigma | view] <= |F|^{-rho}`, with equality on the coset. In particular:
- `rho = 0` iff `rowspace(A) subset rowspace(V)` iff `leaf` is a deterministic affine function of the view (given the witness).
- `rho >= 1` gives conditional min-entropy `>= log2|F|` = 128 bits for the *whole row*, which is all that hashing the whole row needs (individual lanes of the row may be determined).
Proof: given `V p = v - c`, `p` is uniform on a coset of `ker V`; apply the linear map `A`.
Zook B.1 is the instance: `p` = all row seeds, `V` = (opened columns) + (seed combination), `A` = column at x; `A(ker V) = N_c * Z(x)`.

**Lemma D (dangerous middle case, precise).** Write every functional on the masked message as (pad part, witness part). Suppose `rho = 0`, i.e. `A = Lambda V` on the pad coordinates. Then `leaf = Lambda * view + psi(w)` where `psi` is the pure-witness functional `a(w) - Lambda c(w)`. If `psi` is constant on the witnesses of the statement (e.g. zero, or fixed by the public claim), the leaf is computable from the view and the simulator can compute it too: harmless. Otherwise the unsalted digest `H(leaf)` is a test oracle for `psi(w)`: NOT zero knowledge whenever `psi(w)` is guessable. With salts this case is harmless. So **unsalted-ZK = salted-ZK + for every unopened leaf: (rho >= 1) or (psi public)**.

**Effect of interleaving.** A leaf is a column of K lane symbols; `A_x` has K rows. Opening a column discloses K functionals (cost K ranks of pad budget, but only "one query" against each lane's Vandermonde budget). More lanes = more potential residual rank per unopened leaf (up to K), which is where Zook's `|F|^{-(K-1)}` comes from.

**Effect of folding.** `Fold(codeword, gamma) = Enc(Fold(message, gamma))` (Zook Lemma 3.34). Everything revealed after a full fold of the K lanes is a function of ONE linear combination of the lanes (`c = eq(., gamma)`), so it can remove at most 1 of the K dimensions of each unopened column: that is the `N_c` in B.1. If the folded message is later revealed completely (final message), each unopened column of the previous oracle keeps at most `K - 1` dimensions. Disclosures made *during* the fold (BEEP's DEEP evaluations of partial folds, sumcheck coefficients) are NOT functions of the fully folded row and must be counted separately (Zook has none of these depending on seeds; Hinoki/BEEP does).

---------------------------------------------------------------------------------------------------

## 5. Mapping to Hinoki, and where Zook's proof does not transfer

### 5.1 Hinoki facts (code)
- Compact mask (`compact_mask.rs`): `PAD_WORDS = 2048` (line 18). Masked message = `(p[0..2048), 0...0, data_i + scale_i * p[pad_i])` (lines 84-99): pads occupy message words `0..2047`; words `2048..first_block` are zero; every word from `first_block` on gets one scaled pad. Pad index and nonzero scale come from a public XOF of the mixer seed (lines 53-78); within a final lane the pads are distinct and never from the same final lane (`i % final_lanes != lane`, line 61). `final_lanes = 2^(packed_log - final_log)` (mod.rs:198-204). Mixer seed is sent in the clear (`Binding.mixer_seed`, mod.rs:30-33).
  So with `m(p, w) = (p, 0, w + S p)`, **everything is affine in p in F^2048 given the witness**; Lemma G applies with `n = 2048`.
- Lane layout (commitment.rs:93-103, 204-216): message word `i` is coefficient `i / lanes` of lane `i mod lanes`; a Merkle leaf = the `lanes` symbols at one evaluation point (commitment.rs:2). Level 0: 16 lanes (`FIRST_FOLD_LOG = 4`, mod.rs:25). So the 2,048 pads are the **lowest 128 coefficients of each of the 16 level-0 lanes** (novel-basis coefficients) - structurally like Zook's seeds, with 128 > 37 queries.
- Opening (mod.rs:769-1005), all disclosed values are F-linear in the masked message:
  2 binding evaluations (mod.rs:28, 276-283); per fold: `2 * fold_samples` DEEP evaluations (mod.rs:831-844) + 2 round-polynomial coefficients (mod.rs:845-853); after level 0: new Merkle root + `binding_samples` pin evaluations of the folded message (mod.rs:905-921); queried rows: `queries * lanes` words at level 0, `queries * (lanes - 1)` at the final level (mod.rs:942-949); final message `2^final_log` words in the clear (mod.rs:899-904); plus sibling hashes and one 32-byte salt per opened row (mod.rs:950-959).
- `view_count()` (mod.rs:143-163) counts exactly these field elements; `Policy::new` requires `view_count() <= PAD_WORDS` (mod.rs:131-134). Tests: 1,496 for `Policy::new(16,[6,7],18,4,33_427,None)` with 39/34 queries (mod.rs:1150-1158); 1,182 and 1,136 for the 2^15 profiles, the latter with 37/28 queries (mod.rs:1162-1171).
- My recount for the documented profile (32,768 words; level 0: rate 1/64, 16 lanes, 131,072 leaves, 37 queries; level 1: 2,048 words, rate 1/256, 8 lanes, 65,536 leaves, 28 queries; final 256 words; protocol.md:280-292): `2 + (2*(6+6+5+5) + 8) + 37*16 + 2 + (2*(5+5+5) + 6) + 28*7 + 256 = 2 + 52 + 592 + 2 + 36 + 196 + 256 = 1,136`. Matches the test. Pad slack: `2048 - 1136 = 912` dimensions.
- The intermediate (level-1) oracle is `commit(new_params, &state.message)` (mod.rs:908-911, 432-434): a salted Merkle tree over the RS encoding of the folded message with **no fresh field randomness** (BEEP style, not Zook style). The salt seed is fresh, the codeword is a deterministic function of the folded masked message.
- Leaf hash: `BLAKE2s(personal "HinokiA1"; salt || row)` (commitment.rs:452, 607-611); **no position, no level** in the input. Salts are an XOF stream from one 32-byte seed per commitment (commitment.rs:148-150, 759-775).

### 5.2 Differences from Zook that block a verbatim use of Appendix B
| | Zook (App. B) | Hinoki |
|---|---|---|
| Row randomness | independent seed per row, `t+1` lowest coefficients, used nowhere else | 2,048 pads shared: 128 lowest coefficients per level-0 lane AND reused (scaled) in ~30k higher coefficients across lanes |
| New oracle after fold | fresh mask + seeds `r'` (`t'+1` per row) + OOD pad | no fresh randomness; level-1 codeword is a function of the folded message `g` |
| Per-lane direct pads vs queries | `t_i + 1 > t_i` at every level | level 0: 128 > 37 OK; **level 1: folded pads are the lowest 128 words of g = 16 coefficients per level-1 lane, but 28 queries > 16**. Level-1 hiding cannot come from "seed" coefficients alone; it must come from the reused pads in the high coefficients |
| What the view reveals about seeds | opened columns + folded seed only | opened columns + DEEP evals of partial folds + round polynomials + binding/pin evals + level-1 rows + full final message (1,136 functionals on the same 2,048 pads) |
| Final message | one-time-padded by a fresh full mask codeword | 256 words of the folded masked message in the clear, hidden only by the pads inside them |
| Leaf hash | `H(x, f(x))` | `H(salt, row)`, no index |
| Salted-ZK baseline | proved (perfect HVZK) | open (protocol.md:353-361) |

### 5.3 What CAN be said (DERIVED)
- Unconditionally (before conditioning on the view) every level-0 leaf has entropy: lane `l`'s value at any point contains `p[l] * X_0(x)` with `X_0 = 1` (scaled_at pushes `weight` first, commitment.rs:292-295). This is not the relevant quantity.
- By Lemma G the exact residual entropy of leaf x given (view, witness) is `128 * rho_x`, `rho_x = rank[V; A_x] - rank V` over the 2,048 pad coordinates. `rho_x` depends on the mixer seed, all fold challenges, DEEP points, and query positions.
- Idealized model WITHOUT pad reuse (S = 0, pads only in the low 128 coefficients of each lane): a Zook-B.1-style argument does go through for level 0. After conditioning on 37 opened columns each lane keeps a free quotient polynomial of degree `< 128 - 37 = 91`; the functionals `u (x) ev_x` (u in F^16) modulo {`eq_gamma (x) anything`} and modulo {`anything (x) ev_z`, z among the <= 24 out-of-domain points, independent of `ev_x` because 25 <= 91} have dimension 15; the 8 round-polynomial coefficients remove at most 8. So `rho_x >= 7` in that idealized model (896 bits). This is NOT a proof for the real compact mask, where pads re-enter through S; it shows where the slack is and that the reuse is the only obstruction at level 0.
- Level 1 has no such idealized argument (16 direct coefficients < 28 queries); it needs: the map pads -> g (nonzero coordinates of the folded message, about `128 + (2048 - first_block/16)` of them) has (nearly) full row rank over the random scales, so that g is close to uniform on its support given the witness; then an MDS count on g's RS code.
- Deterministic MDS counting alone cannot give `rho_x >= 1` for every x: the 912-dimensional space of view-preserving pad changes maps injectively to codeword differences vanishing on the opened rows; a nonzero difference can vanish (all 16 lanes) on up to 2,047 rows, and the count only bounds the number of rho = 0 rows by about `2048 - 912/16 - 37`. So a probabilistic (over scales / challenges) rank argument or a computation is needed. OPEN.
- Cheap exact test for one concrete transcript (for whoever runs experiments): `rho_x >= 1` iff some `k in ker V` has `Enc(k, 0, S k)` nonzero in row x. Pick a random `k` in `ker V` (one 1,136 x 2,048 elimination over GF(2^128)), encode the difference message once at each level, and check that every unopened row is nonzero (false negatives with probability `<= 2^-128` per row). The same encoding also tests the pairwise condition (all unopened rows distinct) needed if the leaf hash stays position-free. To test the dangerous case of Lemma D one also needs the witness parts.

### 5.4 Shape of the theorem that is actually supportable
Random-oracle model, leaf hash a random oracle independent of the Fiat-Shamir oracle (domain separation exists: personalization `HinokiA1` / `HinokiN1`).

*Conditional theorem (follows from Zook Lemma B.2 + Lemma G; DERIVED, not machine-checked).* Let `eps_salted` be the ZK error of salted Hinoki's underlying view (everything except salts and unopened-leaf digests). Let `E` be the event (over mixer seed, pads, verifier challenges, query positions) that some unopened leaf at either level has `rho_x = 0` without being view-computable (Lemma D). Then for any distinguisher making `T` leaf-hash queries, unsalted Hinoki with **position-bound** leaf hashes is ZK with error at most
`eps_salted + Pr[E] + T * 2^{-128 * rho_min}` (`rho_min >= 1` outside E);
with the current position-free leaf hash, at most
`eps_salted + Pr[E] + Pr[two unopened leaves of one tree are equal] + T * (m_0 + m_1) * 2^{-128 * rho_min}`, `m_0 = 131,072`, `m_1 = 65,536`.
Compare salts: `T * 2^{-256}`-type term and no condition E. So even in the best case removing salts changes a `T/2^256` term into `T/2^128` (if `rho_min = 1`) unless a larger `rho_min` is proved.

*Open inputs:* (i) `eps_salted` (protocol.md section 10 says open); (ii) `Pr[E]` small - the per-leaf rank condition at both levels, a new condition not implied by (i); (iii) pairwise distinctness or adding the index to the hash.

*Protocol tweaks that would make it provable in Zook's way:* (a) hash `(level, index, row)`; (b) give each lane of each committed oracle dedicated, non-reused low-degree random coefficients numbering at least (#queries to that oracle + 1) - at level 0 this exists already in spirit (128 vs 37) but is entangled by reuse; at level 1 it would need >= 29 fresh coefficients per lane (8 * 29 = 232 fresh words in the 2,048-word intermediate message) or reliance on reuse; (c) alternatively keep salts on the level-1 tree only.
