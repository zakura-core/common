# HinokiZK: machine-checked lemmas for "Hinoki without Merkle leaf salts"

Question studied: does the Hinoki proof system stay zero knowledge if the per-row Merkle leaf salts
are removed (leaf = H(row))?

**This library does not answer the question.** The written analysis (`notes/synthesis.md`) gives a
*conditional* theorem in the random-oracle model against query-bounded distinguishers, with two open
hypotheses:

- **A4**: zero knowledge of the clear (non-hash) view with the compact mask. Open, and needed with
  salts too.
- **A5**: the row condition. The probability `beta` that some unopened Merkle row is in the bad
  class B is not bounded.

The Lean code checks the abstract lemmas of that argument and how they compose in a finite linear
model. It proves nothing about Hinoki's concrete matrices, and neither A4 nor A5.

## Build

- Toolchain: Lean 4 `v4.37.1` (`lean-toolchain`), Mathlib `v4.37.1` (`lakefile.toml`, pinned in
  `lake-manifest.json`).
- Commands:

  ```sh
  export PATH=$HOME/.elan/bin:$PATH
  cd crates/hinoki/formal
  lake exe cache get   # optional, see below
  lake build
  ```

- **Mathlib cache.** `lake exe cache get` downloads prebuilt Mathlib `.olean` files from
  `cache.mathlib.org` (the Mathlib sources themselves come from `github.com`, and elan fetches the
  toolchain from `github.com` / `releases.lean-lang.org`). In the environment where this was
  written the cache host was blocked by the proxy, so Mathlib was compiled from source
  (18,445 targets, several hours on 4 cores). With the cache the whole build takes minutes; the
  twelve `HinokiZK` modules themselves compile in well under a minute.
- Never run `lake update`: it would move the pinned Mathlib revision.
- Expected output: `Build completed successfully`, with `info:` lines from the `#print axioms`
  commands at the end of each file, all showing exactly `[propext, Classical.choice, Quot.sound]`.
  Lake also prints one notice per import ("designed for use with the module system"); these are not
  Lean warnings about the proofs.
- Check for forbidden constructs:
  `grep -nw 'sorry\|admit\|axiom\|native_decide\|unsafe\|opaque' HinokiZK/*.lean` matches only
  header and section comments that say "no `sorry`" or "no `native_decide`" (14 lines in 13 files). (`-w` matches whole words, so the `#print axioms` lines
  do not match.) An independent audit also ran `Lean.collectAxioms` on every constant in the
  `HinokiZK` namespace: all depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Layout

| File | Content | Lemma of `notes/synthesis.md` |
|---|---|---|
| `HinokiZK/Basic.lean` | overview only, no declarations | |
| `HinokiZK/Coset.lean` | linear algebra of the row condition | L1, L2, L3, L4 |
| `HinokiZK/LeafHiding.lean` | position-free random-oracle leaf hiding | L5 |
| `HinokiZK/PositionBound.lean` | position-bound leaf hiding | L5 variant (Zook Lemma B.2) |
| `HinokiZK/RandomPoly.lean` | polynomial with dedicated random coefficients | L10, single lane |
| `HinokiZK/RankGeneric.lean` | Schwartz-Zippel for rank drops | L8, abstract core |
| `HinokiZK/GenericRank.lean` | generic rank in the mixer scales: transversal lower bound, degree-1 Schwartz-Zippel on a grid, specialisation | `notes/beta-research.md`: Theorem R, and step (ii) of Theorem T (abstract cores) |
| `HinokiZK/Main.lean` | composition: the leaf-hiding hop under the row condition | section 3 / hop G2 -> G3 of section 4 |
| `HinokiZK/Numbers.lean` | arithmetic of the Recovery instantiation | section 3, 5.3, 5.6 |
| `HinokiZK/TwoTier.lean` | two-tier composition (bad event + bound outside it), averaging over the public datum | `notes/target100.md` section 3 (Theorem 2T, Corollary G), abstract |
| `HinokiZK/Hybrid.lean` | leaf oracle of the hybrid: unsalted level-0 leaves, salted level-1 leaves | `notes/target100.md` section 10 item 1(e) |
| `HinokiZK/HybridNumbers.lean` | arithmetic of the hybrid and of Theorem L0+ (c) | `notes/target100.md` sections 3, 4 |
| `HinokiZK/HybridReal.lean` | leaf hop of the hybrid with one coefficient for both leaf families; arithmetic of the pinned geometries at 3,072 pads | `notes/real3072.md` section 4, `notes/r3k-tier2.md` section 9 |
| `HinokiZK/ClearView.lean` | linear core of the clear-view reduction (A4 of the salted protocol): the condition (CV) is equivalent to equal pad-fibre counts for data vectors with the same claim value (`CV.card_fibre_eq`, `cv_of_card_fibre_eq`, `cv_iff_card_fibre_eq`), and implies the row form (`CV.row_form`). Abstract; it does not prove (CV) or any rank statement for Hinoki's matrices | `notes/cv-reduce.md` section 5; `notes/clearview.md` section 3; status of (CV) itself: `notes/rankstmt.md` |
| `HinokiZK/PrivateReserve.lean` | the matching theorem of the mixer rule change P_80 ("private reserve": mixed positions never select pads below 1,280; **not in the crate**), for an abstract model under the ideal law: for per-lane uniform injections of the mixed blocks into at least 1,778 candidates, the fraction of mixers for which some admissible family of pad words, mixed words and mixed blocks has no saturating matching is at most `pPriv` (`theoremP`); numerically at most 2^-310 / 2^-311 / 2^-319 (`theoremP_P80_310`, `_311`, `_319`; `table_*` for the eight pinned sizes). Abstract: 128 final lanes; that the patched `Layout::visit` realises the model, the real sampler, and the link to `RuleP.IsSatMatching` are paper | `notes/rulep.md` sections 2, 3; `notes/rp-leanhall.md`; Theorem P of `notes/rs-mixer.md` 5.1 |
| `HinokiZK/RuleP.lean` | the chain from a matching to the rank statement to (CV), abstract: Lemma 2 with deficiency 0 (`lemma2_transversal`), Lemma 1 (a) with d = 1 (`matching_card_rank_lt_le`), Lemma U (`lemmaU`), row form implies (CV) (`rowCV_imp_CV`), the union-bound composition from named hypotheses (`eps_cv_le`, `eps_cv_le_rho`), the arithmetic of the headline numbers (`headline_*`). Every fact about Hinoki (Theorem F, Lemma 5.1, Proposition C, Theorem P, the degree counts, the product experiment) is a hypothesis; `headline_3692` is arithmetic for a figure that is not a bound (its hypothesis is false on explicit position sets) | `notes/rulep.md` sections 2, 3; `notes/rp-leanrank.md`; Corollaries P16 / P17 of `notes/rs-mixer.md` |
| `HinokiZK/UnsaltSound.lean` | hash-level core of the SOUNDNESS argument for removing the level-0 leaf salts (hybrid `P_h`; **not in the crate**), abstract: Merkle binding at a fixed position with an explicit collision finder, for plain, salted, fixed-salt and position-bound leaves (`binding`, `salted_binding`, `fixedSalt_accepts_iff`, `posBound_binding`), for partial trees (`pt_binding`, `pt_compat_or_coll`) and for both trees under one hash on tagged inputs (`two_tree_binding`); counting for a uniformly random function and a deterministic adaptive querier (`bad_count`, `collision_count`, `guess_count`); a union-bound composition whose Hinoki-specific hypotheses are not proved (`soundness_compose`). **It does not prove `P` or `P_h` sound, and it does not contain the relative theorem "`P_h` is as sound as `P`", which is a paper proof** | `notes/unsalt-sound.md` sections 2, 3; `notes/us-lean.md` |
| `HinokiZK/RankCheck.lean` | rejection-sampling core of the zero-knowledge theorem for a prover that checks the rank condition on its own proof and restarts (**the check is not in the crate**), abstract: conditioning on a public predicate costs the joint difference divided by its probability (`cond_close`, `checked_close`, `checked_sufficient`); the retry count is geometric and independent of the released view, which has the conditional law (`pr_retry`, `retry_view_factorise`, `released_cond`); the loop capped at `n` attempts costs `n` times the one-attempt difference with no division, for events on (retry count, released view) and on (released view or abort) (`releasedAt_close`, `released_close`, `released_or_abort_close`); compositions `capped_composed`, `checked_composed`; with `ClearView.CV`, a check that implies CV gives equal laws of the released (datum, view) (`opening_checked_exact`, `opening_composed`); arithmetic of the three quoted forms from their constants as hypotheses (`arith_exact_capped`, `arith_wallet_capped`, `arith_wallet_uncapped`). **Nothing in it mentions Hinoki's mixer, row model, the exact check, RC13 or M13, or the hash model** | `notes/rankcheck.md` sections 3, 4; `notes/rc-lean.md`; `notes/rc-theorem.md` |
| `experiments/rank/` | Rust rank harness (not Lean; see its own README) | C1 (computed evidence) |
| `notes/` | the written analysis: synthesis, attempts, reviews, round-2 notes | |

Probabilities are cardinality (in)equalities over finite types with denominators cleared; no measure
theory is used.

## Theorem map

`d` is `excess V A = rank (V x A) - rank V`. All names are in namespace `HinokiZK`.

### Coset.lean (L1-L4)

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `card_fiber_eq_zero_or`, `card_fiber_of_mem` | `#{r : V r = c, A r = sigma}` is 0 or `\|ker (V x A)\|` | L1 |
| `card_view_fiber`, `card_ker_eq` | `#{r : V r = c} = \|ker (V x A)\| * \|F\|^d` for attainable `c` | L1 |
| `card_fiber_mul_le` | `#{V r = c, A r = sigma} * \|F\|^d <= #{V r = c}`, i.e. `Pr[A r = sigma \| V r = c] <= \|F\|^-d` | L1 |
| `card_fiber_mul_eq`, `card_reachable` | equality on attainable values; exactly `\|F\|^d` compatible row values | L1 ("equality on a coset") |
| `excess_eq_zero_iff_exists_comp` | `d = 0` iff `A = Lambda o V` | L2 |
| `trichotomy` | exactly one of the classes H, S, B holds | L2 |
| `isBad_iff` | class B iff `A = Lambda o V + psi` with `psi` pad-free, nonzero | L2 |
| `excess_le_excess_prod_add_card` | adding or deleting `k` view rows changes `d` by at most `k` | L4 |
| `le_of_inf_eq_claim`, `not_isBad_of_queries_plus_one` | the "queries + 1" criterion excludes class B | L3 |

### LeafHiding.lean and PositionBound.lean (L5)

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `LeafHiding.leafHiding_abs` | advantage `<= (q + \|J_S\|) * Sum_i eps_i + delta` for a `q`-query adaptive distinguisher; hidden labels `H(X_i)` versus uniform, simulable labels `H(rec_j(z))` | L5 |
| `LeafHiding.leafHiding_real_le`, `leafHiding_ideal_le` | the two one-sided forms | L5 |
| `LeafHiding.leafHiding_abs_of_injective` | the case of pairwise distinct hidden rows (`delta = 0`) | L5 |
| `LeafHiding.swap_involutive`, `realAcc_eq_idealAcc_swap`, `hit_count` | the swap involution, replay, and hit count | proof steps of L5 |
| `PositionBound.position_bound_leaf_hiding_abs` | with leaf hash `H(i, row_i)`: advantage `<= q * max_i eps_i`, no distinctness term | L5, position-bound remark (Zook B.2) |
| `PositionBound.position_bound_leaf_hiding_sup`, `_mul`, `position_bound_leaf_hiding`, `card_bad_mul_le` | per-leaf `max` form, one-sided forms, identical-until-bad, hit count | proof steps |
| `PositionBound.guessBound_uniform` | the guessing hypothesis is satisfiable | sanity check |

### RandomPoly.lean (L10, single lane)

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `evalMap_bijective`, `card_coeffs_of_evals`, `card_coeffs_of_evals_add` | `t` random coefficients give `t` jointly uniform evaluations, for every message | L10 (1) |
| `card_coeffs_of_evals_succ`, `card_coeffs_of_evals_and_new`, `residual_uniform` | with `t + 1` coefficients a further evaluation is exactly uniform given `t` openings | L10 (2), Zook B.1 threshold |
| `new_eval_eq_lagrange`, `new_eval_determined`, `card_new_values_eq_one` | with exactly `t` coefficients a further evaluation is determined | L10 sharpness |

### RankGeneric.lean (L8, abstract core)

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `totalDegree_det_le` | degree of a minor `<=` sum of row degrees | L8 step 1 |
| `card_eval_eq_zero_le` | Schwartz-Zippel in counting form | L8 |
| `card_det_eval_eq_zero_le`, `card_rank_lt_le`, `card_rank_ge_ge` | one certificate point implies rank `>= r` for all but a `(sum deg)/\|F\|` fraction of challenges | L8 |

### GenericRank.lean (abstract cores of Theorems R and T of `notes/beta-research.md`)

Model: `σ` = mixed positions (one scale variable each), `n` = pads, `π : σ → n` the pad selection,
`padMatrix ΦP ΦM π i j = C (ΦP i j) + Sum_{p : π p = j} X p * C (ΦM i p)` for scale-free
functionals with pad part `ΦP` and mixed part `ΦM`. `genericRank M` is the rank over the fraction
field of `MvPolynomial σ F`. `S` is any finite subset of the field (`F`, or `F \ {0}` for scales).

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `det_add_smul_columns` | `det [A_j + u_j B_j] = Sum_T (Prod_{j in T} u_j) det [B_j (j in T), A_j (else)]` | Theorem T (ii), multilinearity |
| `coeff_det_optionX`, `det_optionX_ne_zero` | with distinct variables on the chosen columns, the multilinear coefficient of the determinant is the determinant on the chosen coordinates | Theorem T (ii), coefficient extraction |
| `transversal_minor_ne_zero`, `transversal_le_genericRank` | a partial transversal of the pad clusters on which the scale-free matrix is nonsingular gives a nonzero polynomial minor of `padMatrix`, so `a_gen >= k` | Theorem T (ii) = Lemma L |
| `exists_minor_ne_zero`, `le_rank_of_minor_ne_zero` | over a field, rank `>= r` iff some `r x r` minor is nonzero | used in Theorem R |
| `rank_map_eval_le_genericRank` | specialisation never increases rank | Theorem R, first line of the proof |
| `card_eval_eq_zero_grid_le` | Schwartz-Zippel on `S^σ`: at most `deg * \|S\|^(\|σ\|-1)` zeros | Theorem R |
| `card_rank_lt_grid_le`, `card_rank_lt_univ_le`, `card_rank_lt_units_le`, `card_rank_lt_units_le'` | entries of degree `<= 1` and a nonzero `k x k` minor: rank `< k` on at most `k * \|S\|^(\|σ\|-1)` points; on `(F*)^σ` at most `k * (\|F\|-1)^(\|σ\|-1)`, a fraction `k/(\|F\|-1)` | Theorem R, events `E_view`, `E_x` |
| `card_rank_lt_genericRank_le` | the same with `k = genericRank M`, no minor supplied | Theorem R |
| `card_excess_lt_le` | outside at most `genericRank V' * \|S\|^(\|σ\|-1)` points, `rank V'(θ) - rank V(θ) >= genericRank V' - genericRank V` | Theorem R, `d_x(s) >= d_x^gen` |
| `rank_eval_ext_le_of_generic_eq` | if `genericRank V' = genericRank V` and the view has its generic rank at `θ`, the row adds no rank at `θ` | Theorem R, gen-S step |
| `transversal_card_rank_lt_le` | transversal of rank `k` implies pad rank `< k` on at most `k * \|S\|^(\|σ\|-1)` scale vectors | Lemma L + Theorem R |

Not in this file: the union bound over rows (a finite sum of the bounds above), steps (i), (iii)
(Rado), (iv) of Theorem T, Theorem C, Proposition F, that Hinoki's view has the form `padMatrix`
(read from `compact_mask.rs`: `message[pos] = word + scale * message[pad]`, not formalised), and
any bound on `Pr[not Hall]`.

### Main.lean (composition)

Model: pads `r` uniform on a finite space `E`; data `delta` in a finite type `Dat`; masked message
`G r + iota(delta)` with `G` linear and `iota` arbitrary; the distinguisher sees the data and the
clear linear view `Vu m`; leaf `x` has row `Au x m`. All public data (mixer, challenges, positions)
are fixed.

| Lean theorem | Statement in words | Written lemma |
|---|---|---|
| `Main.card_guess_mul_le` | `Pr[row = k \| data, view] <= \|F\|^-d` in the model | L1 with the affine data shift |
| `Main.RowCondition` (structure) | no leaf is class B; every class-H leaf has excess `>= d` | `Good(z)` of section 2, without the pair clause |
| `Main.RowCondition.exists_recompute` | under it, every non-hidden row is `Lambda_x o view` | L2; simulator step 2 |
| `Main.rowCondition_example` | the condition is satisfiable with a hidden leaf | sanity check |
| **`Main.unsalted_leaf_hiding`** | under `RowCondition`: real unsalted digests versus [uniform for class H, `H(Lambda_x view)` for class S] differ by at most `(q + n_S) * n_H * \|F\|^-d + delta` | hop G2 -> G3 (L1 + L2 + L5) |
| `Main.unsalted_leaf_hiding_weighted` | the same hop with per-leaf excess bounds `dx x`: `(q + n_S) * Sum_{x in H} \|F\|^-dx(x) + delta`. Hypotheses: recomputation maps `Lambda` for all non-hidden leaves (equivalent to "no class B") and `dx x <= excess` on class H | hop G2 -> G3 with `gamma <= Sum_x \|F\|^-d_x` |
| `Main.card_collision_mul_le` | `delta <= n_H^2 * \|F\|^-p` from pair ranks `>= p` (one row space) | pair bound of L1 |
| `Main.unsalted_leaf_hiding_explicit` | the two combined: `(q + n_S) * n_H * \|F\|^-d + n_H^2 * \|F\|^-p` | `(Q_L + n_S + \|I\|) gamma + delta` |
| `Main.unsalted_leaf_hiding_position_bound` | with a position-bound leaf hash: `q * \|F\|^-d` | section 9, recommendation 2 |
| `Main.idealised_position_bound` | unconditional: one polynomial with `t + 1` dedicated coefficients, `t` openings, position-bound leaves: advantage `<= q/\|F\|` for every message | L10 + L5 (section 5.7), single lane |

### Numbers.lean

| Lean theorem | Checked arithmetic | Where |
|---|---|---|
| `unopened_total` and neighbours | 131,035 + 65,508 = 196,543; 65 salts = 2,080 B; 3.3% of the proof | sections 2, 9 |
| `gamma_measured`, `gamma_measured_rat` | `131035 * 2^-2048 + 65508 * 2^-896 < 2^-879` | section 3 |
| `gamma_measured_weighted` | the same in the cleared-denominator shape of `Main.unsalted_leaf_hiding_weighted` (`Dmax = 16`) | section 3 |
| `gamma_common_d` | `2^-879 < 196543 * 2^-896 < 2^-878`: with one common `d = 7` (shape of `Main.unsalted_leaf_hiding`) the bound is about `2^-878.4`, not `2^-879` | audit remark |
| `pair_count`, `delta_pair_rank_one` | `(C(131035,2) + C(65508,2)) * 2^-128 < 2^-94` | section 3 |
| `gamma_worst_case` | `196543 * 2^-128 <= 2^-110.4` | section 3 |
| `gamma_per_node`, `delta_per_node` | `746 * 2^-128 < 2^-118.4`; `746^2 < 2^19.1`; `< 2^-108` | sections 3, 5.3 |
| `degree_sum`, `sz_union` | `9.07e5 < 2^19.8`; union over 196,543 rows `< 2^-90.6` | L8 |
| `scale_sz_union` | `2048 * 196544 / (2^128 - 1) < 2^-99.4` (also with 2062) | `notes/beta-research.md`, Theorem R |
| `sampling_bound` | `0.9961^769 < 0.05`, `0.995^600 < 0.05` | `notes/experiments-2.md` |

One correction found while checking: the synthesis quotes `2^-118.5` for the per-node bound
`746 * 2^-128`. The exact value is about `2^-118.46`, so `2^-118.5` is a rounding and not an upper
bound; `gamma_per_node` proves `< 2^-118.4` and that `746 > 2^9.5`.

### Hybrid: level-0 tree unsalted, level-1 tree salted (TwoTier.lean, Hybrid.lean, HybridNumbers.lean)

Added for the hybrid of `notes/hybrid.md` (level-0 salts removed, 28 level-1 salts kept; `37 * 32 =
1,184` bytes saved on the unit-test stand-in profile, `38 * 32 = 1,216` on the pinned
Recovery-ladder profiles). **These files check the composition and the arithmetic. They do not
prove that the hybrid is zero knowledge**: the rank statements, the random-oracle modelling of the
real prover, A4 and the bound on equal level-0 rows are outside them (list below). **All numerals
are those of the stand-in profile (N = 2^15); for the pinned Recovery circuits (N = 2^16, 2^17)
the first-tier bound that `tier1_total` evaluates has no proof at 2,048 pads**
(`notes/hybrid.md` section 6).

Model of `Hybrid.lean` (one fixed public datum, counting form): prover coins `(ω0, s)` uniform on
`Ω0 × (J1 → Salt)`; the view `z ω0` does not depend on the hidden salts `s`; hidden unsalted leaf
`x : J0` has preimage `inl (X0 ω0 x)`, hidden salted leaf `j : J1` has preimage
`inr (s j, X1 ω0 j)`, in the oracle domain `Rows0 ⊕ (Salt × Rows1)` (the two kinds of leaves are
hashed in disjoint domains: a modelling assumption). Hypothesis `hg0`, on the unsalted leaves only:
`Pr[row_x = σ | view] ≤ e0 x / M0`. Nothing is assumed about the salted rows `X1`.

| Lean theorem | Statement in words |
|---|---|
| `Hybrid.card_salt_coord_mul_le` | a uniform independent salt coordinate equals any value that does not depend on it with probability `<= 1/\|Salt\|` |
| `Hybrid.hybrid_guess` | every hidden preimage has guessing probability `<= e0 x / M0` (unsalted) resp. `<= 1/\|Salt\|` (salted, no hypothesis on the row) given the view |
| `Hybrid.hybrid_hit_count`, `hybrid_adaptive_hit` | `q` view-dependent points, resp. the points touched by a `q`-query adaptive run, hit some hidden preimage with probability `<= q * (Sum_x e0 x / M0 + n1/\|Salt\|)` (adaptive: `q + \|JS\|`) |
| `Hybrid.hybrid_leaf_hiding` | real digests versus uniform digests for all hidden leaves: advantage `<= (q + \|JS\|)(Sum_x e0 x / M0 + n1/\|Salt\|) + delta`, `delta = Pr[hidden preimages not pairwise distinct]` |
| `Hybrid.hybrid_collCount_mul_le` | `delta <= Pr[two hidden unsalted rows equal] + n1^2/\|Salt\|` |
| `Hybrid.hybrid_leaf_hiding_explicit`, `hybrid_leaf_hiding_pr` | the two combined, in counting form and as an inequality between probabilities in `Q` |
| `Hybrid.hybrid_leaf_hiding_explicit_of_injective` | if the unsalted hidden preimages are distinct by construction (position-bound level-0 hash): `(q + \|JS\|)(Sum_x e0 x / M0 + n1/\|Salt\|) + n1^2/\|Salt\|`, no pair clause |
| `Hybrid.hybrid_position_bound` | every leaf hash position-bound: advantage `<= q * max(E0/M0, 1/\|Salt\|)` |
| `Hybrid.linear_guess`, `hybrid_leaf_hiding_linear` | linear model of `Main.lean`: `dx x <= excess` gives `e0 x / M0 = \|F\|^-dx(x)`; the hop with `Sum_x \|F\|^-dx(x) + n1/\|Salt\|` |
| `TwoTier.two_tier` | `\|Pr_r[D and not E] - Pr_s[D and not E]\| <= Delta` implies `\|Pr_r[D] - Pr_s[D]\| <= Delta + max(Pr_r[E], Pr_s[E])` |
| `TwoTier.two_tier_real`, `two_tier_real_le` | with the joint bound for `D` and for its complement: `<= Delta + Pr_r[E]`; only the honest-prover bad-event probability enters |
| `TwoTier.two_tier_conditional`, `two_tier_conditional_le` | `\|Pr_r[D \| not E] - Pr_s[D \| not E]\| <= 2 Delta / Pr_r[not E] <= 2 Delta/(1 - eps)` |
| `TwoTier.averaging`, `averaging_const`, `graded` | per-public-datum bounds `delta(p) * Pr_r[pub = p]` on the good data sum to `Sum_p delta(p) Pr_r[pub = p]` (`<= delta`; Corollary G: `<= a Pr_r[E2] + b`) |
| `TwoTier.two_tier_composed`, `hybrid_composed` | per-datum tier-2 bound `delta` outside `E` and `Pr_r[E] <= eps` give `\|Pr_r[D] - Pr_s[D]\| <= delta + eps`; with further hops `e02 + (delta + eps) + e34` |
| `HybridNumbers.salt_bytes`, `salt_bytes_real`, `unopened` | `37*32 = 1184`, `28*32 = 896`, `38*32 = 1216`, `2^17 - 37 = 131035`, `2^16 - 28 = 65508` |
| `HybridNumbers.gamma_level0`, `gamma_salted`, `gamma_hybrid`, `gamma_hybrid_cleared`, `gamma_position_bound` | `131035 * 2^-256 < 2^-239`; `65508 * 2^-256 < 2^-240`; sum `= 196543 * 2^-256 < 2^-238` (and `196543^5 <= 2^88`, i.e. `< 2^-238.4`); position-bound `2^-256` |
| `HybridNumbers.delta_salt`, `constant_term`, `leaf_term_at_2_128` | `65508^2 * 2^-256 < 2^-224`; `2302 * 196543 * 2^-256 < 2^-227`; whole leaf term at `Q_L = 2^128` below `2^-110` |
| `HybridNumbers.challenge_count`, `challenge_term` | `14 + 7140 + 6540 + 39 + 15 + 18 + 1 + 1 = 13768`; `13768/(2^128 - 1) < 2^-114.25` |
| `HybridNumbers.ED_term`, `Q_one`, `Q_le` | `(131035 * 2074 + 13 * 2^17 + 78)/2^128 < 2^-99.97`; `Q_1 < 2^-100.78`; `Q_j <= 2^-219` for `j >= 2` |
| `HybridNumbers.tier1_total`, `tier1_total_2560`, `exponent_brackets`, `p14_certified_exceeds_5824` | the formula of Theorem L0+ (c) is `< 0.9138 * 2^-114 <= 2^-114.13`, GIVEN the matching tails `p_t` and `Pr[E_D]` as hypotheses; the hypothesis on `p 14` is `<= 0.5832 * 2^-117`, which the certified tail `2^-117.7784` satisfies (a first version had `0.5824`, which it does not) |
| `HybridNumbers.hybrid_total_at_2_100` | tier 1 + leaf term at `Q_L = 2^100`: below `2^-114` |

`HybridReal.lean` (added for the pinned circuits at `PAD_WORDS = 3072`, `notes/real3072.md`; the crate's
constant is 2,048):

| Theorem | Statement |
|---|---|
| `HybridReal.hit_count_pt`, `leafHiding_pt_abs` | L5 with a per-point hypothesis: if for every view and every oracle point the expected number of hidden leaves with that preimage is at most `B/M`, the advantage is `<= (q + \|JS\|) B/M + delta` |
| `HybridReal.hybrid_point`, `hybrid_mixed` | preimages `Rows0 ⊕ (Salt × Rows1)`: advantage `<= (q + \|JS\|) max(E0/M0, n1/\|Salt\|) + delta_0 + n1^2/\|Salt\|`; no hypothesis on the salted rows |
| `HybridReal.hybrid_mixed_position_bound`, `hybrid_mixed_position_free` | `E0` = the per-leaf bound and no `delta_0` (position-bound unsalted leaf); `E0` = the sum of the per-leaf bounds (position-free) |
| `HybridReal.hybrid_mixed_linear_position_bound`, `hybrid_mixed_linear_position_free` | linear model of `Main.lean`, excess `>= d` for EVERY hidden unsalted row: `max(\|F\|^-d, n1/\|Salt\|)` resp. `max(n0 \|F\|^-d, n1/\|Salt\|) + delta_0` |
| `HybridReal.Numbers.*` | `hidden_leaves`, `salt_bytes` (`38*32 = 1216`, `58*32 = 1856`), `view_rows` (1438, 1954, 1344 `<= 3072`), and 72 theorems `stated_*` / `meas_*`: the tier-2 totals of the three geometries are below the NEXT INTEGER power of two (e.g. `< 2^-171`); the two-decimal values of the notes come from a script, not from Lean |

`HybridReal.lean` says nothing about Hinoki's matrices, about the first tier (that the hidden level-0
rows have excess `>= 2` outside an event of probability `2^-112.65`; paper, `notes/real3072.md`
sections 2, 3), about the PRG and Fiat-Shamir hops, A4 or `delta_0`. Its numerals are inputs copied
from the output of `Policy::new`.

What these theorems do NOT cover:

- **The rank theorems.** That every unopened level-0 row outside the bad event keeps `d_x >= 2`
  (Theorem L0+ of `notes/target100.md`: Lemma P, Theorem R+, Proposition C, Theorem F, the lane
  lemmas, the matching bound) is a paper result. In Lean it is the hypothesis `hg0` / `hdx` of
  `Hybrid.lean` and the hypothesis `Pr_r[E] <= eps` of `TwoTier.lean`. `HybridNumbers.tier1_total`
  checks only the final arithmetic, and takes the matching tails `p_t` (an outward-rounded numerical
  certificate, `notes/hyb-inherit.md` 6.2, not machine-checked) and
  `Pr[E_D]` as hypotheses; the counts 13,768, 131,035, 1,192, 2,074 are inputs.
- **The random-oracle modelling.** The leaf hash is a uniformly random function on
  `Rows0 ⊕ (Salt × Rows1)`; the hidden salts are uniform and independent of everything else (in the
  crate all salts of a commitment come from one seed through a keyed stream: that is the PRG hop);
  the view does not depend on the hidden salts; unsalted and salted leaves are hashed in disjoint
  domains. Proposition IND (the independence of pads, scales, challenges and positions for the real
  prover) is not formalised.
- **Equal level-0 rows.** With a position-free level-0 leaf hash the term
  `Pr[two hidden unsalted rows are equal]` stays in the bound as an explicit term. It is not
  bounded in Lean. On paper it is at most `2^-853.6` for the stand-in, with no condition on pairs
  in the bad event (`notes/hyb-pair.md`, Lemma KP and Theorem PF). With a position-bound level-0
  leaf the term is absent.
- **The mixed coefficient.** No single Lean theorem gives level 0 at `2^-256` per query
  (position-bound leaf) together with level 1 at `65,508 * 2^-256` (salted, position-free):
  `hybrid_position_bound` needs both leaf hashes position-bound. `notes/hybrid.md` obtains it from
  `LeafHiding.leafHiding_abs` and `Main.unsalted_leaf_hiding_position_bound` in two hops, on paper.
- **The link between the files.** `TwoTier.lean` is about abstract experiments. That the
  conditional experiment given the public datum is an instance of `Hybrid.lean`, that the public
  datum has the same law in both games, and that the class-S / class-H split of the level-0 leaves
  is a function of the public datum, are argued on paper.
- **A4, the Fiat-Shamir hop, the PRG hop, Merkle nodes, several proofs**: as before, not in any
  Lean statement (`TwoTier.hybrid_composed` takes the other hops as numbers `e02`, `e34`).
- Distinguishers are deterministic query trees; `Hybrid.lean` has one oracle (the leaf hash).

## What is and is not machine-checked

Machine-checked (no `sorry`, no `admit`, no added axioms, no `native_decide`):

- L1, L2, L3, L4 for arbitrary linear maps over a finite field.
- L5 in full adaptive form, position-free (with simulable leaves and the collision term) and
  position-bound.
- The single-lane core of L10 and its sharpness.
- The abstract core of L8.
- The abstract cores of Theorem R (scale-only Schwartz-Zippel, per event) and of step (ii) of
  Theorem T (transversal lower bound) of `notes/beta-research.md`, for an abstract pad matrix.
- The composition in `Main.lean`: **for one fixed public datum of a finite linear model that
  satisfies the row condition, real unsalted leaf digests are indistinguishable, up to the stated
  bound, from [uniform for class H, recomputed from the view for class S]**, for distinguishers
  that know the data and make at most `q` leaf-oracle queries.
- An unconditional version of that statement for an idealised single-lane protocol with dedicated
  random coefficients and a position-bound leaf hash.
- The arithmetic in `Numbers.lean`.

Not machine-checked, and not proved on paper either (open):

- **A4**, clear-view zero knowledge (`eps_int`). It does not appear in any Lean statement.
- **A5**, the row condition for Hinoki. `Main.RowCondition` is a hypothesis. `beta` does not appear
  in any Lean statement: the main theorem is about one transcript on which the condition holds.

Not machine-checked, argued on paper only:

- The step from "one good transcript" to the averaged bound with `+ beta`.
- The PRG hop (`eps_prg`), the Fiat-Shamir resampling hop (L7, `eps_fs`), and the final hop that
  replaces the clear view by a simulated one. So the full inequality of synthesis section 3 is not
  a Lean theorem.
- L6 (Merkle nodes as post-processing) and node-hash query accounting; the Lean oracle is the leaf
  hash only.
- That Hinoki fits the linear model at all (facts of synthesis section 1: linearity of the BEEP
  disclosures, independence of the randomness, transcript order). These were read from the code and
  partly asserted by the Rust harness.
- L4' (pad-only rows), L9 (counting), the per-node refinement of section 5.3, the multi-proof
  sketch of section 5.4.
- The multi-lane part of L10, and a position-free version of the idealised instance.
- Of `notes/beta-research.md`: steps (i), (iii) (Rado's theorem, cited), (iv) of Theorem T,
  Theorem C, Proposition F, proposal P1, the union bound over rows in Theorem R, and the claim that
  Hinoki's view matrix is an instance of `GenericRank.padMatrix`. `GenericRank.lean` has only the
  abstract cores listed above; the arithmetic of R is in `Numbers.lean`.

Computed, not proved:

- Every rank quoted for Hinoki (pad-rank 1126, `d = 16` and `d = 7`, pair ranks, zero class-B rows
  in 769 sampled transcripts) comes from `experiments/rank`. These are exact computations on sampled
  instances; they bound the bad-transcript rate only at about 0.39% with 95% confidence.
  `Numbers.lean` takes these values as inputs.

### The mixer rule change P_80 (`PrivateReserve.lean`, `RuleP.lean`)

Added for `notes/rulep.md`. Rule P_80: `PAD_WORDS = 3072` and the candidate list of final lane `lam` in
`Layout::visit` is `{pad in [1280, 3072) : pad mod final_lanes != lam}`. **The rule is not in the
crate.**

| Lean name | statement |
| --- | --- |
| `PrivateReserve.fyPick_candList_reserve`, `candList_length_P80` | every output of an abstract per-lane partial Fisher-Yates over `(R..P).filter(p % lanes != lane)` satisfies `R <= p < P`, `p % lanes != lane`; for (1280, 3072, 128) each list has 1,778 elements. Range and length only: distinctness and uniformity are not stated |
| `PrivateReserve.exists_minimal_violator`, `two_mul_card_biUnion_le`, `bad_imp_viol` | Hall (Mathlib): no saturating matching gives a violator `S` with `\|N(S)\| + 1 = \|S\|` whose neighbours all have two neighbours in `S`; the counting inequality `2 tau <= 16 i + E` |
| `PrivateReserve.lane_exact`, `lane_bound`, `card_into_le` | one lane: exact count for a uniform injection and the bound `(tau/CAND)^m`; product over the lanes |
| `PrivateReserve.theoremP` | for finite `PW` (selectable pad words), `B` (mixed blocks), candidate sets with at least `CAND` elements per lane, any `kmax`: `#{mixers with Bad} / #{mixers} <= pPriv \|PW\| \|B\| kmax CAND`; a mixer is one injection `B -> cand lam` per lane (128 lanes) |
| `PrivateReserve.pPriv_le_lead`, `lead_le_pPriv`, `pPriv_le_310`, `pPriv_le_311`, `pPriv_le_319`, `table_*` | for `n = 112`, `CAND = 1778`: `pPriv` is `C(8 NMB, 2) 1792 / 1778^32` up to `113 (8 kmax + 1)(NMB + 1)/2^400`; `<= 2^-310` (`NMB <= 896`, `kmax <= 96`), `2^-311` (`NMB <= 487`, `kmax <= 128`), `2^-319` (`NMB <= 29`); the eight table values of `notes/rulep.md` 2.1 to three decimals as upper bounds (`decide +kernel`) |
| `PrivateReserve.theoremP_P80_310`, `_311`, `_319` | Theorem P for rule P_80 at the pinned sizes |
| `RuleP.lemma2_transversal`, `lemma2_minor`, `matching_card_rank_lt_le` | a requirement system with a saturating matching gives a full-rank transversal minor, nonzero of degree `<= r` in the scales; at most `r (\|F\|-1)^(\|sigma\|-1)` nonzero scale vectors give pad rank `< r` |
| `RuleP.lemmaU`, `lemmaU_rank_le`, `lemmaU_rowCV`, `rowCV_imp_CV` | `rank(V G) + 1 <= rank_U(nc) + \|beta\|`, and equality implies the row form of (CV), which implies `ClearView.CV` |
| `RuleP.eps_cv_le`, `eps_cv_le_rho` | abstract experiment (arbitrary sub-probability weight on everything but the scales, independent uniform nonzero scales): from the named hypotheses H_F, H_51, H_P, H_C and three probability bounds, `Pr[rank statement or row-(CV) fails] <= p_ch + p_m + k/(\|F\|-1) + p_d` |
| `RuleP.headline_*`, `headline_constants` | arithmetic: `c rho + p <= 2^(-t/100)` for the eight `(c, t)` given `p <= 2^-311 / 2^-310 / 2^-319` |

What these two files do NOT say:

- **Nothing about Hinoki's code or matrices.** That the patched `Layout::visit` realises a `Mixer`
  (per-lane uniform injections into 1,778 candidates), the real sampler (`u64 % remaining`), and the
  step from "not `PrivateReserve.Bad`" to `RuleP.IsSatMatching` (the two files use different types; no
  lemma connects them) are paper (`notes/rulep.md` 3.2).
- Theorem F, Lemma 5.1, Proposition C, the degree counts and Proposition IND are hypotheses of
  `eps_cv_le`. At `N = 2^13` the hypothesis corresponding to Lemma 5.1 is false for explicit position
  sets (`notes/rp-ks13.md`), so `headline_3692` is arithmetic only.
- 128 final lanes only; the numeric certificates stop at 896 mixed blocks; rank deficit `d >= 2` and
  positive matching deficiency are not formalised.

### Soundness of the level-0 salt removal (`UnsaltSound.lean`)

Added for `notes/unsalt-sound.md`. Protocol `P_h`: the level-0 Merkle leaf is BLAKE2s under a
personalisation of its own of a 32-byte position tag and the row, with no salt; level 1 stays salted.
**`P_h` is not in the crate**, and the repository has no soundness proof of the salted protocol `P`.

| Lean | What it says |
|---|---|
| `UnsaltSound.binding`, `binding_of_injective` | two accepted openings of one root with the same position bits and different leaves: the computable `findColl` returns a collision of the leaf hash or of the node hash; it evaluates the hashes only where the verifier does. Any depth |
| `UnsaltSound.salted_binding` | the same for a leaf hash on (salt, leaf) pairs, with no hypothesis on the two salts |
| `UnsaltSound.fixedSalt_accepts_iff`, `fixedSalt_coll` | if the unsalted leaf hash is the salted one at a constant salt, the unsalted verifier is the salted verifier with that salt, and collisions transfer |
| `UnsaltSound.posBound_binding` | the leaf of the diff, a digest of (position, row) with the position recomputed by the verifier |
| `UnsaltSound.position_swap` | the same digest and siblings accepted at two positions: a node collision, or a node with two equal children. So the node chain alone does not bind the position; the verifier fixes it |
| `UnsaltSound.pt_binding`, `pt_compat_or_coll` | partial trees (the multiproof abstraction): equal roots and an opened leaf at the same position; arbitrary shapes when leaf and node hash are one function on injective encodings with disjoint ranges |
| `UnsaltSound.coll_of_comp`, `cross_role`, `tagged_cross`, `two_tree_binding` | a digest valid in two roles is a collision of the one underlying hash; a binding break of either tree of `P_h` is such a collision |
| `UnsaltSound.bad_count`, `bad_count_nil`, `natBad_imp_Bad`, `collision_imp_Bad` | uniform `f : X -> D` on finite types, deterministic adaptive algorithm with at most `q` queries, at most `m` digests mentioned per input: `Pr[Bad] <= ((1+m) q(q-1)/2 + m q) / \|D\|`, where `Bad` = a fresh answer equals an earlier answer or a mentioned digest |
| `UnsaltSound.collision_count`, `fixed_point_hit`, `guess_count` | adaptive birthday bound `q(q-1) / (2 \|D\|)`; an unqueried point is hit with probability at most `1 / \|D\|` |
| `UnsaltSound.compose_count`, `soundness_compose` | union bound: from `hRed` (accept false implies `Bad` or `Win`) and `hWin` (`Pr[Win] <= e/E`): `Pr[accept false] <= W m q 0 / \|D\| + e/E` |
| `UnsaltSound.W_closed`, `W_two_le`, `W_zero`, `loss_le_pow`, `loss_64`, `loss_77`, `loss_96`, `loss_vacuous_128`, `verifier_hashes_le` | arithmetic of the hash term for a 256-bit digest (at most `2^-127` for `2^64` queries; vacuous at `2^128`); at most `2^12` Merkle hash evaluations per verification for (38, 28) or (58, 33) queries and depth at most 24 (the depth is a hypothesis) |

What this file does NOT say:

- **Not the relative theorem.** "For every prover against `P_h` there is a prover against `P` with the
  same acceptance probability" (`notes/unsalt-sound.md` section 1) is a paper proof by relabelling of
  random-oracle inputs. It is not formalised, and no theorem here implies it.
- **Not soundness of `P` or of `P_h`.** In `soundness_compose` everything specific to Hinoki is in the
  hypotheses `hRed` (the whole BCS-type reduction) and `hWin` (soundness of the interactive oracle
  proof). Neither is proved anywhere. The theorem gives the same formula for `P` and `P_h` because the
  salt occurs in neither hypothesis; that is not a comparison of the two protocols.
- Nothing about BLAKE2s, byte encodings, the transcript, the Fiat-Shamir transform or the proximity
  test. That `commitment::verify` evaluates a uniform-depth partial tree with the opened leaves at the
  queried positions, and that the encodings are injective with disjoint ranges, are read from the code.
- No knowledge-soundness statement, no quantum queries, no randomised adversary (averaging is on
  paper).
- `#print axioms` over all 50 theorems of the file (`experiments/models/us/review/ax_all.lean`): 44
  depend on a subset of `propext`, `Classical.choice`, `Quot.sound`, and 6 on no axiom.

### The prover-side rank check (`RankCheck.lean`)

Added for `notes/rankcheck.md`. The checked prover: after producing a proof, evaluate a predicate of
public data that implies the clear-view condition (CV) for that transcript (exactly, or up to a stated
residual); on failure erase the attempt and start again with every seed fresh; after 16 failures abort.
**Neither the check nor the retry loop is in the crate.** `pr A` is the counting measure on a finite coin
type; one attempt of the real prover has coins `α`, of the simulator `β`; `pubr`, `pubs` map coins to the
public datum.

| Lean name | statement |
| --- | --- |
| `RankCheck.cond_sub_le`, `cond_close` | if `\|Pr_r[D ∧ G] - Pr_s[D ∧ G]\| <= Δ` for `D` and for `¬D`, then `\|Pr_r[D \| G] - Pr_s[D \| G]\| <= Δ / Pr_r[G]`; attained (last `example` of the file) |
| `RankCheck.joint_le`, `checked_close`, `checked_close_const` | per-datum closeness `κ` on selected data and datum laws within `δ`: joint difference `<= Σ κ(p) Pr_r[p] + δ`; conditional difference `<= κ + δ / Pr_r[sel]` |
| `RankCheck.joint_exact`, `checked_exact`, `checked_sound_exact` | equal conditional views on every selected datum and equal datum laws: equal conditional laws, no positivity hypothesis |
| `RankCheck.checked_sufficient`, `joint_sufficient` | the prover tests `check`, closeness is known on `check ∧ cv` only, `Pr_r[check ∧ ¬cv] <= ε`: `<= κ + (δ + ε) / Pr_r[check]`; joint form `<= δ + ε` |
| `RankCheck.pr_stopAt`, `pr_retry`, `retry_view_factorise`, `pr_history`, `history_eq` | `n` independent attempts: `Pr[stop at k, D] = Pr[¬sel]^k Pr[D ∧ sel]`; the retry count is geometric and independent of the released view; the public data of the discarded attempts, the retry count and the released view have a product law, the same in both worlds in the exact case |
| `RankCheck.released_cond`, `pr_abort`, `released_partition` | for every cap `n >= 1` the released view given release has the conditional law `Pr[D ∧ sel] / Pr[sel]`; `Pr[abort] = Pr[¬sel]^n` |
| `RankCheck.released_close`, `released_or_abort_close`, `releasedAt_close` | loops capped at `n`: if one attempt differs by `<= Δ` jointly with the check, the loops differ by `<= n Δ` on "released with view in `D`", on events containing the abort, and on events on (retry count, released view). No division by `Pr[sel]`, no liveness hypothesis |
| `RankCheck.pr_stopAt_shared` | secrets on which the public datum does not depend may be kept across attempts without changing the law of (retry count, released view) |
| `RankCheck.checked_composed`, `capped_composed` | from (EXACT) equal views on `check ∧ cv`, (PRE) datum laws within `epre`, (RES) `Pr_r[check ∧ ¬cv] <= eres`, and outer hops `e0`, `e4`: `\|g0 - g4\| <= e0 + (epre + eres)/(1 - efail) + e4` with (LIVE) `Pr_r[check] >= 1 - efail`; `<= e0 + n (epre + eres) + e4` for the capped loop without (LIVE) |
| `RankCheck.pad_event_eq`, `opening_perdatum`, `opening_checked_exact`, `opening_loop_exact`, `opening_mixture`, `opening_composed` | abstract opening `V_ω(ι D + G_ω r)` with uniform pads: if the check implies `ClearView.CV` at the datum and real and stand-in data have the same claim value, the released (datum, view) has the same law for both, also jointly with the retry count; with datum laws within `epre`: `\|Pr_real[E \| check] - Pr_sim[E \| check]\| <= epre / Pr_real[check]`, with no `eps_CV` term |
| `RankCheck.ex_*` | a two-datum opening over GF(2): CV holds at one datum and fails at the other; unchecked, the data are distinguished (1/4 against 3/4); checked, the released views have the same law |
| `RankCheck.arith_exact_capped`, `arith_wallet_capped`, `arith_wallet_uncapped` | arithmetic: `n <= 16`, `epre <= 2^-248` give `n epre <= 2^-244`; `n <= 16`, `epre <= 2^-253`, `eres <= 4746/(2^128 - 1) + 31/2^128` give `n (epre + eres) <= 2^-111`; the same with `efail <= 1 - 2^-9` give `(epre + eres)/(1 - efail) <= 2^-106`. (`arith_uncapped`, `arith_capped` and their `_sound` forms are illustrations with placeholder inputs) |

What this file does NOT say:

- **Nothing about Hinoki's code.** That one attempt of the prover in the ideal-transcript game is such an
  experiment (pads uniform and independent of the public datum, attempts independent), that the opening's
  view is `V_ω(ι D + G_ω r)`, and that the datum laws are within `eps_pre` (Theorem L) are paper or
  inherited (`notes/rankcheck.md` section 2).
- **Not that any check implies (CV).** `check → cv` and `Pr[check ∧ ¬cv] <= eres` are hypotheses. For the
  exact check (Algorithm E) the implication is a paper proof plus a tested row model; for the cheap check
  of the hardware-wallet circuit (RC13 with M13) the residual `4746 rho + 31/2^128` is a paper bound that
  rests on inherited lemmas and holds at 3,072 pads only. The constants in `arith_*` are hypotheses.
- No lower bound on `Pr[check]`. The capped forms need none; the uncapped ones take it as a hypothesis.
- No single theorem states the joint law of (retry count, released view, abort) in one event; it follows
  from two that are there.
- The loop is covered only if every retry redraws every coin the rejected view depends on. A retry that
  keeps the commitment and takes another proof-of-work nonce, or keeps masks on which the claim vector
  depends, is not an instance of these theorems.
- Nothing about the Fiat-Shamir transform, the hash model, several proofs, side channels, or the device
  prover. 56 `#print axioms` lines at the end of the file, all `[propext, Classical.choice, Quot.sound]`.

Modelling choices to keep in mind when reading the Lean statements:

- Distinguishers are deterministic adaptive query trees with a worst-case query bound. Randomised
  distinguishers (by averaging) are not formalised.
- In `Main.unsalted_leaf_hiding` the leaf index set may contain opened leaves; they are class S, so
  they are counted in `n_S` (the paper bound writes `n_S + |I|`).
- The hypotheses `hRC.no_bad` and `hΛ` of `Main.unsalted_leaf_hiding` overlap: maps `Λ` recomputing
  all non-hidden rows exist exactly when no leaf is class B.
- `Main.unsalted_leaf_hiding` and `Main.unsalted_leaf_hiding_explicit` take ONE excess bound `d`
  for all class-H leaves, so they give `gamma <= n_H * |F|^-d` with `d` the minimum. The per-leaf
  sum `Sum_x |F|^-d_x` of the synthesis (and hence the figure `2^-879` for mixed ranks 16 / 7) is
  `Main.unsalted_leaf_hiding_weighted`. There is no weighted version of the `_explicit` theorem.
- All Main theorems count over uniform `(delta, r)` in `Dat x E`. A statement for one fixed witness
  is the instance `Dat = Unit` (`iota` is arbitrary, so the fixed message is arbitrary).
- The collision term is bounded from pair ranks only when all rows live in one space
  (`Main.card_collision_mul_le`), with ordered pairs (`n_H^2`). Leaves of trees with different lane
  counts are handled in `Main.unsalted_leaf_hiding` by per-leaf row spaces and injective encodings,
  but their collision term is left as an explicit count.
- The idealised instance has one field element per row, so its bound is `q/|F|` (128 bits for
  GF(2^128)), not the 2,048 / 896 bits quoted for the measured Hinoki ranks.
- `RankGeneric` counts challenges over all of `F` in every coordinate; challenges drawn from a
  proper subset are not covered there. `GenericRank` counts over a grid `S^σ` for any finite
  `S ⊆ F`, which covers nonzero scales (`S = F \ {0}`).
- `GenericRank` is about ranks of an abstract polynomial matrix. It does not mention classes H, S,
  B, the data part of the view (`b`, `b'` of the note are ranks of a second matrix to which the
  same theorems apply), or `beta`. Its transversal hypothesis is the open Hall condition.
