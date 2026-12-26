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
  nine `HinokiZK` modules themselves compile in well under a minute.
- Never run `lake update`: it would move the pinned Mathlib revision.
- Expected output: `Build completed successfully`, with `info:` lines from the `#print axioms`
  commands at the end of each file, all showing exactly `[propext, Classical.choice, Quot.sound]`.
  Lake also prints one notice per import ("designed for use with the module system"); these are not
  Lean warnings about the proofs.
- Check for forbidden constructs:
  `grep -nw 'sorry\|admit\|axiom\|native_decide\|unsafe\|opaque' HinokiZK/*.lean` matches only the
  seven header comments that say "no `sorry`". (`-w` matches whole words, so the `#print axioms` lines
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
