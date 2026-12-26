/-
# HinokiZK.Numbers — arithmetic of the Recovery instantiation

Reference: `synthesis.md`, section 2 (counts), section 3 ("Instantiation of the hash terms"),
section 5.3 (per-node counts), section 5.6 (L8, Schwartz-Zippel union bound), and the round-2 notes
(`beta-research.md` Theorem R; `experiments-2.md` sample sizes).

Everything here is PURE ARITHMETIC on the constants quoted in the notes (numbers of leaves, queries,
measured ranks, degree sums).  The file proves that the exponents written in the notes follow from
those constants.  It does NOT prove that the constants describe Hinoki: the ranks `d = 16`, `d = 7`,
pair rank `>= 1`, the degree sum `9.07e5`, the cover size `746` are inputs taken from the notes
(read from the code or COMPUTED on sampled transcripts), and A4 / A5 (beta) remain open.

Conventions.  `F = GF(2^128)`, so `|F|^(-d) = 2^(-128 d)`.  A bound `x <= 2^(-a/b)` with a fractional
exponent is stated with all denominators cleared and raised to the power `b`
(e.g. `n <= 2^17.6` is `n^5 <= 2^88`).  Each docstring gives the reading.
-/
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

namespace HinokiZK
namespace Numbers

set_option exponentiation.threshold 4096

/-! ### Counts (synthesis section 2) -/

/-- Unopened level-0 leaves: `2^17` rows, 37 queries. -/
theorem unopened_level0 : 2 ^ 17 - 37 = 131035 := by norm_num

/-- Unopened level-1 leaves: `2^16` rows, 28 queries. -/
theorem unopened_level1 : 2 ^ 16 - 28 = 65508 := by norm_num

/-- `n_un = 196,543` unopened leaves in both trees. -/
theorem unopened_total : 131035 + 65508 = 196543 := by norm_num

/-- Number of salts removed (one per opened row): `37 + 28 = 65`, i.e. `65 * 32 = 2080` bytes. -/
theorem salt_bytes : (37 + 28) * 32 = 2080 := by norm_num

/-- Salts are between 3.3% and 3.4% of the 62,894-byte proof. -/
theorem salt_fraction : (33 : ℚ) / 1000 < 2080 / 62894 ∧ (2080 : ℚ) / 62894 < 34 / 1000 := by
  norm_num

/-- View rows for the Recovery stand-in: `view_count + queries(last level) = 1136 + 28 = 1164`;
with the measured pad-rank 1126 the pad kernel has dimension `2048 - 1126 = 922`. -/
theorem view_rows : 1136 + 28 = 1164 ∧ 2048 - 1126 = 922 := by norm_num

/-- Row entropies in bits at the measured ranks: `16 * 128 = 2048` (level 0), `7 * 128 = 896`
(level 1). -/
theorem row_bits : 16 * 128 = 2048 ∧ 7 * 128 = 896 := by norm_num

/-- Multiproof cover size `m <= 434 + 312 = 746`. -/
theorem cover_size : 434 + 312 = 746 := by norm_num

/-- Total number of tree nodes `N = (2^18 - 1) + (2^17 - 1) = 393,214 < 2^18.6`
(stated as `N^5 < 2^93`), hence `N^2 < 2^38`. -/
theorem node_count :
    (2 ^ 18 - 1) + (2 ^ 17 - 1) = 393214 ∧ 393214 ^ 5 < 2 ^ 93 ∧ 393214 ^ 2 < 2 ^ 38 := by
  norm_num

/-! ### gamma and delta at the measured ranks (synthesis section 3) -/

/-- **gamma < 2^-879.**  `131035 * 2^-2048 + 65508 * 2^-896 < 2^-879`
(level-0 rows with `d = 16`, level-1 rows with `d = 7`, `|F| = 2^128`), multiplied by `2^2048`. -/
theorem gamma_measured : 131035 + 65508 * 2 ^ (2048 - 896) < 2 ^ (2048 - 879) := by norm_num

/-- The form in which `gamma_measured` matches `Main.unsalted_leaf_hiding_weighted` with
`|F| = 2^128`, `Dmax = 16`, `dx = 16` on 131,035 leaves and `dx = 7` on 65,508 leaves:
`Σ_x |F|^(Dmax - dx x) = 131035 * |F|^0 + 65508 * |F|^9 < |F|^16 / 2^879`. -/
theorem gamma_measured_weighted :
    131035 * (2 ^ 128) ^ (16 - 16) + 65508 * (2 ^ 128) ^ (16 - 7) < (2 ^ 128) ^ 16 / 2 ^ 879 := by
  norm_num

/-- With ONE common excess bound `d = 7` for all 196,543 unopened leaves (the form of
`Main.unsalted_leaf_hiding`, `gamma ≤ n_H * |F|^(-d)`) the bound is `196543 * 2^-896`, which lies
strictly between `2^-879` and `2^-878`: it does NOT reach the `2^-879` of the synthesis. -/
theorem gamma_common_d : 2 ^ (896 - 879) < 196543 ∧ 196543 < 2 ^ (896 - 878) := by norm_num

/-- The same over `ℚ`, literally as in the synthesis. -/
theorem gamma_measured_rat :
    (131035 : ℚ) / 2 ^ 2048 + 65508 / 2 ^ 896 < 1 / 2 ^ 879 := by norm_num

/-- Number of unordered same-tree pairs of unopened leaves is below `2^34`. -/
theorem pair_count : Nat.choose 131035 2 + Nat.choose 65508 2 < 2 ^ 34 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]; norm_num

/-- **delta < 2^-94** at pair rank 1: `(C(131035,2) + C(65508,2)) * 2^-128 < 2^-94`. -/
theorem delta_pair_rank_one :
    ((Nat.choose 131035 2 + Nat.choose 65508 2 : ℕ) : ℚ) / 2 ^ 128 < 1 / 2 ^ 94 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]; norm_num

/-- With ordered pairs over all hidden leaves (the form proved in `Main.card_collision_mul_le`,
`n_H^2 * |F|^(-p)` with `n_H <= 196543`, `p = 1`) the bound is still below `2^-92`. -/
theorem delta_ordered_pairs : ((196543 : ℚ) ^ 2) / 2 ^ 128 < 1 / 2 ^ 92 := by norm_num

/-- **Worst case if only `d_x >= 1` were known:** `196543 * 2^-128 <= 2^-110.4` per query.
Stated as `196543 <= 2^17.6`, i.e. `196543^5 <= 2^88`; and it is not below `2^-110.6`
(`196543^5 > 2^87`). -/
theorem gamma_worst_case : 196543 ^ 5 ≤ 2 ^ 88 ∧ 2 ^ 87 < 196543 ^ 5 := by norm_num

/-- **Per-node refinement:** `746 * 2^-128 < 2^-118.4` (`746^5 < 2^48`).  The synthesis writes
`2^-118.5`; that is a rounding: `746 > 2^9.5` (`746^2 > 2^19`), so the exact value lies strictly
between `2^-118.5` and `2^-118.4`. -/
theorem gamma_per_node : 746 ^ 5 < 2 ^ 48 ∧ 2 ^ 19 < 746 ^ 2 := by norm_num

/-- Per-node pair count: `m^2 = 746^2 < 2^19.1` (`746^20 < 2^191`), so
`delta* <= 2^19.1 * 2^-128 < 2^-108`. -/
theorem delta_per_node : 746 ^ 20 < 2 ^ 191 ∧ ((746 : ℚ) ^ 2) / 2 ^ 128 < 1 / 2 ^ 108 := by
  norm_num

/-! ### Schwartz-Zippel union bounds (synthesis L8; beta-research Theorem R) -/

/-- Row-degree sum `9.07e5 < 2^19.8` (`907000^5 < 2^99`). -/
theorem degree_sum : 907000 ^ 5 < 2 ^ 99 := by norm_num

/-- **L8 union bound:** `196543 * 907000 / (2^128 - 1) < 2^-90.6`
(fifth powers: `(196543 * 907000)^5 * 2^453 < (2^128 - 1)^5`).  Conditional on a certificate for
the combinatorial data; NOT a bound on beta. -/
theorem sz_union : (196543 * 907000) ^ 5 * 2 ^ 453 < (2 ^ 128 - 1) ^ 5 := by norm_num

/-- **Theorem R of the round-2 notes:** `2048 * (1 + 196543) / (2^128 - 1) < 2^-99.4`, and the same
with 2062 in place of 2048 (fifth powers: `(...)^5 * 2^497 < (2^128 - 1)^5`).  Paper theorem, not
machine-checked; only the arithmetic is. -/
theorem scale_sz_union :
    (2048 * (1 + 196543)) ^ 5 * 2 ^ 497 < (2 ^ 128 - 1) ^ 5 ∧
    (2062 * (1 + 196543)) ^ 5 * 2 ^ 497 < (2 ^ 128 - 1) ^ 5 := by norm_num

/-! ### Sampling evidence -/

/-- Zero bad transcripts in 769 independent samples excludes a bad-transcript probability
`>= 0.39%` at one-sided 95% confidence: `(1 - 0.0039)^769 < 0.05`.  For the 600-sample scan the
figure is `0.50%`: `(1 - 0.005)^600 < 0.05`.  This cannot distinguish `2^-10` from `2^-100`. -/
theorem sampling_bound :
    ((9961 : ℚ) / 10000) ^ 769 < 1 / 20 ∧ ((995 : ℚ) / 1000) ^ 600 < 1 / 20 := by norm_num

/-! ### Hiding-lane proposal P1 (round-2 notes) -/

/-- One hiding lane opened at `37 + 28` rows costs `65 * 16 = 1040` bytes, half of the salts. -/
theorem hiding_lane_bytes : (37 + 28) * 16 = 1040 ∧ 2 * 1040 = 2080 := by norm_num

end Numbers
end HinokiZK

#print axioms HinokiZK.Numbers.gamma_measured_rat
#print axioms HinokiZK.Numbers.gamma_measured_weighted
#print axioms HinokiZK.Numbers.delta_pair_rank_one
#print axioms HinokiZK.Numbers.sz_union
#print axioms HinokiZK.Numbers.sampling_bound
