import HinokiZK.Main
import HinokiZK.Numbers

/-! Scratch check (NOT part of the repository): the d >= 2 arithmetic and instantiations. -/
namespace T100
open HinokiZK HinokiZK.Main

set_option exponentiation.threshold 4096

/-- gamma_2, position-free: 196543 * 2^-256 < 2^-238.4  (fifth powers, as `Numbers.gamma_worst_case`). -/
theorem gamma_excess_two : 196543 ^ 5 ≤ 2 ^ 88 ∧ (196543 : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 := by norm_num

/-- weighted form for `unsalted_leaf_hiding_weighted` with Dmax = 16 and dx = 2 on all leaves. -/
theorem gamma_excess_two_weighted :
    196543 * (2 ^ 128) ^ (16 - 2) < (2 ^ 128) ^ 16 / 2 ^ 238 := by norm_num

/-- delta at pair rank 2: (C(131035,2) + C(65508,2)) * 2^-256 < 2^-222. -/
theorem delta_pair_rank_two :
    ((Nat.choose 131035 2 + Nat.choose 65508 2 : ℕ) : ℚ) / 2 ^ 256 < 1 / 2 ^ 222 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]; norm_num

/-- ordered pairs, as in `card_collision_mul_le`: 196543^2 * 2^-256 < 2^-220. -/
theorem delta_ordered_pairs_two : ((196543 : ℚ) ^ 2) / 2 ^ 256 < 1 / 2 ^ 220 := by norm_num

/-- salted reference: n (n - 1 + q) / 2^256 with n = 2^17 + 2^16: per query n / 2^256 < 2^-238. -/
theorem salted_per_query : ((2 ^ 17 + 2 ^ 16 : ℕ) : ℚ) / 2 ^ 256 < 1 / 2 ^ 238 := by norm_num

/-- `RowCondition` at d = 2 is literally "no class-B leaf and every class-H leaf has excess >= 2". -/
example {F E U W : Type*} [Field F] [AddCommGroup E] [Module F E] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {J : Type*} {K : J → Type*} [∀ x, AddCommGroup (K x)]
    [∀ x, Module F (K x)]
    (G : E →ₗ[F] U) (Vu : U →ₗ[F] W) (Au : ∀ x : J, U →ₗ[F] K x)
    (h1 : ∀ x, ¬ IsBad G Vu (Au x))
    (h2 : ∀ x, IsHidden G Vu (Au x) → 2 ≤ excess (Vu ∘ₗ G) (Au x ∘ₗ G)) :
    RowCondition G Vu Au 2 := ⟨h1, h2⟩

#check @unsalted_leaf_hiding
#check @unsalted_leaf_hiding_position_bound
end T100
