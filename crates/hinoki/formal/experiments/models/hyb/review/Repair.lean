import HinokiZK.HybridNumbers
namespace HinokiZK
namespace HybridNumbers
open Finset
theorem p14_logged_exceeds_h14 : (5824 : ℚ) / 10000 / 2 ^ 117 < 35076 / 10 ^ 40 := by norm_num
theorem p14_logged_le_5832 : (35076 : ℚ) / 10 ^ 40 ≤ 5832 / 10000 / 2 ^ 117 := by norm_num
theorem tier1_total_repaired (p : ℕ → ℚ) (pED : ℚ)
    (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1)
    (h14 : p 14 ≤ 5832 / 10000 / 2 ^ 117) (h13 : p 13 ≤ 1 / 2 ^ 108)
    (h11 : p 11 ≤ 1 / 2 ^ 89) (h10 : p 10 ≤ 1 / 2 ^ 61)
    (_hED0 : 0 ≤ pED) (hED : pED ≤ 1 / 2 ^ 99) :
    (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      < 9138 / 10000 / 2 ^ 114 ∧
    (9138 : ℚ) / 10000 / 2 ^ 114 < 1 / 2 ^ 100 := by
  refine ⟨?_, by norm_num⟩
  have hQ1 := Q_one.2
  have hQ1' := Q_nonneg 1
  have tail : ∀ (m b : ℕ), ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
    intro m b
    calc ∑ j ∈ Ico 2 b, p (m - j) * Q j ≤ ∑ _j ∈ Ico 2 b, (1 / 2 ^ 219 : ℚ) := by
          refine sum_le_sum (fun j hj => ?_)
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          calc p (m - j) * Q j ≤ 1 * Q j :=
                mul_le_mul_of_nonneg_right (hp1 _) (Q_nonneg j)
            _ = Q j := one_mul _
            _ ≤ 1 / 2 ^ 219 := Q_le j hj2
      _ = (b - 2 : ℕ) * (1 / 2 ^ 219 : ℚ) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have s1 : ∑ j ∈ Ico 1 15, p (14 - j) * Q j ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 15)]
    have t := tail 14 15
    have h : p (14 - 1) * Q 1 ≤ 1 / 2 ^ 108 * (1 / 2 ^ 100) :=
      mul_le_mul h13 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s2 : ∑ j ∈ Ico 1 12, p (11 - j) * Q j ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219 := by
    rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 12)]
    have t := tail 11 12
    have h : p (11 - 1) * Q 1 ≤ 1 / 2 ^ 61 * (1 / 2 ^ 100) :=
      mul_le_mul h10 hQ1 hQ1' (by norm_num)
    norm_num at t ⊢
    linarith
  have s3 : pED * p 11 ≤ 1 / 2 ^ 99 * (1 / 2 ^ 89) := mul_le_mul hED h11 (hp0 11) (by norm_num)
  have hsum : p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j + pED * p 11
        + ∑ j ∈ Ico 1 12, p (11 - j) * Q j
      ≤ 5832 / 10000 / 2 ^ 117 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 / 2 ^ 99 * (1 / 2 ^ 89) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219) := by
    linarith
  calc (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (p 14 + ∑ j ∈ Ico 1 15, p (14 - j) * Q j
            + pED * p 11 + ∑ j ∈ Ico 1 12, p (11 - j) * Q j)
      ≤ (13768 : ℚ) / (2 ^ 128 - 1)
        + (1 + 1 / 2 ^ 37) * (5832 / 10000 / 2 ^ 117 + (1 / 2 ^ 108 * (1 / 2 ^ 100) + 13 / 2 ^ 219)
        + 1 / 2 ^ 99 * (1 / 2 ^ 89) + (1 / 2 ^ 61 * (1 / 2 ^ 100) + 10 / 2 ^ 219)) := by
        gcongr
    _ < 9138 / 10000 / 2 ^ 114 := by norm_num

end HybridNumbers
end HinokiZK
#print axioms HinokiZK.HybridNumbers.tier1_total_repaired
#print axioms HinokiZK.HybridNumbers.p14_logged_exceeds_h14
