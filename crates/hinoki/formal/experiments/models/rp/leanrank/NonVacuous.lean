import HinokiZK.RuleP
open HinokiZK HinokiZK.RuleP Matrix Finset MvPolynomial

theorem rank_fin0 {K : Type*} [Field K] {n : Type*} [Fintype n] (A : Matrix (Fin 0) n K) :
    A.rank = 0 := by
  have := Matrix.rank_le_card_height A
  simpa using this

-- all hypotheses of `eps_cv_le` hold in a trivial instance (so they are jointly satisfiable)
example : prob (Ω := Unit) (σ := Unit) (fun _ => (1 : ℝ)) ((univ : Finset (ZMod 2)).erase 0)
    (fun _ θ => (0 : Matrix (Fin 0 ⊕ Unit) Unit (ZMod 2)).rank + 1
        ≠ (0 : Matrix (Fin 0) (Fin 0) (ZMod 2)).rank + Fintype.card Unit
      ∨ ¬ RowCV (0 : Matrix (Fin 0 ⊕ Unit) Unit (ZMod 2))
          (0 : Matrix (Fin 0 ⊕ Unit) Unit (ZMod 2)) (fun _ => 1))
    ≤ 0 + 0 + ((0 : ℕ) : ℝ) / ((Fintype.card (ZMod 2) : ℝ) - 1) + 0 := by
  classical
  refine eps_cv_le (Ω := Unit) (F := ZMod 2) (σ := Unit) (m := Fin 0) (n := Unit)
    (α := Fin 0) (β := Unit) (d := Unit) (u := Fin 0)
    (fun _ => 1) (fun _ => zero_le_one) (by simp) (by simp [ZMod.card]) (by simp)
    (fun _ _ => ()) (fun _ => 0) (fun _ => 0) (fun _ => ∅) (fun _ => ∅)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ _ => 1) (fun _ _ => 0)
    (fun _ => False) (fun _ => False) (fun _ _ => False) 0 0 0 0
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ω θ; ext i; exact i.elim0
  · intro ω θ
    refine ⟨by simp, by simp, (), one_ne_zero⟩
  · intro ω _ c _
    rw [rank_fin0]; exact Nat.zero_le _
  · intro ω _
    rw [rank_fin0, rank_fin0]; simp
  · intro ω _
    exact ⟨fun g => Sum.inl (), by simp [IsSatMatching]⟩
  · intro ω θ _ _
    rw [rank_fin0]; exact Nat.zero_le _
  · intro ω; rw [rank_fin0]
  · rw [prob_const _ _ (by simp [ZMod.card])]; simp
  · rw [prob_const _ _ (by simp [ZMod.card])]; simp
  · rw [prob_const _ _ (by simp [ZMod.card])]; simp
