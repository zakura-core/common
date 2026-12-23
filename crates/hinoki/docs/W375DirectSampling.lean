/- After W375ReferenceLimit and W375FiberBudget. Account for pin
   coincidences, field equalities and shuffle stalls at full mass.
   A deterministic span construction is still required on the rest. -/
import W375ReferenceLimit
import W375FiberBudget
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

private theorem addBound {A : Type} (xs : List A) (f g : A → Nat) (n : Nat)
    (h : ∀ x ∈ xs, 2^128*f x ≤ n + 2^128*g x) :
    2^128*tally xs f ≤ xs.length*n + 2^128*tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
    rw [Nat.succ_mul xs.length]
    omega

-- Predictions can use the mixer and all field coordinates other than
-- the one being predicted. The scan can see the scales and challenges,
-- but its decisions must be causal in the raw shuffle words.
def SpanPlan (p : Public Data F) (g : Claim Data F) (bits : Nat → F) (a : Data → F) :=
  ∀ v : Scales F, Valid v →
    ∃ guesses : Raw → Fin 162 → Guess F, ∃ scan : Draws F → Scan,
      ∀ r d, ¬Coincides bits d → (∀ i, ¬matchesGuess (guesses r i) d) →
        advances (scan d) r → supported (base p r) g bits a d (key (base p r) g v)

theorem placementBudget (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (enc : PositionEncoding bits) (a : Data → F) (s : Sampling F) (e : Experiment F)
    (plan : SpanPlan p g bits a) (v : Scales F) (hv : Valid v) :
    2^128 * tally s.raw (fun r => count e.draws (fun d =>
      ¬supported (base p r) g bits a d (key (base p r) g v))) ≤
      225 * (s.raw.length * e.draws.length) := by
  obtain ⟨guesses,scan,span⟩ := plan v hv
  let stall := fun r d => ¬advances (scan d) r
  have costs : 2^128*tally s.raw (fun r => count e.draws (stall r)) ≤
      e.draws.length*s.raw.length := by
    rw [swapCount]
    have eq : e.draws.length*s.raw.length =
        tally e.draws (fun _ => s.raw.length) := by simp [tally,Schedule.sumConst]
    rw [eq,← Nat.one_mul (tally e.draws (fun _ => s.raw.length))]
    apply sumBound
    intro d _
    rw [Nat.one_mul]
    exact scanCost s (scan d)
  have pin : 2^128*count e.draws (Coincides bits) ≤ 62*e.draws.length := by
    have h := coincidenceMass bits enc e
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:Nat)^128)
    rw [← Nat.mul_assoc,show (2:Nat)^128*2^128 = 2^256 by decide,h,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  let fail := fun r d => ¬supported (base p r) g bits a d (key (base p r) g v)
  have bd := addBound s.raw (fun r => count e.draws (fail r))
    (fun r => count e.draws (stall r)) (224*e.draws.length) (by
      intro r _
      let guessed := fun d => ∃ i, matchesGuess (guesses r i) d
      have one := eitherCount e.draws (Coincides bits) (fun d => guessed d ∨ stall r d)
        (fail r) (by
          intro d bad
          apply Classical.byContradiction
          intro no
          exact bad (span r d (fun h => no (.inl h)) (fun i h => no (.inr (.inl ⟨i,h⟩)))
            (Classical.byContradiction fun h => no (.inr (.inr h)))))
      have two := eitherCount e.draws guessed (stall r) (fun d => guessed d ∨ stall r d)
        (fun _ h => h)
      have cost : 2^128 * count e.draws guessed ≤ 162*e.draws.length :=
        exclusionCost e _ (by decide)
      omega)
  rw [Nat.mul_left_comm s.raw.length 224] at bd
  rw [Nat.mul_comm e.draws.length] at costs
  exact Nat.le_trans bd (by omega)

theorem fromSpanPlan (p : Public Data F) (g : Claim Data F) (bits : Nat → F)
    (enc : PositionEncoding bits) (a : Data → F) (s : Sampling F) (e : Experiment F)
    (plan : SpanPlan p g bits a) :
    (2^128-15)*scarceTotal p g bits a s e ≤ 241*samples s e := by
  apply fromSupport
  let f := fun v r d => ¬supported (base p r) g bits a d (key (base p r) g v)
  have swap (l : List Raw) :
      tally l (fun r => tally e.draws (fun d => count s.scales.values (fun v => f v r d))) =
      tally s.scales.values (fun v => tally l (fun r => count e.draws (f v r))) := by
    induction l with
    | nil => simp [tally,Schedule.sumConst]
    | cons r l ih =>
      have add (vs : List (Scales F)) :
          tally vs (fun v => tally (r::l) (fun t => count e.draws (f v t))) =
          tally vs (fun v => count e.draws (f v r)) +
          tally vs (fun v => tally l (fun t => count e.draws (f v t))) := by
        induction vs with
        | nil => rfl
        | cons v vs ht =>
          simp only [tally,List.map_cons,List.sum_cons] at ht ⊢; omega
      rw [add,← ih,← swapCount e.draws s.scales.values (fun d v => f v r d)]
      rfl
  unfold unsupportedTotal samples
  rw [swap,← Nat.mul_assoc s.raw.length,Nat.mul_comm _ s.scales.values.length]
  have eq : s.scales.values.length * (s.raw.length*e.draws.length) =
      tally s.scales.values (fun _ => s.raw.length*e.draws.length) := by simp [tally,Schedule.sumConst]
  rw [eq]
  apply sumBound
  intro v hv
  exact placementBudget p g bits enc a s e plan v ((s.scales.support v).1 hv)

#print axioms fromSpanPlan
end Layer.Direct
