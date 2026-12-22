/- Isolate the remaining combinations in the concrete fixed schedule. -/
import W375MessageResidual
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def foldGuess (i : Fin 8) (b : Bool) : Guess F := ⟨.fold i,fun _ => if b then 1 else 0⟩

omit [IsCharP F 2] [DecidableEq F] in
theorem interiorCost (e : Experiment F) :
    2^128 * count e.draws (fun d => ¬Interior d) ≤ 16 * e.draws.length := by
  let event := fun (i : Fin 8) (d : Draws F) =>
    matchesGuess (foldGuess i false) d ∨ matchesGuess (foldGuess i true) d
  have b := unionScaled (List.finRange 8) e.draws event (2^128) (2*e.draws.length) (by
    intro i _
    have a := eitherCount e.draws (matchesGuess (foldGuess i false))
      (matchesGuess (foldGuess i true)) (event i) (fun _ h => h)
    have c := guessCost (foldGuess i false) e
    have t := guessCost (foldGuess i true) e
    have := Nat.mul_div_le e.draws.length (2^128)
    omega)
  rw [List.length_finRange,← Nat.mul_assoc] at b
  apply Nat.le_trans _ b
  apply Nat.mul_le_mul_left
  apply monotoneCount
  intro d bad
  apply Classical.byContradiction
  intro none
  exact bad fun i => ⟨fun h => none ⟨i,List.mem_finRange _,.inl h⟩,
    fun h => none ⟨i,List.mem_finRange _,.inr h⟩⟩

def Remaining (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  let qs := fixed (wide bits d (fun _ => 0))
  ∃ f, InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ (∃ i, Vanishes (base p r) v f i) ∧
    (live f dataSlots).length < 17820 ∧ ¬WideSupport (base p r) f 1252 ∧
    Narrow qs f ∧ ¬InRows (List.ofFn (messages d)) f

theorem fixedReduction (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (h : Interior d) (outside : ¬Charged p bits d r v)
    (small : ¬Remaining p bits d r v) (g : Claim Data F) :
    FixedReady (base p r) g v bits d := by
  apply fixedExcept p bits d r v outside _ g
  rintro ⟨f,hf,nz,miss,few,thin,narrow⟩
  exact small ⟨f,hf,nz,miss,few,thin,narrow,
    fun hm => messageExcluded bits d h f hm nz narrow⟩

#print axioms interiorCost
#print axioms fixedReduction


-- Count only failures outside the remaining span problem. The same
-- exception covers every choice of claim, including the extended weights.
def coveredFailure (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  ¬Remaining p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d

noncomputable def coveredTotal (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => tally s.raw fun r => count s.scales.values (coveredFailure p bits d r)

theorem addDrawCost (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (exception : Draws F → Prop) (k : Nat)
    (cost : 2^128 * count e.draws exception ≤ k * e.draws.length)
    (event : Draws F → Raw → Scales F → Prop)
    (charge : ∀ d r v, ¬exception d → event d r v → Charged p bits d r v) :
    2^242 * tally e.draws (fun d => tally s.raw fun r => count s.scales.values (event d r)) ≤
      (k * 2^114 + 1) * samples s e := by
  classical
  let n := s.raw.length * s.scales.values.length
  have aux (ds : List (Draws F)) :
      tally ds (fun d => tally s.raw fun r => count s.scales.values (event d r)) ≤
        count ds exception * n +
        tally ds (fun d => tally s.raw fun r => count s.scales.values (Charged p bits d r)) := by
    induction ds with
    | nil => simp [tally,count]
    | cons d ds ih =>
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      by_cases h : ¬exception d
      · have a := sumBound s.raw
          (fun r => count s.scales.values (event d r))
          (fun r => count s.scales.values (Charged p bits d r)) 1 1 (by
            intro r _
            rw [Nat.one_mul,Nat.one_mul]
            apply monotoneCount
            exact fun v bad => charge d r v h bad)
        simp only [Nat.one_mul,tally] at a
        rw [show count (d::ds) exception = count ds exception
          by simp [count,h]]
        omega
      · have a := sumBound s.raw
          (fun r => count s.scales.values (event d r))
          (fun _ => s.scales.values.length) 1 1 (by
            intro r _
            rw [Nat.one_mul,Nat.one_mul]
            exact List.length_filter_le _ _)
        simp only [Nat.one_mul,tally,Schedule.sumConst] at a
        rw [show count (d::ds) exception = count ds exception+1
          by simp [count,show exception d from Classical.byContradiction h],Nat.succ_mul]
        unfold n at ih ⊢
        omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (aux e.draws))
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add _ (chargedBudget p bits s e)
  have b := Nat.mul_le_mul_left (2^114) (Nat.mul_le_mul_right n cost)
  rw [show (2:Nat)^242 = 2^114*2^128 by decide]
  unfold samples
  unfold n at b ⊢
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans b (Nat.le_of_eq (by ac_rfl)))

theorem coveredBound (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) :
    2^242 * coveredTotal p bits s e ≤ (16 * 2^114 + 1) * samples s e := by
  apply addDrawCost p bits s e _ _ (interiorCost e) (coveredFailure p bits)
  rintro d r v h ⟨small,bad⟩
  exact Classical.byContradiction fun out =>
    bad (fixedReduction p bits d r v (Classical.byContradiction h) out small)

#print axioms coveredBound

end Layer.Direct.Witness
