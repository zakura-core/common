/- Combine the novel-basis draw bound with the raw-word and accepted-scale bound. -/
import W375QueryResidual
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def UnresolvedWitness (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F)
    (f : Z F → F) :=
  let qs := fixed (wide bits d (fun _ => 0))
  InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ (∃ i, Vanishes (base p r) v f i) ∧
    (live f dataSlots).length < 17820 ∧ ¬WideSupport (base p r) f 1252 ∧
    Narrow qs f ∧ ¬InRows (List.ofFn (messages d)) f ∧
    ¬WithQueries bits d f ∧ ∀ i, ¬InRows (firstGroup bits d i) f

def Unresolved (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  ∃ f, UnresolvedWitness p bits d r v f

theorem remainingCases (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (r : Raw) (v : Scales F) (bad : Remaining p bits d r v)
    (out : ¬OuterException bits d) (ok : ¬Charged p bits d r v) :
    Unresolved p bits d r v := by
  obtain ⟨f,hf,data,miss,few,thin,narrow,other⟩ := bad
  refine ⟨f,hf,data,miss,few,thin,narrow,other,?_,?_⟩
  · intro c
    have := queryFloor bits (regularBits bits enc) d out f hf.1 c
    omega
  · intro i group
    exact ok (queryCharged p bits (regularBits bits enc) d r v i ⟨f,group,data,miss⟩)

theorem fixedAfterMajority (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (r : Raw) (v : Scales F) (h : Interior d)
    (out : ¬OuterException bits d) (ok : ¬Charged p bits d r v)
    (rest : ¬Unresolved p bits d r v) (g : Claim Data F) :
    FixedReady (base p r) g v bits d := by
  apply fixedReduction p bits d r v h ok _ g
  exact fun bad => rest (remainingCases p bits enc d r v bad out ok)

-- Only the part removed from Remaining. The Boolean fold cost is
-- already accounted for separately by interiorCost.
noncomputable def removedTotal (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => tally s.raw fun r => count s.scales.values fun v =>
    Remaining p bits d r v ∧ ¬Unresolved p bits d r v

theorem removedBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^242 * removedTotal p bits s e ≤ (16386 * 2^114 + 1) * samples s e := by
  apply addDrawCost p bits s e _ _ (outerMass bits e)
    (fun d r v => Remaining p bits d r v ∧ ¬Unresolved p bits d r v)
  rintro d r v out ⟨bad,rest⟩
  exact Classical.byContradiction fun ok => rest (remainingCases p bits enc d r v bad out ok)

-- Charge the shared mixer event once, including the earlier fold exclusions.
theorem jointCovered (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^242 * tally e.draws (fun d => tally s.raw fun r => count s.scales.values fun v =>
      ¬Unresolved p bits d r v ∧ ¬∀ g, FixedReady (base p r) g v bits d) ≤
      (16402 * 2^114 + 1) * samples s e := by
  let except := fun d => ¬Interior d ∨ OuterException bits d
  have cost : 2^128 * count e.draws except ≤ 16402 * e.draws.length := by
    have a := eitherCount e.draws (fun d => ¬Interior d) (OuterException bits) except (fun _ h => h)
    have := interiorCost e
    have := outerMass bits e
    omega
  apply addDrawCost p bits s e except _ cost
  rintro d r v out ⟨rest,bad⟩
  exact Classical.byContradiction fun ok =>
    bad (fixedAfterMajority p bits enc d r v
      (Classical.byContradiction fun h => out (.inl h)) (fun h => out (.inr h)) ok rest)

#print axioms fixedAfterMajority
#print axioms removedBudget
#print axioms jointCovered

end Layer.Direct.Witness
