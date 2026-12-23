/- Two bounds for all later rows, including arbitrary mixtures with earlier rows. -/
import W375LaterCapacity
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 800
attribute [local irreducible] dataSlots masks wide fixed

noncomputable def excessWords (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => count s.raw (Excess bits e.field d)

theorem residualSplit (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^243 * eventMass s e (LaterResidual p bits) ≤ samples s e +
      2^243 * (excessWords bits s e * s.scales.values.length) := by
  let ok := fun d r => within p (directions e.field bits d) r
  let bad := fun d r (_ : Scales F) => Excess bits e.field d r
  have sub := massUnion s e (LaterResidual p bits) ok bad (by
    intro d r v h
    obtain ⟨bs,mb,f,mf,fit,hit,stop⟩ := maskWitness p bits d r v e.field h
    by_cases c : capacity bs.length (candidates (directions e.field bits d) bs r).length
    · exact .inl ⟨bs,mb,mb,c,f,candidateMem p _ _ _ f mf fit hit ((directionSpec _ _ _ f mf).1) v h.1 stop,stop⟩
    · exact .inr ⟨bs,mb,c⟩)
  have a : 2^243 * eventMass s e ok ≤ samples s e := by
    have b := sumBound e.draws
      (fun d => tally s.raw fun r => count s.scales.values (ok d r))
      (fun _ => s.raw.length * s.scales.values.length) (2^243) 1 (by
        intro d _
        have t := sumBound s.raw (fun r => count s.scales.values (ok d r))
          (fun _ => s.scales.values.length) (2^243) 1 (by
            intro r _; rw [Nat.one_mul]; exact withinScales p bits d s.scales e r)
        simp only [tally,Schedule.sumConst] at t
        exact t)
    simp only [Nat.one_mul,tally,Schedule.sumConst] at b
    unfold samples; rw [Nat.mul_left_comm]; exact b
  have b : eventMass s e bad ≤ excessWords bits s e * s.scales.values.length := by
    have t := sumBound e.draws (fun d => tally s.raw fun r => count s.scales.values (bad d r))
      (fun d => count s.raw (Excess bits e.field d)) 1 s.scales.values.length (by
        intro d _; rw [Nat.one_mul,Nat.mul_comm s.scales.values.length]
        apply restrictedSum
        · exact fun _ => List.length_filter_le _ _
        · intro r h
          unfold count
          rw [List.filter_eq_nil_iff.mpr (by
            intro v _; simp only [decide_eq_true_eq]; exact h)]
          rfl)
    rw [Nat.one_mul,Nat.mul_comm s.scales.values.length] at t
    exact t
  omega

-- Take the better estimate. The profile sum has no placement argument.
-- The other estimate counts placements only, with no scale enumeration.
noncomputable def laterAllowance (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  min (2^243 * laterTotal bits s e)
    (samples s e + 2^243 * (excessWords bits s e * s.scales.values.length))

theorem outsideBudget (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    2^243 * eventMass s e (OutsideCancel p bits) ≤
      2 * samples s e + laterAllowance bits s e := by
  let guarded := fun d r v => Valid v ∧ OutsideCancel p bits d r v
  have guard : eventMass s e (OutsideCancel p bits) = eventMass s e guarded := by
    unfold eventMass
    congr 1
    funext d; congr 1
    funext r; unfold count
    congr 1
    apply List.filter_congr
    intro v hv
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,guarded,(s.scales.support v).mp hv,true_and]
  rw [guard]
  have h := massUnion s e guarded (Charged p bits) (LaterResidual p bits)
    (fun d r v h => outsideSplit p bits d r v h.1 h.2)
  have a : 2^242 * eventMass s e (Charged p bits) ≤ samples s e := chargedBudget p bits s e
  have b : 2^243 * eventMass s e (LaterResidual p bits) ≤ laterAllowance bits s e :=
    Nat.le_min.mpr ⟨Nat.mul_le_mul_left _ (laterBudget p bits s e),residualSplit p bits s e⟩
  omega

theorem fixedLaterBudget (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (s : Sampling F) (e : Experiment F) :
    2^259 * eventMass s e (fun d r v => ¬∀ g, FixedReady (base p r) g v bits d) ≤
      (2^63 + 2^23 + 1 + 2^17) * samples s e + 2^16 * laterAllowance bits s e := by
  have sub := massUnion s e (fun d r v => ¬∀ g, FixedReady (base p r) g v bits d)
    (fun d r => FirstStageCancel (base p r) bits d) (OutsideCancel p bits) (by
      intro d r v fail
      have h : Residual (base p r) v (fixed (wide bits d (fun _ => 0))) :=
        Classical.byContradiction fun clean =>
          fail (fun g => fixedOriginal (base p r) g v bits d clean)
      obtain ⟨f,hf,data,miss⟩ := h
      by_cases first : InRows (selectedRows bits d (outerPoints bits d)) f
      · exact .inl ⟨f,first,data,miss⟩
      · exact .inr ⟨f,hf,first,data,miss⟩)
  have := firstStageBudget p bits enc s e
  have := outsideBudget p bits s e
  omega

#print axioms outsideBudget
#print axioms fixedLaterBudget

end Layer.Direct.Witness
