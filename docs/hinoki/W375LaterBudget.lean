/- An upper bound on the complete residual using only the row support counts and sample sizes. -/
import W375LaterProfiles
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

set_option exponentiation.threshold 800
attribute [local irreducible] dataSlots masks wide fixed

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem sumLe {A : Type} (xs : List A) (u v : A → Nat) (h : ∀ x ∈ xs, u x ≤ v x) :
    tally xs u ≤ tally xs v := by
  have b := sumBound xs u v 1 1 (by intro x m; simpa using h x m)
  simpa using b

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem unionMass {A B C : Type} (xs : List A) (ys : List B) (zs : List C)
    (event : A → B → C → Prop) (cost : A → Nat)
    (le : ∀ x ∈ xs, tally ys (fun y => count zs (event x y)) ≤ cost x) :
    tally ys (fun y => count zs fun z => ∃ x ∈ xs, event x y z) ≤ tally xs cost := by
  induction xs with
  | nil =>
    have zero (y : B) : count zs (fun z => ∃ x ∈ ([] : List A), event x y z) = 0 := by
      simp [count]
    simp only [zero,tally,Schedule.sumConst,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.le_refl]
  | cons x xs ih =>
    have h := le x (by simp)
    have tail := ih (fun a m => le a (List.mem_cons_of_mem _ m))
    have sub (l : List B) :
        tally l (fun y => count zs fun z => ∃ a ∈ x::xs, event a y z) ≤
        tally l (fun y => count zs (event x y)) +
        tally l (fun y => count zs fun z => ∃ a ∈ xs, event a y z) := by
      induction l with
      | nil => simp [tally]
      | cons y l prev =>
        have a := eitherCount zs (event x y) (fun z => ∃ a ∈ xs, event a y z)
          (fun z => ∃ a ∈ x::xs, event a y z) (by
            rintro z ⟨b,m,hit⟩
            rcases List.mem_cons.mp m with rfl|hb
            · exact .inl hit
            · exact .inr ⟨b,hb,hit⟩)
        simp only [tally,List.map_cons,List.sum_cons] at prev ⊢
        omega
    exact Nat.le_trans (sub ys) (Nat.add_le_add h tail)

noncomputable def maskCost (ds : List (Z F → F)) (raw scales : Nat) (bs : List Pad) :=
  tally (supports ds bs) fun js => profileCap raw scales bs.length js.length (bucket ds bs js).length

-- The bound never enumerates mixer words or scale vectors.
noncomputable def laterCost (bits : Nat → F) (a : Alphabet F) (raw scales : Nat)
    (d : Draws F) :=
  min (raw * scales) (tally masks (maskCost (directions a bits d) raw scales))

theorem laterPerDraw (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (s : Sampling F) (e : Experiment F) :
    tally s.raw (fun r => count s.scales.values (LaterResidual p bits d r)) ≤
      laterCost bits e.field s.raw.length s.scales.values.length d := by
  classical
  refine Nat.le_min.mpr ⟨?_,?_⟩
  · have h := sumLe s.raw (fun r => count s.scales.values (LaterResidual p bits d r))
      (fun _ => s.scales.values.length) (fun _ _ => List.length_filter_le _ _)
    simpa only [tally,Schedule.sumConst] using h
  let ds := directions e.field bits d
  let event := fun bs r v => ∃ js ∈ supports ds bs, ProfileEvent p ds bs js r v
  have b := unionMass masks s.raw s.scales.values event
    (maskCost ds s.raw.length s.scales.values.length) (by
      intro bs mb
      exact unionMass (supports ds bs) _ _ (ProfileEvent p ds bs) _
        (profileBound p bits d s e bs mb))
  apply Nat.le_trans _ b
  apply sumLe
  intro r _
  apply monotoneCount
  intro v bad
  obtain ⟨bs,mb,f,mf,fit,land,stop⟩ := maskWitness p bits d r v e.field bad
  have m : f ∈ fitting ds bs := List.mem_filter.mpr ⟨mf,_root_.decide_eq_true fit⟩
  exact ⟨bs,mb,live f dataSlots,(uniqueMem _ _).mpr (List.mem_map.mpr ⟨f,m,rfl⟩),
    land,f,List.mem_filter.mpr ⟨m,by simp⟩,stop⟩

noncomputable def laterTotal (bits : Nat → F) (s : Sampling F) (e : Experiment F) :=
  tally e.draws (laterCost bits e.field s.raw.length s.scales.values.length)

theorem laterBudget (p : Public Data F) (bits : Nat → F) (s : Sampling F) (e : Experiment F) :
    eventMass s e (LaterResidual p bits) ≤ laterTotal bits s e :=
  sumLe _ _ _ (fun d _ => laterPerDraw p bits d s e)

end Layer.Direct.Witness
