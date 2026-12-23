/- Average over the original shuffle words and accepted scales. -/
import W375ShortCombinations
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Brief (p : Public Data F) (qs : List (Q F)) (r : Raw) (v : Scales F) :=
  ∃ m ∈ List.range 393, ByLength p qs m r v

def Charged (p : Public Data F) (bits : Nat → F) (d : Draws F) (r : Raw) (v : Scales F) :=
  Counted p bits d r v ∨ Brief p (fixed (wide bits d (fun _ => 0))) r v

def Narrow (qs : List (Q F)) (f : Z F → F) :=
  ∀ ts : List (Q F), ts ⊆ qs → ts.length ≤ 392 → InRows ts f →
    (live f dataSlots).length < cutoff ts.length

def Outstanding (p : Public Data F) (qs : List (Q F)) (v : Scales F) :=
  ∃ f, InRows qs f ∧ (∃ j, coeffAt f j ≠ 0) ∧ (∃ i, Vanishes p v f i) ∧
    (live f dataSlots).length < 17820 ∧ ¬WideSupport p f 1252 ∧ Narrow qs f

theorem fixedExcept (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (r : Raw) (v : Scales F) (outside : ¬Charged p bits d r v)
    (small : ¬Outstanding (base p r) (fixed (wide bits d (fun _ => 0))) v) (g : Claim Data F) :
    FixedReady (base p r) g v bits d := by
  apply fixedOutside p bits d r v (fun h => outside (.inl h)) _ g
  rintro ⟨f,hf,nz,miss,few,thin⟩
  refine small ⟨f,hf,nz,miss,few,thin,?_⟩
  intro ts sub len h
  apply Nat.lt_of_not_le
  intro big
  apply outside
  refine .inr ⟨ts.length,List.mem_range.mpr (by omega),ts,allLists _ _ sub,?_⟩
  by_cases many : WideSupport (base p r) f (stepCount ts.length+1)
  · exact .inr ⟨f,h,many,miss⟩
  · exact .inl ⟨f,h,big,many⟩

theorem chargedDraw (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) (d : Draws F) :
    2^242 * tally s.raw (fun r => count s.scales.values (Charged p bits d r)) ≤
      s.raw.length * s.scales.values.length := by
  let qs := fixed (wide bits d (fun _ => 0))
  let n := s.raw.length * s.scales.values.length
  have len : qs.length = 1249 := (sizes _ 0).1
  have b := jointUnion (List.range 393) s.raw s.scales.values (ByLength p qs)
    (2^255) n (by
      intro m hm
      have := List.mem_range.mp hm
      exact lengthCost p qs s e m (by omega) (by omega))
  rw [List.length_range] at b
  have a := countedDraw p bits s e d
  have aux (l : List Raw) :
      tally l (fun r => count s.scales.values (Charged p bits d r)) ≤
      tally l (fun r => count s.scales.values (Counted p bits d r)) +
      tally l (fun r => count s.scales.values (Brief p qs r)) := by
    induction l with
    | nil => simp [tally]
    | cons r l ih =>
      have h := eitherCount s.scales.values (Counted p bits d r) (Brief p qs r)
        (Charged p bits d r) (fun _ h => h)
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (aux s.raw))
  unfold Brief
  unfold n at b
  omega

noncomputable def chargedTotal (p : Public Data F) (bits : Nat → F)
    (s : Sampling F) (e : Experiment F) :=
  tally e.draws fun d => tally s.raw fun r => count s.scales.values (Charged p bits d r)

theorem chargedBudget (p : Public Data F) (bits : Nat → F) (s : Sampling F)
    (e : Experiment F) : 2^242 * chargedTotal p bits s e ≤ samples s e := by
  have b := sumBound e.draws
    (fun d => tally s.raw fun r => count s.scales.values (Charged p bits d r))
    (fun _ => s.raw.length * s.scales.values.length) (2^242) 1 (by
      intro d _; rw [Nat.one_mul]; exact chargedDraw p bits s e d)
  simp only [Nat.one_mul,tally,Schedule.sumConst] at b
  unfold samples; rw [Nat.mul_left_comm]
  exact b

#print axioms fixedExcept
#print axioms chargedBudget

end Layer.Direct.Witness
