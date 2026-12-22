/- Group distinct normalized directions by exact data support before charging any shuffle words. -/
import W375LaterSampling
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] dataSlots

open scoped Classical in
noncomputable def fitting (ds : List (Z F → F)) (bs : List Pad) :=
  ds.filter fun f => decide (Fits bs f)

noncomputable def supports (ds : List (Z F → F)) (bs : List Pad) :=
  uniqueList ((fitting ds bs).map fun f => live f dataSlots)

noncomputable def bucket (ds : List (Z F → F)) (bs : List Pad) (js : List Data) :=
  (fitting ds bs).filter fun f => live f dataSlots == js

-- The count is clipped before summation. A whole family on identical
-- data addresses pays for the same shuffle event only once.
def scaleCap (total m k : Nat) :=
  min total (k * (m * total) / (2^128-1)^(m-1))

def profileCap (raw scales m n k : Nat) :=
  (m^n * raw / 1792^n) * scaleCap scales m k

def ProfileEvent (p : Public Data F) (ds : List (Z F → F)) (bs : List Pad)
    (js : List Data) (r : Raw) (v : Scales F) :=
  lands bs js r ∧ ∃ f ∈ bucket ds bs js, Stops (base p r) bs f v

theorem profileScales (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (s : Sampling F) (e : Experiment F) (bs : List Pad) (nd : bs.Nodup)
    (js : List Data) (r : Raw) :
    let ds := directions e.field bits d
    count s.scales.values (ProfileEvent p ds bs js r) ≤
      scaleCap s.scales.values.length bs.length (bucket ds bs js).length := by
  intro ds
  refine Nat.le_min.mpr ⟨List.length_filter_le _ _,?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (2:Nat)^128-1))).mpr
  rw [Nat.mul_comm]
  have a := unionScaled (bucket ds bs js) s.scales.values (Stops (base p r) bs)
    ((2^128-1)^(bs.length-1)) (bs.length*s.scales.values.length) (by
      intro f hf
      have mem := (List.mem_filter.mp (List.mem_filter.mp hf).1).1
      exact stopsCost _ _ e _ nd f (directionSpec _ _ _ f mem).1)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => h.2))) a

omit [Field F] [IsCharP F 2] [DecidableEq F] in
theorem restrictedSum {A : Type} (xs : List A) (p : A → Prop) (f : A → Nat)
    (k : Nat) (le : ∀ x, f x ≤ k) (zero : ∀ x, ¬p x → f x = 0) :
    tally xs f ≤ count xs p * k := by
  classical
  induction xs with
  | nil => simp [tally,count]
  | cons x xs ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : p x
    · rw [show count (x::xs) p = count xs p + 1 by simp [count,h],Nat.succ_mul]
      have := le x; omega
    · rw [show count (x::xs) p = count xs p by simp [count,h],zero x h,Nat.zero_add]
      exact ih

theorem profileBound (p : Public Data F) (bits : Nat → F) (d : Draws F)
    (s : Sampling F) (e : Experiment F) (bs : List Pad) (mb : bs ∈ masks)
    (js : List Data) (mj : js ∈ supports (directions e.field bits d) bs) :
    let ds := directions e.field bits d
    tally s.raw (fun r => count s.scales.values (ProfileEvent p ds bs js r)) ≤
      profileCap s.raw.length s.scales.values.length bs.length js.length
        (bucket ds bs js).length := by
  intro ds
  obtain ⟨nd,_,cap⟩ := maskSpec bs mb
  have ord : Ordered js := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ((uniqueMem _ _).mp mj)
    exact List.Pairwise.filter _ orderedData
  have b := restrictedSum s.raw (lands bs js)
    (fun r => count s.scales.values (ProfileEvent p ds bs js r)) _
    (profileScales p bits d s e bs nd js) (by
      intro r h; unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro v _; simp only [decide_eq_true_eq]; exact fun hit => h hit.1)]
      rfl)
  apply Nat.le_trans b
  apply Nat.mul_le_mul_right
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (1792:Nat)))).mpr
  rw [Nat.mul_comm]
  exact maskLands s bs (by omega) js ord

#print axioms profileBound

end Layer.Direct.Witness
