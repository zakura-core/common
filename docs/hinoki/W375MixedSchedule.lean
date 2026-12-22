/- Any simultaneous selection of at most sixteen of the 39 first-stage points. -/
import W375ConcreteMoments
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] wide novel

def outerPoints (bits : Nat → F) (d : Draws F) :=
  (List.ofFn fun i : Fin 2 => (d.pins i)^16) ++
    (List.ofFn fun i : Fin 6 => (d.samples₁ 0 i)^8) ++
    (List.ofFn fun i : Fin 31 => bits (d.first i).val)

def atOuter (bits : Nat → F) (d : Draws F) (xs : List F) (q : Q F) :=
  let s := wide bits d (fun _ => 0)
  (∃ i, (d.pins i)^16 ∈ xs ∧ q = s.pins i) ∨
  (∃ j : Fin 12, (sample d 0 (j.val/2))^8 ∈ xs ∧ q = s.deep₁ 0 j) ∨
  (∃ i j, bits (d.first i).val ∈ xs ∧ q = s.first i j)

open scoped Classical in
noncomputable def selectedRows (bits : Nat → F) (d : Draws F) (xs : List F) :=
  (fixed (wide bits d (fun _ => 0))).filter fun q => decide (atOuter bits d xs q)

omit [IsCharP F 2] in
theorem selectedIff (bits : Nat → F) (d : Draws F) (xs : List F) (q : Q F) :
    q ∈ selectedRows bits d xs ↔ atOuter bits d xs q := by
  simp only [selectedRows,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [fixed,List.mem_append,List.mem_ofFn,block,List.mem_flatMap]
  rcases h with ⟨i,_,rfl⟩|⟨j,_,rfl⟩|⟨i,j,_,rfl⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨i,rfl⟩)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨0,List.mem_finRange _,j,rfl⟩)))))
  · exact .inl (.inl (.inl (.inr ⟨i,List.mem_finRange _,j,rfl⟩)))

omit [IsCharP F 2] in
theorem selectedMoments (bits : Nat → F) (d : Draws F) (xs : List F)
    (q : Q F) (hq : q ∈ selectedRows bits d xs) :
    LaneMoments bits xs (fun z => dot z q.row) := by
  rcases (selectedIff bits d xs q).mp hq with ⟨i,m,rfl⟩|⟨j,m,rfl⟩|⟨i,j,m,rfl⟩
  · exact pinMoments bits d xs i m
  · exact deepMoments bits d xs j m
  · exact firstMoments bits d xs i j m

def Mixed (bits : Nat → F) (d : Draws F) (f : Z F → F) :=
  ∃ xs ∈ subsets (outerPoints bits d), xs.length ≤ 16 ∧ InRows (selectedRows bits d xs) f

def MixedCancel (p : Public Data F) (bits : Nat → F) (d : Draws F) (v : Scales F) :=
  ∃ f, Mixed bits d f ∧ (∃ j, coeffAt f j ≠ 0) ∧ ∃ i, Vanishes p v f i

set_option exponentiation.threshold 800 in
theorem mixedCost (p : Public Data F) (bits : Nat → F) (enc : BinaryWords bits)
    (d : Draws F) (s : Accepted F) (e : Experiment F) :
    2^461 * count s.values (MixedCancel p bits d) ≤ s.values.length := by
  let ev := fun (xs : List F) v => xs.length ≤ 16 ∧ Residual p v (selectedRows bits d xs)
  have bound := unionScaled (subsets (outerPoints bits d)) s.values ev
    (2^500) s.values.length (by
      intro xs _
      by_cases cap : xs.length ≤ 16
      · apply Nat.le_trans _ (momentCost p bits (regularBits bits enc) xs cap _
          (selectedMoments bits d xs) s e)
        exact Nat.mul_le_mul_left _ (monotoneCount _ _ _ (fun _ h => h.2))
      · unfold count
        rw [List.filter_eq_nil_iff.mpr (by
          intro v _; simp only [decide_eq_true_eq]; exact fun h => cap h.1)]
        simp)
  have size : (outerPoints bits d).length = 39 := by
    simp [outerPoints]
  rw [subsetCount,size,show (2:Nat)^500 = 2^39 * 2^461 by decide,Nat.mul_assoc] at bound
  apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left bound (by decide))
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,⟨xs,hxs,cap,hf⟩,data,miss⟩
  exact ⟨xs,hxs,cap,f,hf,data,miss⟩

#print axioms mixedCost

end Layer.Direct.Witness
