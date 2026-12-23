/- After W375FiberBudget. At the zero evaluation point the first
   query reads the first sixteen pads. Their columns need not be
   deleted in the scale proof. -/
import W375FiberBudget
namespace Layer.Direct
open Lean.Grind Joint Coverage Opening Schedule Concrete
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]

omit [DecidableEq F] [IsCharP F 2] in
private theorem atZero (bits : Nat → F) (n i : Nat) (lt : i < 2^n) :
    novel bits 0 n i = if i = 0 then 1 else 0 := by
  have zero (l : List F) : subspace l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      unfold subspace at *
      rw [List.foldl_cons,show (0:F)*(0+c) = 0 by grind]; exact ih
  induction n with
  | zero => rw [novel,ite_eq_left (by simp at lt; omega)]
  | succ n ih =>
    by_cases low : i < 2^n
    · simp only [novel,Nat.testBit_lt_two_pow low,Bool.false_eq_true,ite_false,ih low]
    have high := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt low) lt
    have nz : i ≠ 0 := by have := Nat.two_pow_pos n; omega
    simp only [novel,high,ite_true,zero,ite_eq_right nz]; grind

omit [DecidableEq F] [IsCharP F 2] in
theorem zeroLeaf (bits : Nat → F) (pos : Nat) (h : bits pos = 0) (j : Fin 16) (z : Z F) :
    dot z (leaf bits input 12 pos j.val) = z (.inl ⟨j.val,by omega⟩) := by
  have aux (n : Nat) (lt : n < 2^12) :
      dot z (gather (lane input 16 j.val) (novel bits 0 12) (n+1)) =
        dot z (input j.val) := by
    induction n with
    | zero =>
      rw [gatherSucc,atZero bits 12 0 lt]
      simp only [lane,gather,List.range_zero,List.flatMap_nil,dot,Nat.mul_zero,Nat.zero_add,ite_true]
      grind
    | succ n ih =>
      rw [gatherSucc,ih (by omega),atZero bits _ _ lt,ite_eq_right (Nat.succ_ne_zero n)]; grind
  rw [leaf,h,aux 4095 (by decide)]
  have eq : input j.val = [(.inl ⟨j.val,by omega⟩,(1:F))] := by
    simp only [input,loc,dite_eq_left (show j.val/256%256 < 8 by omega)]
    congr 3; apply Fin.ext; dsimp only; omega
  rw [eq,dot,dot]; grind

attribute [local irreducible] leaf
theorem queryInvariant (bits : Nat → F) (d : Draws F) (b : Vec F) (p : Public Data F)
    (g : Claim Data F) {n : Nat} (le : n ≤ 15) (J : Fin n → Slot) (t : F)
    (i : Fin 31) (h : bits (d.first i).val = 0) (j : Fin 16) :
    (selectedRows p g b (wide bits d b) le J t).invariantAt ⟨j.val,by omega⟩ := by
  apply Group.determined
  intro z w hz
  have mem : (wide bits d b).first i j ∈ fixed (wide bits d b) := by
    simp only [fixed,block,List.mem_append,List.mem_flatMap]
    exact .inl (.inl (.inl (.inr ⟨i,List.mem_finRange i,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)))
  have eq := hz ((wide bits d b).first i j)
    (List.mem_append_left (List.ofFn (fun k => moving (wide bits d b) t (J k))) mem)
  simp only [wide,zeroLeaf bits _ h] at eq
  exact eq

#print axioms queryInvariant
end Layer.Direct
