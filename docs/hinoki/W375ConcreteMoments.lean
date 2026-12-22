/- The first-stage interleavings all use the same twelve-bit novel basis within each lane. -/
import W375MomentCount
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

attribute [local irreducible] novel gather

omit [IsCharP F 2] [DecidableEq F] in
theorem wordGather (w : Vec F) (s j m n : Nat) (hj : j < s) (hm : m < 65536)
    (fits : s*n ≤ 65536) :
    dot (unitVec (wordAt m)) (gather (lane input s j) w n) =
      if m%s = j ∧ m/s < n then w (m/s) else 0 := by
  induction n with
  | zero => simp [gather,dot]
  | succ n ih =>
    rw [Nat.mul_succ] at fits
    have a : dot (unitVec (wordAt m) : Z F) (lane input s j n) =
        if m = s*n+j then 1 else 0 := by
      change dot _ [(wordAt (s*n+j),1)] = _
      simp only [dot,unitVec]
      by_cases e : m = s*n+j
      · rw [e,ite_eq_left rfl,ite_eq_left rfl]; grind
      · have ne : wordAt m ≠ wordAt (s*n+j) := fun h => e (wordEq _ _ hm (by omega) h)
        rw [ite_eq_right ne,ite_eq_right e]; grind
    have iffSlot : m = s*n+j ↔ m%s = j ∧ m/s = n := by
      constructor
      · intro h; rw [h,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
        exact ⟨rfl,by rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]⟩
      · rintro ⟨e,t⟩; rw [← e,← t,Nat.add_comm,Nat.mod_add_div]
    rw [gatherSucc,ih (by omega),a]
    by_cases eq : m = s*n+j
    · obtain ⟨r,t⟩ := iffSlot.mp eq
      rw [ite_eq_left eq,r,t]; simp only [Nat.lt_irrefl,true_and,ite_false,Nat.lt_succ_self,ite_true]
      grind
    · have := mt iffSlot.mpr eq
      rw [ite_eq_right eq]; grind

omit [DecidableEq F] [IsCharP F 2] in
theorem atPointMoments (xs : List F) (x a : F) (mem : x ∈ xs) :
    Moments xs (fun u => u x * a) := by
  constructor
  · intro k u v; grind
  · intro u hu; rw [hu x mem]; grind

omit [IsCharP F 2] in
theorem pinValue (bits : Nat → F) (d : Draws F) (i : Fin 2) (l : Fin 16)
    (k : Nat) (hk : k < 4096) :
    valueAt (fun z => dot z ((wide bits d (fun _ => 0)).pins i).row) l k =
      novel bits ((d.pins i)^16) 12 k * (d.pins i)^l.val := by
  have eq : input (F:=F) = lane input 1 0 := by funext j; simp [lane]
  simp only [valueAt,wide]
  rw [eq,wordGather _ _ _ _ _ (by decide) (by omega) (by decide),
    ite_eq_left (by omega)]
  simp only [Nat.div_one,interleaved,show (16*k+l.val)/16 = k by omega,
    show (16*k+l.val)%16 = l.val by omega]

omit [IsCharP F 2] in
theorem pinMoments (bits : Nat → F) (d : Draws F) (xs : List F)
    (i : Fin 2) (mem : (d.pins i)^16 ∈ xs) :
    LaneMoments bits xs (fun z => dot z ((wide bits d (fun _ => 0)).pins i).row) := by
  intro l
  refine ⟨_,atPointMoments xs _ ((d.pins i)^l.val) mem,?_⟩
  exact pinValue bits d i l

omit [IsCharP F 2] in
theorem deepValue (bits : Nat → F) (d : Draws F) (j : Fin 12) (l : Fin 16)
    (k : Nat) (hk : k < 4096) :
    valueAt (fun z => dot z ((wide bits d (fun _ => 0)).deep₁ 0 j).row) l k =
      novel bits ((sample d 0 (j.val/2))^8) 12 k * (if l.val%2 = j.val%2 then (sample d 0 (j.val/2))^(l.val/2) else 0) := by
  have init : msg d 0 = input := by simp [msg]
  simp only [valueAt,wide,deepRow,Fin.val_zero,init,deep,ite_true]
  rw [wordGather _ _ _ _ _ (by omega) (by omega) (by decide)]
  simp only [interleaved,show (16*k+l.val)%2 = l.val%2 by omega,
    show (16*k+l.val)/2 < half 0 by unfold half; omega, and_true,
    show (16*k+l.val)/2/8 = k by omega,show (16*k+l.val)/2%8 = l.val/2 by omega]
  split <;> grind

omit [IsCharP F 2] in
theorem deepMoments (bits : Nat → F) (d : Draws F) (xs : List F)
    (j : Fin 12) (mem : (sample d 0 (j.val/2))^8 ∈ xs) :
    LaneMoments bits xs (fun z => dot z ((wide bits d (fun _ => 0)).deep₁ 0 j).row) := by
  intro l
  let x := sample d 0 (j.val/2)
  refine ⟨_,atPointMoments xs _ (if l.val%2 = j.val%2 then x^(l.val/2) else 0) mem,?_⟩
  exact deepValue bits d j l

omit [IsCharP F 2] in
theorem firstValue (bits : Nat → F) (d : Draws F) (i : Fin 31) (j l : Fin 16)
    (k : Nat) (hk : k < 4096) :
    valueAt (fun z => dot z ((wide bits d (fun _ => 0)).first i j).row) l k =
      novel bits (bits (d.first i).val) 12 k * (if l = j then 1 else 0) := by
  simp only [valueAt,wide,leaf]
  rw [wordGather _ _ _ _ _ j.isLt (by omega) (by decide)]
  simp only [show (16*k+l.val)%16 = l.val by omega,show (16*k+l.val)/16 = k by omega,
    show k < 2^12 from hk,and_true,Fin.ext_iff]
  split <;> grind

omit [IsCharP F 2] in
theorem firstMoments (bits : Nat → F) (d : Draws F) (xs : List F)
    (i : Fin 31) (j : Fin 16) (mem : bits (d.first i).val ∈ xs) :
    LaneMoments bits xs (fun z => dot z ((wide bits d (fun _ => 0)).first i j).row) := by
  intro l
  refine ⟨_,atPointMoments xs _ (if l = j then 1 else 0) mem,?_⟩
  exact firstValue bits d i j l

#print axioms pinMoments
#print axioms deepMoments
#print axioms firstMoments

end Layer.Direct.Witness
