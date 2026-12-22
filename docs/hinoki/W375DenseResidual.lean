/- After W375ScaleEquations and W375RowForms. Count the union over
   all row combinations and all choices of a single reserved pad. -/
import W375ScaleEquations
import W375RowForms
namespace Layer.Direct.Witness
open Lean.Grind Joint Coverage Opening Schedule Concrete RandomMixer BatchLine
variable {F : Type} [Field F] [IsCharP F 2] [DecidableEq F]
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def WideSupport (p : Public Data F) (f : Z F → F) (n : Nat) :=
  ∃ is : List Pad, is.Nodup ∧ n ≤ is.length ∧ ∀ i ∈ is, Loaded p f i

def DenseEvent (p : Public Data F) (qs : List (Q F)) (n : Nat) (v : Scales F) :=
  ∃ f, InRows qs f ∧ WideSupport p f (n+1) ∧ ∃ i, Vanishes p v f i

omit [DecidableEq F] in
theorem perForm (p : Public Data F) (f : Z F → F) (n : Nat) (a : Alphabet F)
    (s : Accepted F) (size : a.elems.length = 2^128) (lin : Lin f)
    (many : WideSupport p f (n+1)) (i : Pad) :
    (2^128-1)^n * count s.values (fun v => Vanishes p v f i) ≤ s.values.length := by
  obtain ⟨is,nd,len,loaded⟩ := many
  have sz : n ≤ (is.erase i).length := by
    by_cases h : i ∈ is
    · rw [List.length_erase_of_mem h]; omega
    · rw [List.erase_of_not_mem h]; omega
  have b := scalePower p f lin a s (is.erase i) (nd.erase i)
    (fun j hj => loaded j (List.mem_of_mem_erase hj))
  rw [size] at b
  apply Nat.le_trans _ b
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) sz)
  exact monotoneCount _ _ _ (fun v h j hj => h j (by intro eq; subst j; exact nd.not_mem_erase hj))

omit [DecidableEq F] in
theorem denseCount (p : Public Data F) (qs : List (Q F)) (n : Nat) (a : Alphabet F)
    (s : Accepted F) (size : a.elems.length = 2^128) :
    (2^128-1)^n * count s.values (DenseEvent p qs n) ≤
      (2^128)^qs.length * (2048 * s.values.length) := by
  let ev := fun f v => InRows qs f ∧ WideSupport p f (n+1) ∧ ∃ i, Vanishes p v f i
  have b := unionScaled (forms a qs) s.values ev ((2^128-1)^n) (2048*s.values.length) (by
    intro f _
    by_cases ok : InRows qs f ∧ WideSupport p f (n+1)
    · have one := unionScaled (List.finRange 2048) s.values (fun i v => Vanishes p v f i)
        ((2^128-1)^n) s.values.length (fun i _ => perForm p f n a s size ok.1.1 ok.2 i)
      rw [List.length_finRange] at one
      apply Nat.le_trans _ one
      apply Nat.mul_le_mul_left
      apply monotoneCount
      rintro v ⟨_,_,i,hi⟩
      exact ⟨i,List.mem_finRange _,hi⟩
    · unfold count
      rw [List.filter_eq_nil_iff.mpr (by
        intro v _; simp only [decide_eq_true_eq]
        exact fun h => ok ⟨h.1,h.2.1⟩)]
      simp)
  rw [formCount,size] at b
  apply Nat.le_trans _ b
  apply Nat.mul_le_mul_left
  apply monotoneCount
  rintro v ⟨f,h,many,hit⟩
  exact ⟨f,represented a qs f h,h,many,hit⟩

-- Avoid reducing the two large powers in the kernel.
private theorem powerDiff (x n : Nat) :
    (x-n) * x^n ≤ x * (x-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (x-1) ih)
    rw [Nat.mul_right_comm,Nat.mul_right_comm (x-n)]
    apply Nat.mul_le_mul_right
    by_cases h : n+1 ≤ x
    · have e : x-n = x-(n+1)+1 := by omega
      rw [e,Nat.succ_mul,Nat.mul_sub,Nat.mul_one]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : x ≤ n+1)]; simp

theorem scaleRatio (m n k hits total : Nat) (cap : n ≤ 1251)
    (room : k + 128*m + 12 ≤ 128*n)
    (b : (2^128-1)^n * hits ≤ (2^128)^m * (2048 * total)) :
    2^k * hits ≤ total := by
  let c := (2^128)^m * 2048
  have factor : 2 * (2^k * c) ≤ (2^128)^n := by
    unfold c
    rw [show (2048:Nat) = 2^11 by rfl,← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_add,← Nat.pow_add,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ratio : 2^k * c ≤ (2^128-1)^n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:Nat)^128)
    apply Nat.le_trans _ (powerDiff _ _)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ factor)
    rw [← Nat.mul_assoc (2^128-n)]
    exact Nat.mul_le_mul_right (2^k*c) (by omega)
  have pos : 0 < c := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_comm c,show c * total = _ from Nat.mul_assoc _ _ _]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ratio) b

omit [DecidableEq F] in
theorem scaleCost (p : Public Data F) (s : Accepted F) (e : Experiment F)
    (qs : List (Q F)) (n k : Nat) (cap : n ≤ 1251)
    (room : k + 128*qs.length + 12 ≤ 128*n) :
    2^k * count s.values (DenseEvent p qs n) ≤ s.values.length := by
  have b := denseCount p qs n e.field s e.size
  exact scaleRatio _ _ _ _ _ cap room b

theorem denseFixed (p : Public Data F) (s : Accepted F) (e : Experiment F)
    (bits : Nat → F) (d : Draws F) :
    2^244 * count s.values (DenseEvent p (fixed (wide bits d (fun _ => 0))) 1251) ≤
      s.values.length := by
  apply scaleCost p s e _ _ _ (by decide)
  rw [(sizes _ 0).1]; decide

#print axioms denseFixed

end Layer.Direct.Witness
