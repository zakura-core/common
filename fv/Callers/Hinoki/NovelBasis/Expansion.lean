import Kernels.BinaryField.Batch

/-! The output of stage i becomes input to stage i+1. The execution
relation takes the given normalized factors in order. It permits any
implementation satisfying the one-call contract on the current buffer. -/
namespace Callers.Hinoki.NovelBasis
open Spec.F128 Kernels.BinaryField

def value (weight : Element) (factor : Nat → Element) : Nat → Nat → Element
  | 0, _ => weight
  | i+1, j =>
    if j < 2^i then value weight factor i j
    else mul (value weight factor i (j-2^i)) (factor i)

/-- The caller writes slot zero first. At each iteration it splits at half
of the new length. Only that iteration's two slices must be disjoint. -/
inductive Expansion (base : Nat) (m : Buffer) (weight : Element)
    (factor : Nat → Element) : Nat → Buffer → Prop
  | seed : Expansion base m weight factor 0 (fun p => if p = base then weight else m p)
  | step {i x y} : Expansion base m weight factor i x →
      MulScalarInto base (base+2^i) (2^i) (factor i) x y →
      Expansion base m weight factor (i+1) y

variable {base i : Nat} {m out : Buffer} {weight : Element} {factor : Nat → Element}

theorem splitFits (log : Nat) (lt : i < log) :
    Separate base (base+2^i) (2^i) ∧ base+2^i+2^i ≤ base+2^log := by
  have h : 2^(i+1) ≤ (2:Nat)^log := Nat.pow_le_pow_right (by decide) lt
  rw [Nat.pow_succ] at h
  exact ⟨Or.inl (Nat.le_refl _),by omega⟩

theorem correct (e : Expansion base m weight factor i out) :
    (∀ j, j < 2^i → out (base+j) = value weight factor i j) ∧
    (∀ p, p < base ∨ base+2^i ≤ p → out p = m p) := by
  induction e with
  | seed =>
    constructor
    · intro j hj
      rw [Nat.pow_zero] at hj
      simp [show j = 0 by omega,value]
    · intro p hp
      rw [Nat.pow_zero] at hp
      exact ite_eq_right (by omega)
  | @step i x y _ call ih =>
    constructor
    · intro j hj
      rw [Nat.pow_succ] at hj
      rw [value]
      split
      · rename_i lo
        exact (call.unchanged (base+j) (by omega)).trans (ih.1 j lo)
      · have h := call.result (j-2^i) (by omega)
        rw [show base+2^i+(j-2^i) = base+j by omega,ih.1 _ (by omega)] at h
        exact h
    · intro p hp
      rw [Nat.pow_succ] at hp
      exact (call.unchanged p (by omega)).trans (ih.2 p (by omega))

def execute (base : Nat) (m : Buffer) (weight : Element) (factor : Nat → Element)
    (width : Nat → Nat) : Nat → Buffer
  | 0 => fun p => if p = base then weight else m p
  | i+1 => run base (base+2^i) (factor i) (execute base m weight factor width i)
      (schedule (2^i) (width i))

theorem realizes (width : Nat → Nat) (n : Nat) :
    Expansion base m weight factor n (execute base m weight factor width n) := by
  induction n with
  | zero => exact .seed
  | succ i ih =>
    exact .step ih (schedule_correct _ _ _ _ _ _ (Or.inl (Nat.le_refl _)))

/-- Observable regression case for a stale load. With unit factors the
second stage must see the one just written into slot 1, even when that
slot was initially zero. -/
theorem previous_write (width : Nat → Nat) :
    execute 0 (fun _ => 0) 1 (fun _ => 1) width 2 3 = 1 := by
  have h := (correct (realizes (base := 0) (m := fun _ => 0) (weight := 1)
    (factor := fun _ => 1) width 2)).1 3 (by decide)
  exact h.trans (by decide +kernel)

end Callers.Hinoki.NovelBasis
