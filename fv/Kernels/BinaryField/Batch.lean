import Spec.BinaryField.MulScalarInto

/-! A batch takes a snapshot of its inputs before writing. Batches run
in increasing order and share a buffer. Their widths can be chosen
independently, including for the tail. -/
namespace Kernels.BinaryField
open Spec.F128

def batch (src dst n : Nat) (a : Element) (m : Buffer) : Buffer :=
  fun p => if dst ≤ p ∧ p < dst+n then mul (m (src+(p-dst))) a else m p

theorem batch_correct (src dst n : Nat) (a : Element) (m : Buffer) :
    MulScalarInto src dst n a m (batch src dst n a m) := by
  constructor
  · intro i hi
    rw [batch,ite_eq_left (by omega),show dst+i-dst = i by omega]
  · intro p hp
    rw [batch,ite_eq_right (by omega)]

def run (src dst : Nat) (a : Element) (m : Buffer) : List Nat → Buffer
  | [] => m
  | k :: rest => run (src+k) (dst+k) a (batch src dst k a m) rest

theorem run_correct (widths : List Nat) (src dst : Nat) (a : Element) (m : Buffer)
    (sep : Separate src dst widths.sum) :
    MulScalarInto src dst widths.sum a m (run src dst a m widths) := by
  induction widths generalizing src dst m with
  | nil =>
    constructor
    · simp
    · intros; rfl
  | cons k ks ih =>
    rw [List.sum_cons,run]
    rw [Separate,List.sum_cons] at sep
    have h := batch_correct src dst k a m
    have t := ih (src+k) (dst+k) (batch src dst k a m) (by unfold Separate; omega)
    constructor
    · intro i hi
      by_cases small : i < k
      · exact (t.unchanged (dst+i) (by omega)).trans (h.result i small)
      · have r := t.result (i-k) (by omega)
        rw [show dst+k+(i-k) = dst+i by omega,show src+k+(i-k) = src+i by omega,
            h.unchanged (src+i) (by omega)] at r
        exact r
    · intro p hp
      exact (t.unchanged p (by omega)).trans (h.unchanged p (by omega))

def schedule (n w : Nat) := List.replicate (n / w) w ++ [n % w]

theorem schedule_correct (src dst n w : Nat) (a : Element) (m : Buffer)
    (sep : Separate src dst n) :
    MulScalarInto src dst n a m (run src dst a m (schedule n w)) := by
  have total : (schedule n w).sum = n := by
    simp [schedule, Nat.mul_comm, Nat.add_comm,
      Nat.mod_add_div]
  have result := run_correct (schedule n w) src dst a m (by rw [total]; exact sep)
  rw [total] at result
  exact result

end Kernels.BinaryField
