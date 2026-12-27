import Spec.Product

/-! Dot product of two slices of the same length in the polynomial basis.
Only indices strictly below the common length contribute. -/
namespace Spec.F128

def dot (a b : Nat → Element) : Nat → Element
  | 0 => 0
  | n + 1 => dot a b n ^^^ mul (a n) (b n)

theorem dot_congr {a b c d : Nat → Element} {n : Nat}
    (ha : ∀ i, i < n → a i = c i) (hb : ∀ i, i < n → b i = d i) :
    dot a b n = dot c d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, dot, ha n (by omega), hb n (by omega),
      ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega))]

end Spec.F128
