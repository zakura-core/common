import Callers.Hinoki.NovelBasis.Expansion

/-! A single output coordinate. Compute a factor at each level and
multiply by that factor exactly when the corresponding index bit is set.
The order is increasing bit number, starting with the supplied weight. -/
namespace Callers.Hinoki.NovelBasis
open Spec.F128

def iterate (point : Element) (norm : Nat → Element) : Nat → Element
  | 0 => point
  | i+1 => let x := iterate point norm i; mul x (x ^^^ norm i)

def selected (w : Element) (f : Nat → Element) (j : Nat) : Nat → Element
  | 0 => w
  | i+1 =>
    let acc := selected w f j i
    if j.testBit i then mul acc (f i) else acc

def evaluate (w point : Element) (norm inv : Nat → Element) (log j : Nat) :=
  selected w (fun i => mul (iterate point norm i) (inv i)) j log

theorem selected_congr {w : Element} {f g : Nat → Element} {j k n : Nat}
    (factors : ∀ i, i < n → f i = g i)
    (bits : ∀ i, i < n → j.testBit i = k.testBit i) :
    selected w f j n = selected w g k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selected,selected,ih (fun i h => factors i (by omega)) (fun i h => bits i (by omega)),
      factors n (by omega),bits n (by omega)]

theorem value_selected (w : Element) (f : Nat → Element) {n j : Nat} (bound : j < 2^n) :
    value w f n j = selected w f j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [value,selected]
    by_cases lo : j < 2^n
    · rw [ite_eq_left lo, Nat.testBit_lt_two_pow lo,ih lo]
      rfl
    · rw [Nat.pow_succ] at bound
      have rem : j-2^n < 2^n := by omega
      have top : j.testBit n = true := by
        rw [show j = 2^n + (j-2^n) by omega,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow rem]
        rfl
      rw [ite_eq_right lo,ih rem,top]
      simp only [↓reduceIte]
      congr 1
      apply selected_congr (fun _ _ => rfl)
      intro i hi
      have mod : j % 2^n = j - 2^n := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt rem]
      rw [← mod,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

end Callers.Hinoki.NovelBasis
