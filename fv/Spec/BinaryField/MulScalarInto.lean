import Spec.BinaryField.Product

/-! A flat address space in field elements. The two ranges use the
same memory, so a later call can read an earlier destination. -/
namespace Spec.F128

abbrev Buffer := Nat → Element

def scaled (src : Buffer) (scalar : Element) : Buffer :=
  fun i => mul (src i) scalar

def Separate (src dst n : Nat) : Prop := src + n ≤ dst ∨ dst + n ≤ src

structure MulScalarInto (src dst n : Nat) (scalar : Element) (m out : Buffer) : Prop where
  result : ∀ i, i < n → out (dst+i) = mul (m (src+i)) scalar
  unchanged : ∀ p, p < dst ∨ dst+n ≤ p → out p = m p

theorem MulScalarInto.unique {src dst n : Nat} {a : Element} {m x y : Buffer}
    (h : MulScalarInto src dst n a m x) (k : MulScalarInto src dst n a m y) : x = y := by
  funext p
  by_cases hp : p < dst ∨ dst+n ≤ p
  · exact (h.unchanged p hp).trans (k.unchanged p hp).symm
  · have eq : dst+(p-dst) = p := by omega
    exact (by simpa only [eq] using
      (h.result (p-dst) (by omega)).trans (k.result (p-dst) (by omega)).symm)

end Spec.F128
