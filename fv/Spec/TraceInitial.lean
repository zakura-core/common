import Spec.BasisTrace

/-! The row that the prover constructs before accumulate_shifted.
The dot product of the sumcheck masks and weights is a parameter here. -/
namespace Spec.TracePacking
open F128 Basis

def rho : Element := 1 <<< traceMask.ctz.toNat

theorem rho_value : rho = 1 <<< 121 := by decide +kernel

theorem rho_trace : absoluteTrace rho = 1 := by
  rw [absolute_eq, rho_value]
  decide +kernel

def initial (seeds : Row) (dot target : Element) : Row := fun i =>
  add (add (add (mul (seeds i) (seeds i)) (seeds i)) (mul (dual i) dot))
    (if target.getLsbD i.val then rho else 0)

end Spec.TracePacking
