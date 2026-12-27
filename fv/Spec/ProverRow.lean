import Spec.TraceInitial

/-! Fixed-width prover row. Its mask is the already evaluated field element.
The caller supplies exactly 128 seeds, lane weights and slices. -/
namespace Spec.TracePacking

structure Inputs where
  seeds : Row
  mask : F128.Element
  target : F128.Element
  weights : Row
  slices : Row

def proverRow (x : Inputs) : Row :=
  accumulate (initial x.seeds x.mask x.target) x.weights Basis.dual x.slices

end Spec.TracePacking
