import Spec.Product

/-! Pure model of the fixed-size, rolling-weight loop in accumulate_shifted.
All four inputs are ordinary arrays. The caller supplies a dual basis. -/
namespace Spec.TracePacking
open F128

abbrev Index := Fin 128
abbrev Row := Index → Element

structure Rows where
  weights : Row
  values : Row

def update (dual : Row) (slice : Element) (i : Index) (r : Rows) : Rows :=
  let mask := r.weights i
  let contribution := mul (dual i) slice
  ⟨fun j => if j = i then mulByX mask else r.weights j,
   fun j => if mask.getLsbD j.val then add (r.values j) contribution else r.values j⟩

/-- With n lanes left, the first lane still to visit is 128 - n. -/
def lane (n : Nat) : Index := ⟨128-(n+1), by omega⟩

def visit (dual : Row) (slice : Element) : Nat → Rows → Rows
  | 0, r => r
  | n+1, r => visit dual slice n (update dual slice (lane n) r)

def slices (dual input : Row) : Nat → Rows → Rows
  | 0, r => r
  | n+1, r => slices dual input n (visit dual (input (lane n)) 128 r)

def accumulate (values weights dual input : Row) : Row :=
  (slices dual input 128 ⟨weights, values⟩).values

end Spec.TracePacking
