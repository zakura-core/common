import Kernels.BinaryField.X86.WideLayout

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine Spec.F128

def put (s : State) (nx : W) (d : Nat) (x y z w : W) : State :=
  ⟨setAll s.reg (lanes d x y z w 0),s.mem,nx⟩

theorem vector {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n d : Nat} {es : List Event} {P : State → Prop} {x y z w : E}
    (arch : I.a64 = false) (inst : Scan.Decodes I a n (vec d x y z w))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : let nx := b + BitVec.ofNat 64 (a+n)
         let f := Single.eval s nx
         Scan.Runs bmi (put s nx d (f x) (f y) (f z) (f w)) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine Pcl.next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi arch inst hm pc rfl

theorem word_eq (s : State) (nx : W) (d i : Nat) :
    Single.eval s nx (word d i) = s.reg (.v d i) :=
  Single.shift_eq {s with reg := fun _ => s.reg (.v d i)} nx 0

def half (s : State) (d i : Nat) : Element := s.reg (.v d (i+1)) ++ s.reg (.v d i)

end Kernels.BinaryField.X86.Wide
