import Kernels.BinaryField.X86.PclLayout
import Kernels.BinaryField.X86.Single

namespace Kernels.BinaryField.X86.Pcl
open Isa Isa.Core Machine

def put (s : State) (nx : W) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg [(.v d 0,lo),(.v d 1,hi)], s.mem, nx⟩

section Steps
variable {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n d : Nat} {es : List Event} {P : State → Prop}

theorem next {t : State} {e : Event}
    (one : Scan.step bmi (u 0) s = some (t,[e]))
    (rest : Scan.Runs bmi t (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (e :: es) P := by
  obtain ⟨v,run,post⟩ := rest
  exact ⟨v, Scan.cons one run, post⟩

theorem vector {lo hi : E} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (vec d lo hi))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : let nx := b + BitVec.ofNat 64 (a+n)
         Scan.Runs bmi (put s nx d (Single.eval s nx lo) (Single.eval s nx hi))
           (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

end Steps

end Kernels.BinaryField.X86.Pcl
