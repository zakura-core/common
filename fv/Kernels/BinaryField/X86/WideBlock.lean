import Kernels.BinaryField.X86.WideMemory

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine Pcl

def Fixed (s t : State) := ∀ r : Loc, Protected r → t.reg r = s.reg r

structure Input (s : State) (i : Nat) (t : State) (d : Nat) : Prop where
  lo : half t d 0 = Single.loadElement s.mem (ptr (s.reg 7) i)
  hi : half t d 2 = Single.loadElement s.mem (ptr (s.reg 7) (i+1))

end Kernels.BinaryField.X86.Wide
