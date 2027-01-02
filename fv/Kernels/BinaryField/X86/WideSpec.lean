import Kernels.BinaryField.X86.PclLoop

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine

def done (n : Nat) := n/2*2

def Protected (r : Loc) := r ∈ [2,3,4,5,6,7,12,13,14,15,Loc.mxcsr]
instance (r : Loc) : Decidable (Protected r) := by unfold Protected; infer_instance

end Kernels.BinaryField.X86.Wide
