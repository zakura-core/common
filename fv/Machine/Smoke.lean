import Hinoki.Bytes
import Isa.Sym.Sound

namespace Machine.Smoke
open Isa Isa.Core Isa.Sym

/-- Symbolically execute the two instructions forming the high output limb.
The third instruction supplies the continuation label. -/
def checkHigh : Option (Contract × Fn) := do
  let ins ← [0, 3, 8].mapM fun offset => (X86.decode (Hinoki.code.drop offset)).map Prod.fst
  let job : Job :=
    { entry := 0, regions := [], aligns := [], nArg := 2, pub := [],
      pre := [(.reg 6, .inp 0), (.reg 7, .inp 1)], outs := [.reg 9],
      steps := 2, uses := [] }
  check ⟨ins, [], []⟩ job

set_option maxHeartbeats 2000000 in
theorem accepted : checkHigh.isSome = true := by decide +kernel

end Machine.Smoke
