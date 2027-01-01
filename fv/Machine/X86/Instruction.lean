import Isa.X86.Decode
import Isa.Run

namespace Machine.X86
open Isa Isa.Core

/-- Decode and execute one instruction from an explicit byte stream.
The caller supplies the bytes starting at RIP. Data reads use state memory. -/
def stepBytes (code : List Byte) (s : State) (u : Loc → W) : Option (State × Event) := do
  let (ins, n) ← Isa.X86.decode code
  let μ ← sem ins
  μ.step (fun _ => 0) (s.rip + BitVec.ofNat 64 n) u s

end Machine.X86
