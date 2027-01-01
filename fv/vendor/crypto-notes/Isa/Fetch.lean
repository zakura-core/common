import Isa.X86.Decode
import Isa.A64.Decode
import Isa.Abi
/-!
# A machine that fetches its instructions from its own memory
-/
namespace Isa
open Core

/-- The code that a memory holds. -/
def X86.fetch (m : Mem) : Env := ⟨fun a => (X86.decode (m.bytes a 15)).map fun x => (x.1, a + BitVec.ofNat 64 x.2), fun _ => 0⟩

def A64.fetch (m : Mem) : Env :=
  ⟨fun a => if a.toNat % 4 = 0 then (A64.decode (m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a)).map (·, a + 4) else none, fun _ => 0⟩

/-- One step on the code in the memory of the state, watched by the observer o. -/
def stepM (fetch : Mem → Env) (o : Observer) (u : Loc → W) (s : State) : Option (State × Event) := step ((fetch s.mem).seenBy o) u s

def runM (fetch : Mem → Env) (o : Observer) : Nat → (Nat → Loc → W) → State → Option (State × List Event)
  | 0, _, s => some (s, [])
  | n + 1, u, s =>
    match stepM fetch o (u 0) s with
    | none => none
    | some (s', e) =>
      match runM fetch o n (fun t => u (t + 1)) s' with
      | none => none
      | some (s'', es) => some (s'', e :: es)

end Isa
