import Isa.Sym.Sound
/-!
# An example: a form that the model does not list

`Mn.micro` lets another package add a form without changing, and so without rebuilding, this one.  Here vpopcntq on 128 bits
is given by its micro-operation, and the executor's check of a segment with it is evaluated by the kernel.
-/
namespace Isa.Example
open Core X86 Sym

def vpopcntq (d a : Nat) : Instr := { mn := .micro { sets := Vec.setLanes d 2 fun l => .op1 .popcnt (.reg (Loc.v a l)) } }

def prog : Program := ⟨[vpopcntq 0 1, { mn := .s .nop }], [], []⟩

def job : Job :=
  { entry := 0, regions := [], aligns := [], pre := [(.reg (Loc.v 1 0), .inp 0), (.reg (Loc.v 1 1), .inp 1)], pub := [],
    outs := [.reg (Loc.v 0 0), .reg (Loc.v 0 1)], nArg := 2, steps := 1, uses := [] }

theorem accepted : ((check prog job).map (·.2.body)) = some [.op .popcnt (.n 0) (.c 0) (.c 0), .op .popcnt (.n 1) (.c 0) (.c 0)] := by decide +kernel

end Isa.Example
