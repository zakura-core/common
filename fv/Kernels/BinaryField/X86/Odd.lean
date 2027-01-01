import Kernels.BinaryField.X86.WideSpec
import Machine.X86.Threshold

namespace Kernels.BinaryField.X86.Odd
open Isa Isa.Core Machine Single

def cmp := X86.subFlags 64 (.reg 1) (.reg 6) (.c 0) (.sub (.reg 1) (.reg 6))
def scale :=
  let v := (E.reg 1).shl 4
  (1,v) :: (Loc.cf,(E.reg 1).ext 60 1) :: X86.zs 64 v
def addr (r : Loc) (o : W) := E.add (.reg 1) (.add (.reg r) (.c o))
def fetch (o : W) (size align d hi : Nat) : Micro :=
  { acc := some { addr := addr 7 o, size, align, load := true },
    sets := lanes d (.m 0) (.m hi) (.c 0) }
def output : Micro :=
  { acc := some { addr := addr 2 0, size := 16, align := 16,
                  store := [.reg (.v 0 0), .reg (.v 0 1)] } }
def clear : List (Loc × E) :=
  (List.range 16).flatMap fun r => (List.range 6).map fun l => (Loc.v r (l+2),.c 0)
def ret : Micro :=
  { acc := some { addr := .reg 4, size := 8, load := true },
    sets := [(4,.add (.reg 4) (.c 8))], next := .jump (.m 0) }

def address (s : State) (r : Loc) := s.reg r + s.reg 1

end Kernels.BinaryField.X86.Odd
