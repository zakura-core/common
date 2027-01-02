import Machine.X86.SliceGuard
import Kernels.BinaryField.X86.SingleLayout

/-! Legacy SSE writes two lanes, leaving all higher lanes unchanged. -/
namespace Kernels.BinaryField.X86.Pcl
open Isa Isa.Core Machine

def vec (d : Nat) (lo hi : E) := regs [(.v d 0,lo),(.v d 1,hi)]
def copy (d s : Nat) := vec d (.reg (.v s 0)) (.reg (.v s 1))
def mix (d s : Nat) :=
  let lane := fun i => E.xor (.reg (.v d i)) (.reg (.v s i))
  vec d (lane 0) (lane 1)

def product (d i s j : Nat) :=
  let op := fun o => E.op2 o (.reg (.v d i)) (.reg (.v s j))
  vec d (op .clmulLo) (op .clmulHi)

def scale :=
  let v := (E.reg 6).shl 4
  (6,v) :: (Loc.cf,(E.reg 6).ext 60 1) :: X86.zs 64 v
def clear :=
  let v := E.xor ((E.reg 0).ext 0 32) ((E.reg 0).ext 0 32)
  (0,v.ext 0 32) :: X86.logicFlags 32 v
def addr (r : Loc) := E.add (.reg 0) (.add (.reg r) (.c 0))
def load : Micro :=
  { acc := some { addr := addr 7, size := 16, align := 16, load := true },
    sets := [(.v 3 0,.m 0),(.v 3 1,.m 1)] }

def advance :=
  let v := E.add (.reg 0) (.c 16)
  (0,v) :: X86.addFlags 64 (.reg 0) (.c 16) (.c 0) v
def compareEnd := X86.subFlags 64 (.reg 6) (.reg 0) (.c 0) (.sub (.reg 6) (.reg 0))

end Kernels.BinaryField.X86.Pcl
