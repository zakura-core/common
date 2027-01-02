import Kernels.BinaryField.X86.WideSpec
import Machine.X86.Threshold

namespace Kernels.BinaryField.X86.Wide
open Isa Isa.Core Machine

def lanes {α : Type} (d : Nat) (x y z w zero : α) : List (Loc × α) :=
  [(.v d 0,x),(.v d 1,y),(.v d 2,z),(.v d 3,w),
   (.v d 4,zero),(.v d 5,zero),(.v d 6,zero),(.v d 7,zero)]

def vec (d : Nat) (x y z w : E) := regs (lanes d x y z w (.c 0))
def xorV (d a b : Nat) :=
  let f := fun i => E.xor (.reg (.v a i)) (.reg (.v b i))
  vec d (f 0) (f 1) (f 2) (f 3)
def prod (d a i b j : Nat) :=
  let f := fun o k => E.op2 o (.reg (.v a (k+i))) (.reg (.v b (k+j)))
  vec d (f .clmulLo 0) (f .clmulHi 0) (f .clmulLo 2) (f .clmulHi 2)
def word (s i : Nat) := X86.Vec.pack 8 (fun j => (E.reg (.v s i)).ext (8*j) 8) 0
def high (s i : Nat) := X86.Vec.pack 32 (fun j => (E.reg (.v s i)).ext (32*j) 32) 0
def shift (d : Nat) := vec d Single.zeros (word d 0) Single.zeros (word d 2)

def addr (r a : Loc) (k : W) := E.add (.reg r) (.add (.reg a) (.c k))
def load (d r : Nat) (k : W) : Micro :=
  {acc := some {addr := addr r 7 k, size := 32, load := true},
   sets := lanes d (.m 0) (.m 1) (.m 2) (.m 3) (.c 0)}
def clear (r : Loc) :=
  let v := E.xor ((E.reg r).ext 0 32) ((E.reg r).ext 0 32)
  (r,v.ext 0 32) :: X86.logicFlags 32 v
def add (r : Loc) (k : W) :=
  let v := E.add (.reg r) (.c k)
  (r,v) :: X86.addFlags 64 (.reg r) (.c k) (.c 0) v
def compare (r : Loc) := X86.subFlags 64 (.reg r) (.reg 6) (.c 0) (.sub (.reg r) (.reg 6))
def jump (k : W) : Micro := {next := .jump (.add .next (.c k))}
def orTwo :=
  let v := E.or (.reg 1) (.c 2)
  (1,v) :: X86.logicFlags 64 v
def scale :=
  let v := (E.reg 8).shl 4
  (8,v) :: (Loc.cf,(E.reg 8).ext 60 1) :: X86.zs 64 v

end Kernels.BinaryField.X86.Wide
