import Callers.Hinoki.NovelBasis.Stack
import Callers.Hinoki.NovelBasis.End
import Kernels.BinaryField.X86.MulScalarInto

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

def limit (avx : Bool) : Loc := if avx then 5 else 13
def high (avx : Bool) : Loc := if avx then 12 else 5
def index (avx : Bool) : Loc := if avx then 13 else 12
def exitAt (avx : Bool) : Nat := if avx then 455 else 496
def jz (avx : Bool) : W := if avx then 399 else 440
def ptr (r : Loc) (off : W) := E.add (.reg r) (.c off)
def get (r d : Loc) (o : W) : Micro :=
  {acc := some {addr := ptr r o,size := 8,load := true},sets := [(d,.m 0)],leaks := [.m 0]}
def set (r d : Loc) (o : W) : Micro :=
  {acc := some {addr := ptr r o,size := 8,store := [.reg d]}}
def sizeTest : Micro :=
  {acc := some {addr := ptr 4 136,size := 8,load := true},
   sets := X86.subFlags 64 (.m 0) (.c 0) (.c 0) (.sub (.m 0) (.c 0))}
def clear (r : Loc) :=
  let x := (E.reg r).ext 0 32
  let v := E.xor x x
  (r,v.ext 0 32) :: X86.logicFlags 32 v
def spill (r : Nat) : Micro :=
  {acc := some {addr := ptr 4 16,size := 16,align := 16,store := [.reg (.v r 0),.reg (.v r 1)]}}

structure Layout (I : Image) (avx : Bool) : Prop where
  stack : Stack.Layout I
  exit : End.Layout I (exitAt avx)
  len : Scan.Decodes I 14 9 sizeTest
  je : Scan.Decodes I 23 6 (MulScalarInto.jz (if avx then 533 else 572))
  save : Scan.Decodes I 29 3 (regs [(limit avx,.reg 6)])
  dest : Scan.Decodes I 32 8 (get 4 0 128)
  lo : Scan.Decodes I 40 3 (set 0 8 0)
  hi : Scan.Decodes I 43 4 (set 0 9 8)
  test : Scan.Decodes I 47 3 (regs MulScalarInto.test)
  zero : Scan.Decodes I 50 6 (MulScalarInto.jz (jz avx))
  point : Scan.Decodes I 56 3 (regs [(high avx,.reg 1)])
  ilen : Scan.Decodes I 59 4 (get 7 0 24)
  first : Scan.Decodes I 63 (if avx then 5 else 4) (set 4 0 (if avx then 8 else 0))
  inv : Scan.Decodes I (if avx then 68 else 67) 4 (get 7 (if avx then 3 else 0) 16)
  mid : Scan.Decodes I (if avx then 72 else 71) (if avx then 3 else 5)
    (if avx then get 7 14 0 else set 4 0 8)
  third : Scan.Decodes I (if avx then 75 else 76) (if avx then 4 else 3) (if avx then get 7 0 8 else get 7 14 0)
  last : Scan.Decodes I 79 4 (if avx then set 4 0 0 else get 7 3 8)
  init : Scan.Decodes I 83 3 (regs (clear (index avx)))
  imm : Scan.Decodes I 86 5 Single.constant
  residue : Scan.Decodes I 91 5 (if avx then Single.vec 5 (.reg 0) (.c 0)
    else regs [(.v 4 0,.reg 0),(.v 4 1,.c 0)])
  offset : Scan.Decodes I 96 3 (regs (clear 15))
  store : Scan.Decodes I 99 6 (spill (if avx then 5 else 4))
  nop : Scan.Decodes I 105 7 (regs [])

end Callers.Hinoki.NovelBasis.Start
