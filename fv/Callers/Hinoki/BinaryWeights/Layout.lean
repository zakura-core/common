import Callers.Hinoki.BinaryWeights.Basic
import Kernels.BinaryField.X86.WideSetup

namespace Callers.Hinoki.BinaryWeights
open Isa Isa.Core Machine

def ptr (r : Loc) (o : W) := E.add (.reg r) (.c o)
def fetched (addr : E) (size : Nat) (sets : List (Loc × E)) (showVal : Bool) : Micro :=
  { acc := some {addr,size,load := true}, sets, leaks := if showVal then [.m 0] else [] }
def load (d r : Loc) (o : W) := fetched (ptr r o) 8 [(d,.m 0)] true
def getByte := fetched (ptr 0 0) 1 [(1,(E.m 0).ext 0 32)] true
def factor (r : Loc) (o : W) := fetched (.add (.reg 0) (ptr 1 o)) 8 [(r,.m 0)] false
def masked :=
  let v := E.and (.reg 7) (.reg 14)
  (7,v) :: X86.logicFlags 64 v
def sub (d r : Loc) :=
  let v := E.sub (.reg d) (.reg r)
  (d,v) :: X86.subFlags 64 (.reg d) (.reg r) (.c 0) v
def cmp (a b : E) := X86.subFlags 64 a b (.c 0) (.sub a b)
def choose := [(13,E.op .mux (.op1 .eqz (.reg .cf)) (.reg 3) (.reg 13))]
def shift := [(0,E.op2 .shr (.reg 0) ((E.reg 1).ext 0 6))]
def scale (r : Loc) :=
  let v := (E.reg r).shl 4
  (r,v) :: (Loc.cf,(E.reg r).ext 60 1) :: X86.zs 64 v
def add (d : Loc) (x : E) :=
  let v := E.add (.reg d) x
  (d,v) :: X86.addFlags 64 (.reg d) x (.c 0) v
def branch (c : E) (d : W) : Micro :=
  { next := .branch c (.add .next (.c d)) }
def above := E.op1 .eqz (.or (.reg .cf) (.reg .zf))
def direct (avx : Bool) (off : W := targetOffset avx) :=
  let d := off - 223
  X86.pushWord .next (.jump (.add .next (.c d)))
def advance : Micro :=
  let v := E.add (.m 0) (.reg 13)
  { acc := some {addr := ptr 15 0, size := 8, load := true, store := [v]},
    sets := X86.addFlags 64 (.m 0) (.reg 13) (.c 0) v }

structure Layout (I : Image) (avx : Bool) (off : W := targetOffset avx) : Prop where
  x : I.a64 = false
  maskPtr : Scan.Decodes I 96 5 (load 0 4 32)
  mask : Scan.Decodes I 101 3 (load 7 0 0)
  row : Scan.Decodes I 104 3 (regs masked)
  rows : Scan.Decodes I 107 3 (regs [(13,.reg 12)])
  rest : Scan.Decodes I 110 3 (regs (sub 13 7))
  compareLen : Scan.Decodes I 113 3 (regs (cmp (.reg 13) (.reg 3)))
  count : Scan.Decodes I 116 4 (regs choose)
  logPtr : Scan.Decodes I 120 5 (load 0 4 24)
  log : Scan.Decodes I 125 3 getByte
  bit : Scan.Decodes I 128 3 (regs [(0,.reg 14)])
  col : Scan.Decodes I 131 3 (regs shift [Loc.cf,Loc.zf,Loc.sf,Loc.of])
  checkCol : Scan.Decodes I 134 4 (fetched (ptr 4 0) 8 (cmp (.reg 0) (.m 0)) false)
  panicCol : Scan.Decodes I 138 6 (branch (.op1 .eqz (.reg .cf)) 0x90)
  copyLen : Scan.Decodes I 144 3 (regs [(6,.reg 13)])
  endRow : Scan.Decodes I 147 3 (regs (add 6 (.reg 7)))
  carryRow : Scan.Decodes I 150 2 (branch (.reg .cf) 0x65)
  cmpRow : Scan.Decodes I 152 3 (regs (cmp (.reg 6) (.reg 12)))
  panicRow : Scan.Decodes I 155 2 (branch above 0x60)
  dst : Scan.Decodes I 157 3 (load 2 15 0)
  copyDst : Scan.Decodes I 160 3 (regs [(6,.reg 2)])
  cap : Scan.Decodes I 163 4 (load 8 5 16)
  endDst : Scan.Decodes I 167 3 (regs (add 6 (.reg 13)))
  carryDst : Scan.Decodes I 170 2 (branch (.reg .cf) 0x61)
  cmpDst : Scan.Decodes I 172 3 (regs (cmp (.reg 6) (.reg 8)))
  panicDst : Scan.Decodes I 175 2 (branch above 0x5c)
  colOffset : Scan.Decodes I 177 4 (regs (scale 0) [Loc.of])
  colPtr : Scan.Decodes I 181 5 (load 1 4 8)
  lower : Scan.Decodes I 186 4 (factor 8 0)
  upper : Scan.Decodes I 190 5 (factor 9 8)
  rowOffset : Scan.Decodes I 195 4 (regs (scale 7) [Loc.of])
  src : Scan.Decodes I 199 5 (fetched (ptr 4 16) 8 (add 7 (.m 0)) false)
  dstOffset : Scan.Decodes I 204 4 (regs (scale 2) [Loc.of])
  out : Scan.Decodes I 208 4 (fetched (ptr 5 8) 8 (add 2 (.m 0)) false)
  len : Scan.Decodes I 212 3 (regs [(6,.reg 13)])
  equal : Scan.Decodes I 215 3 (regs [(1,.reg 13)])
  call : Scan.Decodes I 218 5 (direct avx off)
  update : Scan.Decodes I 223 3 advance
  nextBit : Scan.Decodes I 226 3 (regs (add 14 (.reg 13)))
  nextLen : Scan.Decodes I 229 3 (regs (sub 3 13))
  repeatLoop : Scan.Decodes I 232 6 (SliceGuard.jne 0xffffffffffffff72)

end Callers.Hinoki.BinaryWeights
