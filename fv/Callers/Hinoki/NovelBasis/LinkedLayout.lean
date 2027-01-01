import Callers.Hinoki.NovelBasis.LinkedMemory
import Kernels.BinaryField.X86.WideSetup

namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine

def idx (avx : Bool) : Loc := if avx then 13 else 12
def second (avx : Bool) : Nat := if avx then 137 else 136
def argsAt (avx : Bool) : Nat := if avx then 291 else 309
def loadStack (d : W) (sets : List (Loc × E)) : Micro :=
  {acc := some {addr := .add (.reg 4) (.c d),size := 8,load := true},sets}
def moveIndex (a : Bool) := [(1,((E.reg (idx a)).ext 0 32).ext 0 32)]
def mask :=
  let v := E.and ((E.reg 1).ext 0 32) (.c 63)
  (1,v.ext 0 32) :: X86.logicFlags 32 v
def byCL (d : Loc) := [(d,E.op2 .shl (.reg d) ((E.reg 1).ext 0 6))]
def cmp (x y : E) := X86.subFlags 64 x y (.c 0) (.sub x y)
def je (d : W) : Micro := {next := .branch (.reg .zf) (.add .next (.c d))}
def ja (d : W) : Micro :=
  {next := .branch (.op1 .eqz (.or (.reg .cf) (.reg .zf))) (.add .next (.c d))}
def scale :=
  let v := (E.reg 2).shl 4
  (2,v) :: (Loc.cf,(E.reg 2).ext 60 1) :: X86.zs 64 v
def addDst :=
  let v := E.add (.reg 2) (.reg 7)
  (2,v) :: X86.addFlags 64 (.reg 2) (.reg 7) (.c 0) v
def halfLen :=
  let v := E.sub (.reg 0) (.reg 6)
  (0,v) :: X86.subFlags 64 (.reg 0) (.reg 6) (.c 0) v
def direct (disp : W) := X86.pushWord .next (.jump (.add .next (.c disp)))
def inc :=
  let v := E.add (.reg 12) (.c 1)
  (12,v) :: (Loc.of,.op (.ovfAdd 64) (.reg 12) (.c 1) (.c 0)) :: X86.zs 64 v
def advance :=
  let v := E.add (.reg 15) (.c 16)
  (15,v) :: X86.addFlags 64 (.reg 15) (.c 16) (.c 0) v

structure Guard (I : Image) (a : Bool) : Prop where
  x : I.a64 = false
  copy : Scan.Decodes I 112 3 (regs (moveIndex a))
  and : Scan.Decodes I 115 3 (regs mask)
  one : Scan.Decodes I 118 5 (regs [(6,(E.c 1).ext 0 32)])
  shl : Scan.Decodes I 123 3 (regs (byCL 6) [Loc.cf,Loc.zf,Loc.sf,Loc.of])
  inv : Scan.Decodes I 126 (if a then 5 else 4)
    (loadStack (if a then 8 else 0) (cmp (.m 0) (.reg (idx a))))
  panicInv : Scan.Decodes I (126+(if a then 5 else 4)) 6 (je (if a then 0x180 else 0x1aa))
  two : Scan.Decodes I (second a) 5 (regs [(0,(E.c 2).ext 0 32)])
  shl2 : Scan.Decodes I (second a+5) 3 (regs (byCL 0) [Loc.cf,Loc.zf,Loc.sf,Loc.of])
  len : Scan.Decodes I (second a+8) 8 (loadStack 136 (cmp (.reg 0) (.m 0)))
  panicLen : Scan.Decodes I (second a+16) 6 (ja (if a then 0x137 else 0x161))
  overflow : Scan.Decodes I (second a+22) 4 (regs (cmp (.reg (idx a)) (.c 63)))
  panicOverflow : Scan.Decodes I (second a+26) 6 (je (if a then 0x147 else 0x171))

/-- The target is relative to the caller entry. The default keeps the original linked image. -/
def targetOffset (a : Bool) : W := if a then 0xffffffffffdb3bd0 else 0x78f60

structure Args (I : Image) (a : Bool) (off : W := targetOffset a) : Prop where
  x : I.a64 = false
  copy : Scan.Decodes I (argsAt a) 3 (regs [(2,.reg 6)])
  shl : Scan.Decodes I (argsAt a+3) 4 (regs scale [Loc.of])
  out : Scan.Decodes I (argsAt a+7) 8 ({loadStack 128 [(7,.m 0)] with leaks := [.m 0]})
  dst : Scan.Decodes I (argsAt a+15) 3 (regs addDst)
  sub : Scan.Decodes I (argsAt a+18) 3 (regs halfLen)
  len : Scan.Decodes I (argsAt a+21) 3 (regs [(1,.reg 0)])
  call : Scan.Decodes I (argsAt a+24) 5 (direct (off - BitVec.ofNat 64 (argsAt a+24+5)))

structure AvxTail (I : Image) : Prop where
  x : I.a64 = false
  norm : Scan.Decodes I 320 4 (loadStack 0 (cmp (.m 0) (.reg 13)))
  panicNorm : Scan.Decodes I 324 6 (je 0xd4)
  advance : Scan.Decodes I 442 4 (regs Linked.advance)
  stop : Scan.Decodes I 446 3 (regs (cmp (.reg 5) (.reg 13)))
  back : Scan.Decodes I 449 6 (SliceGuard.jne 0xfffffffffffffea9)

structure PclTail (I : Image) : Prop where
  x : I.a64 = false
  norm : Scan.Decodes I 338 3 (regs (cmp (.reg 3) (.reg 12)))
  panicNorm : Scan.Decodes I 341 6 (je 0xeb)
  increment : Scan.Decodes I 347 3 (regs inc)
  advance : Scan.Decodes I 479 4 (regs Linked.advance)
  stop : Scan.Decodes I 483 3 (regs (cmp (.reg 13) (.reg 12)))
  copy : Scan.Decodes I 486 4 (regs [(.v 4 0,.reg (.v 2 0)),(.v 4 1,.reg (.v 2 1))])
  back : Scan.Decodes I 490 6 (SliceGuard.jne 0xfffffffffffffe80)

end Callers.Hinoki.NovelBasis.Linked
