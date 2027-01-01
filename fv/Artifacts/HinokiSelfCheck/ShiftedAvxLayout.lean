import Artifacts.HinokiSelfCheck.ShiftedEntry
import Kernels.BinaryField.X86.WideSetup
import Kernels.BinaryField.ShiftedScalar

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Wide (vec prod xorV addr load word lanes clear jump add compare orTwo scale)
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

inductive Block where | left | right | pair

def Block.start : Block → Nat | .left => 251 | .right => 308 | .pair => 422
def Block.data : Block → Nat | .right => 4 | _ => 3
def Block.lo : Block → Nat | .left => 5 | .right => 3 | .pair => 4
def Block.hi : Block → Nat | .left => 6 | _ => 5

structure Arithmetic (I : Image) (p : Block) : Prop where
  low : Scan.Decodes I p.start 6 (prod p.lo p.data 0 1 0)
  high : Scan.Decodes I (p.start+6) 6 (prod p.hi p.data 1 1 1)
  mix : Scan.Decodes I (p.start+12) 4 (xorV p.lo p.hi p.lo)
  low2 : Scan.Decodes I (p.start+16) 6 (prod p.hi p.data 0 0 0)
  high2 : Scan.Decodes I (p.start+22) 6 (prod p.data p.data 1 0 1)
  mix2 : Scan.Decodes I (p.start+28) 4 (xorV p.data p.data p.hi)
  fold : Scan.Decodes I (p.start+32) 6 (prod p.hi p.data 1 2 0)
  shifted : Scan.Decodes I (p.start+38) 5 (Wide.shift p.data)
  addShift : Scan.Decodes I (p.start+43) 4 (xorV 3 p.lo p.data)
  finish : Scan.Decodes I (p.start+47) 4 (xorV 3 3 p.hi)

def store (r : Nat) (k : W) : Micro :=
  {acc := some {addr := addr r 2 k, size := 32,
                  store := [.reg (.v 3 0),.reg (.v 3 1),.reg (.v 3 2),.reg (.v 3 3)]}}
def broadcast : Micro :=
  {acc := some {addr := .add .next (.c (ShiftedImages.residue - (ShiftedImages.avx2PC + 58))), size := 8, load := true},
   sets := lanes 2 (.m 0) (.m 0) (.m 0) (.m 0) (.c 0)}

structure Layout (I : Image) : Prop where
  x : I.a64 = false
  lo : Scan.Decodes I 29 5 (vec 0 (.reg 8) (.c 0) (.c 0) (.c 0))
  hi : Scan.Decodes I 34 5 (vec 1 (.reg 9) (.c 0) (.c 0) (.c 0))
  unpack : Scan.Decodes I 39 4 (vec 0 (.reg (.v 0 0)) (.reg (.v 1 0)) (.c 0) (.c 0))
  insert : Scan.Decodes I 43 6 (vec 0 (.reg (.v 0 0)) (.reg (.v 0 1))
    (.reg (.v 0 0)) (.reg (.v 0 1)))
  residue : Scan.Decodes I 49 9 broadcast
  cross : Scan.Decodes I 58 6 (prod 1 0 1 2 0)
  leftShift : Scan.Decodes I 64 5 (vec 3 Single.zeros (word 0 0) Single.zeros (word 0 2))
  combine : Scan.Decodes I 69 4 (xorV 3 1 3)
  pack0 : Scan.Decodes I 73 4 (vec 1 (.reg (.v 0 0)) (.reg (.v 3 0))
    (.reg (.v 0 2)) (.reg (.v 3 2)))
  pack1 : Scan.Decodes I 77 4 (vec 0 (.reg (.v 0 1)) (.reg (.v 3 1))
    (.reg (.v 0 3)) (.reg (.v 3 3)))
  cmp4 : Scan.Decodes I 81 4 (regs (Threshold.cmp 6 4))
  jae : Scan.Decodes I 85 6 (Threshold.jump false 129)
  zero : Scan.Decodes I 91 2 (regs (clear 0))
  skip4 : Scan.Decodes I 93 5 (jump 290)
  offset : Scan.Decodes I 220 5 (regs [(1,(E.c 32).ext 0 32)])
  index : Scan.Decodes I 225 3 (regs (clear 8))
  nop : Scan.Decodes I 228 12 (regs [])
  loadLeft : Scan.Decodes I 240 6 (load 3 1 0xffffffffffffffe0)
  loadRight : Scan.Decodes I 246 5 (load 4 1 0)
  left : Arithmetic I .left
  storeLeft : Scan.Decodes I 302 6 (store 1 0xffffffffffffffe0)
  right : Arithmetic I .right
  storeRight : Scan.Decodes I 359 5 (store 1 0)
  plus4 : Scan.Decodes I 364 4 (regs [(0,.add (.reg 8) (.c 4))])
  plus64 : Scan.Decodes I 368 4 (regs (add 1 64))
  plus8 : Scan.Decodes I 372 4 (regs (add 8 8))
  compare4 : Scan.Decodes I 376 3 (regs (compare 8))
  move4 : Scan.Decodes I 379 3 (regs [(8,.reg 0)])
  back4 : Scan.Decodes I 382 6 (Threshold.jump true 0xffffffffffffff6c)
  copy : Scan.Decodes I 388 3 (regs [(1,.reg 0)])
  or : Scan.Decodes I 391 4 (regs orTwo)
  cmp2 : Scan.Decodes I 395 3 (regs (compare 1))
  jbe : Scan.Decodes I 398 2 (Threshold.jump true 5)
  restore : Scan.Decodes I 400 3 (regs [(1,.reg 0)])
  skip2 : Scan.Decodes I 403 2 (jump 94)
  copy2 : Scan.Decodes I 405 3 (regs [(8,.reg 0)])
  offset2 : Scan.Decodes I 408 4 (regs scale [Loc.of])
  nop2 : Scan.Decodes I 412 4 (regs [])
  loadPair : Scan.Decodes I 416 6 (load 3 8 0)
  pair : Arithmetic I .pair
  storePair : Scan.Decodes I 473 6 (store 8 0)
  plus2 : Scan.Decodes I 479 4 (regs [(1,.add (.reg 0) (.c 2))])
  plus32 : Scan.Decodes I 483 4 (regs (add 8 32))
  four : Scan.Decodes I 487 4 (regs (add 0 4))
  compare2 : Scan.Decodes I 491 3 (regs (compare 0))
  move2 : Scan.Decodes I 494 3 (regs [(0,.reg 1)])
  back2 : Scan.Decodes I 497 2 (Threshold.jump true 0xffffffffffffffad)

theorem layout : Layout avx2 := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedAvx
