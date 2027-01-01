import Kernels.BinaryField.X86.PclLoop
import Kernels.BinaryField.ShiftedScalar

/-! The PCLMUL-only wrapper precomputes the shifted scalar once, then
uses five carry-less products per element. Offsets are relative to entry. -/
namespace Kernels.BinaryField.X86.ShiftedPcl
open Isa Isa.Core Machine
open Pcl (vec copy mix product scale clear addr load advance compareEnd)

def constant := [(0,(E.c 0x87).ext 0 32)]

def store : Micro :=
  { acc := some { addr := addr 2, size := 16, align := 16,
                  store := [.reg (.v 3 0), .reg (.v 3 1)] } }

structure Layout (I : Image) : Prop where
  x : I.a64 = false
  scalarLo : Scan.Decodes I 32 5 (vec 0 (.reg 8) (.c 0))
  scalarHi : Scan.Decodes I 37 5 (vec 3 (.reg 9) (.c 0))
  save : Scan.Decodes I 42 4 (copy 1 0)
  unpack : Scan.Decodes I 46 4 (vec 1 (.reg (.v 1 0)) (.reg (.v 3 0)))
  imm : Scan.Decodes I 50 5 (regs constant)
  residue : Scan.Decodes I 55 5 (vec 2 (.reg 0) (.c 0))
  duplicateScalar : Scan.Decodes I 60 4 (copy 4 1)
  fold : Scan.Decodes I 64 6 (product 4 1 2 0)
  shiftScalar : Scan.Decodes I 70 5 (vec 1 Single.zeros (Single.shifted 1))
  scalarMix : Scan.Decodes I 75 4 (mix 1 4)
  packLo : Scan.Decodes I 79 4 (vec 0 (.reg (.v 0 0)) (.reg (.v 4 0)))
  packHi : Scan.Decodes I 83 4 (vec 1 (.reg (.v 3 0)) (.reg (.v 1 1)))
  limit : Scan.Decodes I 87 4 (regs scale [Loc.of])
  reset : Scan.Decodes I 91 2 (regs clear)
  nop : Scan.Decodes I 93 3 (regs [])
  input : Scan.Decodes I 96 5 load
  duplicate : Scan.Decodes I 101 4 (copy 4 3)
  low : Scan.Decodes I 105 6 (product 4 0 0 0)
  saveHigh : Scan.Decodes I 111 4 (copy 5 3)
  shiftedLo : Scan.Decodes I 115 6 (product 5 1 0 1)
  addLow : Scan.Decodes I 121 4 (mix 5 4)
  dup : Scan.Decodes I 125 4 (copy 4 3)
  high : Scan.Decodes I 129 6 (product 4 0 1 0)
  shiftedHi : Scan.Decodes I 135 6 (product 3 1 1 1)
  addHigh : Scan.Decodes I 141 4 (mix 3 4)
  prep : Scan.Decodes I 145 4 (copy 4 3)
  reduceHi : Scan.Decodes I 149 6 (product 4 1 2 0)
  shift : Scan.Decodes I 155 5 (vec 3 Single.zeros (Single.shifted 3))
  addShift : Scan.Decodes I 160 4 (mix 3 5)
  addSecond : Scan.Decodes I 164 4 (mix 3 4)
  output : Scan.Decodes I 168 5 store
  inc : Scan.Decodes I 173 4 (regs advance)
  cmp : Scan.Decodes I 177 3 (regs compareEnd)
  jne : Scan.Decodes I 180 2 (SliceGuard.jne 0xffffffffffffffaa)

end Kernels.BinaryField.X86.ShiftedPcl
