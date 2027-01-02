import Callers.Hinoki.NovelBasis.Start
import Callers.Hinoki.NovelBasis.StackRestore

/-! Six pushes, a 40-byte frame, and an early exit if the requested
length is zero. The saved-register block is at the same offsets relative
to the incoming stack pointer as in the NovelBasis caller. -/
namespace Callers.Hinoki.BinaryWeights.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis

def test := X86.logicFlags 64 (.and (.reg 2) (.reg 2))
def release :=
  let v := E.add (.reg 4) (.c 40)
  (4,v) :: X86.addFlags 64 (.reg 4) (.c 40) (.c 0) v

structure Layout (I : Image) : Prop where
  x : I.a64 = false
  bp : Scan.Decodes I 0 1 (X86.pushWord (.reg 5) .fall)
  p15 : Scan.Decodes I 1 2 (X86.pushWord (.reg 15) .fall)
  p14 : Scan.Decodes I 3 2 (X86.pushWord (.reg 14) .fall)
  p13 : Scan.Decodes I 5 2 (X86.pushWord (.reg 13) .fall)
  p12 : Scan.Decodes I 7 2 (X86.pushWord (.reg 12) .fall)
  bx : Scan.Decodes I 9 1 (X86.pushWord (.reg 3) .fall)
  sub : Scan.Decodes I 10 4 (regs (SliceGuard.reserve 40))
  check : Scan.Decodes I 14 3 (regs test)
  zero : Scan.Decodes I 17 6 (MulScalarInto.jz 215)
  len : Scan.Decodes I 23 3 (regs [(3,.reg 2)])
  bit : Scan.Decodes I 26 3 (regs [(14,.reg 6)])
  mask : Scan.Decodes I 29 3 (Start.get 7 0 0)
  putMask : Scan.Decodes I 32 5 (Start.set 4 0 32)
  rows : Scan.Decodes I 37 4 (Start.get 7 0 8)
  putRows : Scan.Decodes I 41 5 (Start.set 4 0 16)
  nrows : Scan.Decodes I 46 4 (Start.get 7 12 16)
  shift : Scan.Decodes I 50 4 (Start.get 7 0 40)
  putShift : Scan.Decodes I 54 5 (Start.set 4 0 24)
  ncols : Scan.Decodes I 59 4 (Start.get 7 0 32)
  putNcols : Scan.Decodes I 63 4 (Start.set 4 0 0)
  cols : Scan.Decodes I 67 4 (Start.get 7 0 24)
  putCols : Scan.Decodes I 71 5 (Start.set 4 0 8)
  vec : Scan.Decodes I 76 4 (Start.get 7 5 48)
  dst : Scan.Decodes I 80 4 (Start.get 7 15 56)
  nop : Scan.Decodes I 84 12 (regs [])
  free : Scan.Decodes I 238 4 (regs release)
  pop3 : Scan.Decodes I 242 1 (End.pop 3)
  pop12 : Scan.Decodes I 243 2 (End.pop 12)
  pop13 : Scan.Decodes I 245 2 (End.pop 13)
  pop14 : Scan.Decodes I 247 2 (End.pop 14)
  pop15 : Scan.Decodes I 249 2 (End.pop 15)
  pop5 : Scan.Decodes I 251 1 (End.pop 5)
  ret : Scan.Decodes I 252 1 Odd.ret

structure Room (I : Image) (b sp : W) : Prop where
  code : b.toNat + I.bytes.length ≤ 2^64
  low : 32 ≤ sp.toNat
  high : sp.toNat + 112 ≤ 2^64
  sep : Apart b I.bytes.length (sp-32) 120

variable {I : Image} {b sp : W} {s : State}

theorem Room.below (h : Room I b sp) : (sp-32).toNat + 32 = sp.toNat := by
  have := h.low
  rw [BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl]; omega

theorem Room.space (h : Room I b sp) : NovelBasis.Stack.Room I b (sp-32) :=
  ⟨h.code,by have := h.high; have := h.below; omega,h.sep⟩

def saves (s : State) (sp : W) := NovelBasis.Stack.saves s (sp-32)
def startEvents (b sp : W) :=
  NovelBasis.Stack.events b (sp-32) ++ [quiet (b+14),quiet (b+17)]

structure Begun (I : Image) (b sp : W) (s t : State) : Prop where
  pc : t.rip = if s.reg 2 = 0 then b+238 else b+23
  stack : t.reg 4 = sp
  mem : t.mem = saves s sp
  image : I.In b t.mem
  keep : ∀ r ∈ [2,6,7,Loc.mxcsr], t.reg r = s.reg r

end Callers.Hinoki.BinaryWeights.Stack
