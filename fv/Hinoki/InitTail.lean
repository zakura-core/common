import Hinoki.InitProductDefs
import Hinoki.InitTailCommon

/-! Finish the initialization of one row element. The two scalar XOR
loads use the original seed, then two stores update one stack slot. -/
namespace Hinoki.InitTail
open Isa Isa.Core Machine Hinoki.InitTailCommon

set_option maxRecDepth 12000

private def vxor := regs (X86.Vec.setLanes 3 2 fun i =>
  E.xor (.reg (.v 3 i)) (.reg (.v 5 i)))

private theorem at135 : Scan.Decodes ReducePrefix.image 0x135 3
    (zero32 10) := by decide +kernel
private theorem at138 : Scan.Decodes ReducePrefix.image 0x138 4
    (doubleShift) := by decide +kernel
private theorem at13c : Scan.Decodes ReducePrefix.image 0x13c 4
    (vxor) := by decide +kernel
private theorem at140 : Scan.Decodes ReducePrefix.image 0x140 6
    (regs [(11,.reg (.v 3 1))]) := by decide +kernel
private theorem at146 : Scan.Decodes ReducePrefix.image 0x146 5
    (regs [(3,(.ext (.c 1) 0 32))]) := by decide +kernel
private theorem at14b : Scan.Decodes ReducePrefix.image 0x14b 3
    (shift 3) := by decide +kernel
private theorem at14e : Scan.Decodes ReducePrefix.image 0x14e 3
    (test) := by decide +kernel
private theorem at151 : Scan.Decodes ReducePrefix.image 0x151 4
    (move 10 3) := by decide +kernel
private theorem at155 : Scan.Decodes ReducePrefix.image 0x155 4
    (move 3 0) := by decide +kernel
private theorem at159 : Scan.Decodes ReducePrefix.image 0x159 3
    (logic 10 (.and (.reg 10) (.reg 7))) := by decide +kernel
private theorem at15c : Scan.Decodes ReducePrefix.image 0x15c 3
    (logic 3 (.and (.reg 3) (.reg 6))) := by decide +kernel
private theorem at15f : Scan.Decodes ReducePrefix.image 0x15f 3
    (zero32 12) := by decide +kernel
private theorem at162 : Scan.Decodes ReducePrefix.image 0x162 3
    (logic 3 (.or (.reg 3) (.reg 10))) := by decide +kernel
private theorem at165 : Scan.Decodes ReducePrefix.image 0x165 4
    (setNE 12) := by decide +kernel
private theorem at169 : Scan.Decodes ReducePrefix.image 0x169 4
    (scale 12) := by decide +kernel
private theorem at16d : Scan.Decodes ReducePrefix.image 0x16d 3
    (logic 12 (.xor (.reg 12) (.reg 11))) := by decide +kernel
private theorem at170 : Scan.Decodes ReducePrefix.image 0x170 5
    (xorLoad 12 8) := by decide +kernel
private theorem at175 : Scan.Decodes ReducePrefix.image 0x175 5
    (regs [(10,.reg (.v 3 0))]) := by decide +kernel
private theorem at17a : Scan.Decodes ReducePrefix.image 0x17a 4
    (xorLoad 10 0) := by decide +kernel
private theorem at17e : Scan.Decodes ReducePrefix.image 0x17e 8
    (InitTailCommon.store 10 0x120) := by decide +kernel
private theorem at186 : Scan.Decodes ReducePrefix.image 0x186 8
    (InitTailCommon.store 12 0x128) := by decide +kernel

def values (s : State) := s.reg 4 + 0x120

def events (base : W) (s : State) (i : Fin 128) :=
  let seed := address (s.reg 15) i
  let slot := address (values s) i
  [quiet (base+0x135), quiet (base+0x138), quiet (base+0x13c),
   quiet (base+0x140), quiet (base+0x146), quiet (base+0x14b),
   quiet (base+0x14e), quiet (base+0x151), quiet (base+0x155),
   quiet (base+0x159), quiet (base+0x15c), quiet (base+0x15f),
   quiet (base+0x162), quiet (base+0x165), quiet (base+0x169),
   quiet (base+0x16d), read (base+0x170) (seed+8), quiet (base+0x175),
   read (base+0x17a) seed, writeEvent (base+0x17e) slot, writeEvent (base+0x186) (slot+8)]

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = base + 0x18e
  stored : weight t.mem (values s) i =
    InitProduct.result s ^^^ TargetBit.select (s.reg 7) (s.reg 6) i ^^^ weight s.mem (s.reg 15) i
  frame : ∀ x, ¬ Within x (address (values s) i) 16 → t.mem x = s.mem x
  regs : ∀ r : Loc, r ∉ [3,10,11,12,Loc.cf,Loc.zf,Loc.sf,Loc.of] →
    r < Loc.v 3 0 → t.reg r = s.reg r

set_option maxHeartbeats 2000000 in
theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0x135)
    (ax : s.reg 0 = 0) (one : s.reg 8 = 1) (idx : s.reg 1 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 9 = BitVec.ofNat 64 (16*i.val))
    (fits : base.toNat + 418 ≤ 2^64) (bound : (values s).toNat + 2048 ≤ 2^64)
    (sep : Apart base 418 (values s) 2048) :
    Scan.Runs bmi1 s u (events base s i) (fun t => Post base s t i) := by
  have seedHi : s.reg 9 + (s.reg 15 + 8) = address (s.reg 15) i + 8 := by
    rw [scaled,address,← BitVec.add_assoc,BitVec.add_comm _ (s.reg 15)]
  have seedLo : s.reg 9 + (s.reg 15 + 0) = address (s.reg 15) i := by
    rw [scaled,address,show s.reg 15 + 0 = s.reg 15 from BitVec.add_zero _,BitVec.add_comm]
  have slotLo : s.reg 9 + (s.reg 4 + 0x120) = address (values s) i := by
    rw [scaled,address,BitVec.add_comm]; rfl
  have slotHi : s.reg 9 + (s.reg 4 + 0x128) = address (values s) i + 8 := by
    rw [← slotLo, BitVec.add_assoc, BitVec.add_assoc]; rfl
  unfold events
  refine reg rfl at135 hm pc rfl ?_
  refine reg rfl at138 hm rfl rfl ?_
  refine reg rfl at13c hm rfl rfl ?_
  refine reg rfl at140 hm rfl rfl ?_
  refine reg rfl at146 hm rfl rfl ?_
  refine reg rfl at14b hm rfl rfl ?_
  refine reg rfl at14e hm rfl rfl ?_
  refine reg rfl at151 hm rfl rfl ?_
  refine reg rfl at155 hm rfl rfl ?_
  refine reg rfl at159 hm rfl rfl ?_
  refine reg rfl at15c hm rfl rfl ?_
  refine reg rfl at15f hm rfl rfl ?_
  refine reg rfl at162 hm rfl rfl ?_
  refine reg rfl at165 hm rfl rfl ?_
  refine reg rfl at169 hm rfl rfl ?_
  refine reg rfl at16d hm rfl rfl ?_
  refine load rfl at170 hm rfl seedHi ?_
  refine reg rfl at175 hm rfl rfl ?_
  refine load rfl at17a hm rfl seedLo ?_
  refine write rfl at17e hm rfl slotLo ?_
  refine write rfl at186 (mapped hm fits bound sep i _) rfl slotHi ?_
  refine ⟨_,rfl,rfl,?_,?_,?_⟩
  · exact stored 12 s i (InitProduct.limb s 0) (InitProduct.limb s 1) (values s) ax one idx bound
  · exact frame s.mem (values s) i bound _ _
  · intro r hr small
    repeat' refine (kept hr small (by decide)).trans ?_
    rfl

end Hinoki.InitTail
