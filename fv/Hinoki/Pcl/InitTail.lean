import Hinoki.Pcl.InitProductDefs
import Hinoki.Pcl.ProductSteps
import Hinoki.InitTailCommon

/-! Finish the initialization of one row element. The two scalar XOR
loads use the original seed, then two stores update one stack slot. -/
namespace Hinoki.Pcl.InitTail
open Isa Isa.Core Machine Hinoki.InitTailCommon

set_option maxRecDepth 12000

private theorem at13b : Scan.Decodes ReducePrefix.image 0x13b 3
    (zero32 10) := by decide +kernel
private theorem at13e : Scan.Decodes ReducePrefix.image 0x13e 4
    (doubleShift) := by decide +kernel
private theorem at142 : Scan.Decodes ReducePrefix.image 0x142 4
    (ProductSteps.xorVec 3 4) := by decide +kernel
private theorem at146 : Scan.Decodes ReducePrefix.image 0x146 4
    (ProductSteps.xorVec 3 7) := by decide +kernel
private theorem at14a : Scan.Decodes ReducePrefix.image 0x14a 4
    (ProductSteps.xorVec 3 5) := by decide +kernel
private theorem at14e : Scan.Decodes ReducePrefix.image 0x14e 6
    (regs [(11,(.ext (.c 1) 0 32))]) := by decide +kernel
private theorem at154 : Scan.Decodes ReducePrefix.image 0x154 3
    (shift 11) := by decide +kernel
private theorem at157 : Scan.Decodes ReducePrefix.image 0x157 5
    (ProductSteps.vec 4 (ProductSteps.shuffle 3) (ProductSteps.shuffle 3)) := by decide +kernel
private theorem at15c : Scan.Decodes ReducePrefix.image 0x15c 3
    (test) := by decide +kernel
private theorem at15f : Scan.Decodes ReducePrefix.image 0x15f 4
    (move 10 11) := by decide +kernel
private theorem at163 : Scan.Decodes ReducePrefix.image 0x163 5
    (regs [(3,.reg (.v 4 0))]) := by decide +kernel
private theorem at168 : Scan.Decodes ReducePrefix.image 0x168 4
    (move 11 0) := by decide +kernel
private theorem at16c : Scan.Decodes ReducePrefix.image 0x16c 3
    (logic 10 (.and (.reg 10) (.reg 7))) := by decide +kernel
private theorem at16f : Scan.Decodes ReducePrefix.image 0x16f 3
    (logic 11 (.and (.reg 11) (.reg 6))) := by decide +kernel
private theorem at172 : Scan.Decodes ReducePrefix.image 0x172 3
    (zero32 13) := by decide +kernel
private theorem at175 : Scan.Decodes ReducePrefix.image 0x175 3
    (logic 11 (.or (.reg 11) (.reg 10))) := by decide +kernel
private theorem at178 : Scan.Decodes ReducePrefix.image 0x178 4
    (setNE 13) := by decide +kernel
private theorem at17c : Scan.Decodes ReducePrefix.image 0x17c 4
    (scale 13) := by decide +kernel
private theorem at180 : Scan.Decodes ReducePrefix.image 0x180 3
    (logic 13 (.xor (.reg 13) (.reg 3))) := by decide +kernel
private theorem at183 : Scan.Decodes ReducePrefix.image 0x183 5
    (xorLoad 13 8) := by decide +kernel
private theorem at188 : Scan.Decodes ReducePrefix.image 0x188 5
    (regs [(10,.reg (.v 3 0))]) := by decide +kernel
private theorem at18d : Scan.Decodes ReducePrefix.image 0x18d 4
    (xorLoad 10 0) := by decide +kernel
private theorem at191 : Scan.Decodes ReducePrefix.image 0x191 8
    (InitTailCommon.store 10 0x110) := by decide +kernel
private theorem at199 : Scan.Decodes ReducePrefix.image 0x199 8
    (InitTailCommon.store 13 0x118) := by decide +kernel

def values (s : State) := s.reg 4 + 0x110

def events (base : W) (s : State) (i : Fin 128) :=
  let seed := address (s.reg 15) i
  let slot := address (values s) i
  [quiet (base+0x13b), quiet (base+0x13e), quiet (base+0x142),
   quiet (base+0x146), quiet (base+0x14a), quiet (base+0x14e),
   quiet (base+0x154), quiet (base+0x157), quiet (base+0x15c),
   quiet (base+0x15f), quiet (base+0x163), quiet (base+0x168),
   quiet (base+0x16c), quiet (base+0x16f), quiet (base+0x172),
   quiet (base+0x175), quiet (base+0x178), quiet (base+0x17c),
   quiet (base+0x180), read (base+0x183) (seed+8), quiet (base+0x188),
   read (base+0x18d) seed, writeEvent (base+0x191) slot, writeEvent (base+0x199) (slot+8)]

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = base + 0x1a1
  stored : weight t.mem (values s) i =
    InitProduct.result s ^^^ TargetBit.select (s.reg 7) (s.reg 6) i ^^^ weight s.mem (s.reg 15) i
  frame : ∀ x, ¬ Within x (address (values s) i) 16 → t.mem x = s.mem x
  regs : ∀ r : Loc, r ∉ [3,10,11,13,Loc.cf,Loc.zf,Loc.sf,Loc.of] →
    r < Loc.v 3 0 → t.reg r = s.reg r

private theorem shuffle (s : State) (nx : W) (u : Loc → W) :
    advance s nx u (ProductSteps.vec 4 (ProductSteps.shuffle 3) (ProductSteps.shuffle 3)) =
      advance s nx u (ProductSteps.vec 4 (.reg (.v 3 1)) (.reg (.v 3 1))) := by
  change ProductSteps.write s nx 4 (ProductSteps.eval s nx (ProductSteps.shuffle 3))
      (ProductSteps.eval s nx (ProductSteps.shuffle 3)) = _
  rw [ProductSteps.shuffle_eq]
  rfl

set_option maxHeartbeats 2000000 in
theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0x13b)
    (ax : s.reg 0 = 0) (one : s.reg 8 = 1) (idx : s.reg 1 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 9 = BitVec.ofNat 64 (16*i.val))
    (fits : base.toNat + 437 ≤ 2^64) (bound : (values s).toNat + 2048 ≤ 2^64)
    (sep : Apart base 437 (values s) 2048) :
    Scan.Runs bmi1 s u (events base s i) (fun t => Post base s t i) := by
  have seedHi : s.reg 9 + (s.reg 15 + 8) = address (s.reg 15) i + 8 := by
    rw [scaled,address,← BitVec.add_assoc,BitVec.add_comm _ (s.reg 15)]
  have seedLo : s.reg 9 + (s.reg 15 + 0) = address (s.reg 15) i := by
    rw [scaled,address,show s.reg 15 + 0 = s.reg 15 from BitVec.add_zero _,BitVec.add_comm]
  have slotLo : s.reg 9 + (s.reg 4 + 0x110) = address (values s) i := by
    rw [scaled,address,BitVec.add_comm]; rfl
  have slotHi : s.reg 9 + (s.reg 4 + 0x118) = address (values s) i + 8 := by
    rw [← slotLo, BitVec.add_assoc, BitVec.add_assoc]; rfl
  unfold events
  refine reg rfl at13b hm pc rfl ?_
  refine reg rfl at13e hm rfl rfl ?_
  refine reg rfl at142 hm rfl rfl ?_
  refine reg rfl at146 hm rfl rfl ?_
  refine reg rfl at14a hm rfl rfl ?_
  refine reg rfl at14e hm rfl rfl ?_
  refine reg rfl at154 hm rfl rfl ?_
  refine reg rfl at157 hm rfl rfl ?_
  rw [shuffle]
  refine reg rfl at15c hm rfl rfl ?_
  refine reg rfl at15f hm rfl rfl ?_
  refine reg rfl at163 hm rfl rfl ?_
  refine reg rfl at168 hm rfl rfl ?_
  refine reg rfl at16c hm rfl rfl ?_
  refine reg rfl at16f hm rfl rfl ?_
  refine reg rfl at172 hm rfl rfl ?_
  refine reg rfl at175 hm rfl rfl ?_
  refine reg rfl at178 hm rfl rfl ?_
  refine reg rfl at17c hm rfl rfl ?_
  refine reg rfl at180 hm rfl rfl ?_
  refine load rfl at183 hm rfl seedHi ?_
  refine reg rfl at188 hm rfl rfl ?_
  refine load rfl at18d hm rfl seedLo ?_
  refine write rfl at191 hm rfl slotLo ?_
  refine write rfl at199 (mapped hm fits bound sep i _) rfl slotHi ?_
  refine ⟨_,rfl,rfl,?_,?_,?_⟩
  · exact stored 13 s i (InitProduct.limb s 0) (InitProduct.limb s 1) (values s) ax one idx bound
  · exact frame s.mem (values s) i bound _ _
  · intro r hr small
    repeat' refine (kept hr small (by decide)).trans ?_
    rfl

end Hinoki.Pcl.InitTail
