import Artifacts.HinokiSelfCheck.ShiftedSiteImages
import Artifacts.HinokiSelfCheck.ShiftedSiteKernel
import Artifacts.HinokiSelfCheck.Example

/-! The BitZ verifier reloads a field scalar through a pointer in its stack
frame, then calls the multiplier on two stack-resident slices. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.ScalarSites
set_option maxHeartbeats 750000

private def factorPtr (s : State) (slot : W) := s.mem.word (s.reg 4+slot) 8 0

private def bitzArgs (s : State) (slot src dst : W) : Args :=
  let p := factorPtr s slot
  ⟨s.reg 4+src, s.reg 4+dst, s.reg 10, s.mem.word (p+8) 8 0 ++ s.mem.word (p+0) 8 0⟩

def bitzAvxArgs (s : State) := bitzArgs s 0x140 0x180 0x500
def bitzPclArgs (s : State) := bitzArgs s 0x128 0x2f0 0x370

private def reads (s : State) (slot : W) : List Event :=
  let p := factorPtr s slot
  [loadEvent (s.rip+0) (s.reg 4+slot) p true,
   loadEvent (s.rip+8) (p+0) (s.mem.word (p+0) 8 0) true,
   loadEvent (s.rip+11) (p+8) (s.mem.word (p+8) 8 0) true]

def bitzAvxEvents (s : State) : List Event := reads s 0x140 ++
  [quiet (s.rip+15),quiet (s.rip+23),quiet (s.rip+26),quiet (s.rip+34),
   quiet (s.rip+37),⟨s.rip+40,s.reg 4-8,8,true,[]⟩]

def bitzPclEvents (s : State) : List Event := reads s 0x128 ++
  [quiet (s.rip+15),quiet (s.rip+23),quiet (s.rip+26),quiet (s.rip+34),
   ⟨s.rip+37,s.reg 4-8,8,true,[]⟩]

private theorem bitzAvx0 : Scan.Decodes bitzAvx.image 0 8 (read 0 4 320 true) := by decide +kernel
private theorem bitzAvx8 : Scan.Decodes bitzAvx.image 8 3 (read 8 0 0 true) := by decide +kernel
private theorem bitzAvx11 : Scan.Decodes bitzAvx.image 11 4 (read 9 0 8 true) := by decide +kernel
private theorem bitzAvx15 : Scan.Decodes bitzAvx.image 15 8 (regs [(7,.add (.reg 4) (.c 384))]) := by decide +kernel
private theorem bitzAvx23 : Scan.Decodes bitzAvx.image 23 3 (regs [(6,.reg 10)]) := by decide +kernel
private theorem bitzAvx26 : Scan.Decodes bitzAvx.image 26 8 (regs [(5,.add (.reg 4) (.c 1280))]) := by decide +kernel
private theorem bitzAvx34 : Scan.Decodes bitzAvx.image 34 3 (regs [(2,.reg 5)]) := by decide +kernel
private theorem bitzAvx37 : Scan.Decodes bitzAvx.image 37 3 (regs [(1,.reg 10)]) := by decide +kernel
private theorem bitzAvx40 : Scan.Decodes bitzAvx.image 40 5 (direct bitzAvx.disp) := by decide +kernel

theorem bitzAvxInvoke (s : State) (hm : bitzAvx.image.In s.rip s.mem) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (bitzAvxEvents s) (Invoked bitzAvx (bitzAvxArgs s) s) := by
  unfold bitzAvxEvents reads
  refine load (b := s.rip) (s := s) rfl bitzAvx0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl bitzAvx8 hm rfl rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl bitzAvx11 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzAvx15 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzAvx23 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzAvx26 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzAvx34 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzAvx37 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl bitzAvx40 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem bitzAvxCall (h : Safe bitzAvx (bitzAvxArgs s) s) :
    Executes bitzAvx (bitzAvxArgs s) s (bitzAvxEvents s) :=
  execute h (bitzAvxInvoke s h.block)

private theorem bitzPcl0 : Scan.Decodes bitzPcl.image 0 8 (read 0 4 296 true) := by decide +kernel
private theorem bitzPcl8 : Scan.Decodes bitzPcl.image 8 3 (read 8 0 0 true) := by decide +kernel
private theorem bitzPcl11 : Scan.Decodes bitzPcl.image 11 4 (read 9 0 8 true) := by decide +kernel
private theorem bitzPcl15 : Scan.Decodes bitzPcl.image 15 8 (regs [(7,.add (.reg 4) (.c 752))]) := by decide +kernel
private theorem bitzPcl23 : Scan.Decodes bitzPcl.image 23 3 (regs [(6,.reg 10)]) := by decide +kernel
private theorem bitzPcl26 : Scan.Decodes bitzPcl.image 26 8 (regs [(2,.add (.reg 4) (.c 880))]) := by decide +kernel
private theorem bitzPcl34 : Scan.Decodes bitzPcl.image 34 3 (regs [(1,.reg 10)]) := by decide +kernel
private theorem bitzPcl37 : Scan.Decodes bitzPcl.image 37 5 (direct bitzPcl.disp) := by decide +kernel

theorem bitzPclInvoke (s : State) (hm : bitzPcl.image.In s.rip s.mem) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (bitzPclEvents s) (Invoked bitzPcl (bitzPclArgs s) s) := by
  unfold bitzPclEvents reads
  refine load (b := s.rip) (s := s) rfl bitzPcl0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl bitzPcl8 hm rfl rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl bitzPcl11 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzPcl15 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzPcl23 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzPcl26 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl bitzPcl34 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl bitzPcl37 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem bitzPclCall (h : Safe bitzPcl (bitzPclArgs s) s) :
    Executes bitzPcl (bitzPclArgs s) s (bitzPclEvents s) :=
  execute h (bitzPclInvoke s h.block)


/-- A concrete state at the linked PC with eight field elements, a nonzero
first input and a scalar whose two loaded limbs are distinguishable. -/
def BitzPossible (c : Site) (b srcOff dstOff : W) (args : State → Args) : Prop :=
  ∃ s, s.rip = b ∧ Safe c (args s) s ∧ (args s).src = s.reg 4 + srcOff ∧
    (args s).dst = s.reg 4 + dstOff ∧ (args s).len = 8 ∧
    (args s).factor = (5#64 ++ 3#64) ∧ Single.loadElement s.mem (args s).src = 2

private def exampleMem (slot srcOff : W) : Mem := fun a =>
  if a = ShiftedImages.residue then 0x87 else
  if a = 0x80000 + slot + 2 then 9 else
  if a = 0x90000 then 3 else if a = 0x90008 then 5 else
  if a = 0x80000 + srcOff then 2 else 0

private def exampleState (c : Site) (b slot srcOff : W) : State :=
  ⟨fun r => if r = 4 then 0x80000 else if r = 10 then 8 else 0,
    Example.place c.image b (Example.place (entry c) (c.target b) (exampleMem slot srcOff)), b⟩

local instance bitzDecidableApart (a b : W) (k n : Nat) : Decidable (Apart a k b n) := by
  unfold Apart
  infer_instance

private theorem feasibleBitz (c : Site) (b slot srcOff dstOff : W)
    (blockFit : b.toNat + c.image.bytes.length ≤ 2^64)
    (fit : (c.target b).toNat + (entry c).bytes.length ≤ 2^64)
    (sep : Apart (c.target b) (entry c).bytes.length b c.image.bytes.length)
    (area : Protected (exampleState c b slot srcOff) (0x80000+dstOff) 8
      (c.target b) (entry c).bytes.length)
    (constant : c.avx = true → (exampleState c b slot srcOff).mem.word
      (constantPtr c (exampleState c b slot srcOff)) 8 0 = 0x87)
    (data : c.avx = true → Protected (exampleState c b slot srcOff) (0x80000+dstOff) 8
      (constantPtr c (exampleState c b slot srcOff)) 8)
    (src : Pcl.BufferOk (0x80000+srcOff) 8) (dst : Pcl.BufferOk (0x80000+dstOff) 8)
    (input : Apart (0x80000+srcOff) 128 (0x80000-32) 32)
    (output : Apart (0x80000+dstOff) 128 (0x80000-32) 32)
    (buffers : Apart (0x80000+srcOff) 128 (0x80000+dstOff) 128)
    (factor : (bitzArgs (exampleState c b slot srcOff) slot srcOff dstOff).factor =
      (5#64 ++ 3#64))
    (first : Single.loadElement (exampleState c b slot srcOff).mem (0x80000+srcOff) = 2) :
    BitzPossible c b srcOff dstOff (fun s => bitzArgs s slot srcOff dstOff) := by
  refine ⟨exampleState c b slot srcOff,rfl,?_,rfl,rfl,rfl,factor,first⟩
  exact ⟨⟨Example.mapped _ _ _ blockFit, (show 32 ≤ (0x80000 : W).toNat by decide),
    Example.loaded _ _ fit sep (Example.mapped _ _ _ fit),area,constant,data⟩,
    src,dst,input,output,buffers⟩

theorem bitzAvxPossible : BitzPossible bitzAvx bitzAvxPC 0x180 0x500 bitzAvxArgs := by
  apply feasibleBitz
  all_goals first
    | decide +kernel
    | (constructor <;> decide +kernel)
    | (intro _; constructor <;> decide +kernel)

theorem bitzPclPossible : BitzPossible bitzPcl bitzPclPC 0x2f0 0x370 bitzPclArgs := by
  apply feasibleBitz
  all_goals first
    | decide +kernel
    | (constructor <;> decide +kernel)
    | (intro h; cases h)

end Artifacts.HinokiSelfCheck.ShiftedSites
