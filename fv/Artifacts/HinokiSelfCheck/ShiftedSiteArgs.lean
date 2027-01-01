import Artifacts.HinokiSelfCheck.ShiftedSiteImages
import Callers.Hinoki.NovelBasis.LinkedLayout

/-! The inputs to each CALL are expressions in the register file and
memory *before* the argument moves. The second BEEP site consumes a
prefix of a buffer of twice that length. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.ScalarSites
open Callers.Hinoki.NovelBasis.Linked (scale halfLen addDst)
set_option maxHeartbeats 650000

private def increment (r : Loc) :=
  let v := E.add (.reg r) (.c 1)
  (r,v) :: (Loc.of,.op (.ovfAdd 64) (.reg r) (.c 1) (.c 0)) :: X86.zs 64 v

private def get (s : State) (r : Loc) (o : W) := s.mem.word (s.reg r+o) 8 0

private theorem double (s : State) (h : s.reg 0 = s.reg 6 + s.reg 6) :
    s.reg 0 - s.reg 6 = s.reg 6 := by rw [h,BitVec.add_sub_cancel]

def topAvxArgs (s : State) : Args :=
  ⟨get s 3 24, s.reg 15, get s 3 32, s.reg 5 ++ s.reg 13⟩

private theorem topAvx0 : Scan.Decodes topAvx.image 0 4 (read 7 3 24 true) := by decide +kernel
private theorem topAvx1 : Scan.Decodes topAvx.image 4 4 (read 6 3 32 true) := by decide +kernel
private theorem topAvx2 : Scan.Decodes topAvx.image 8 3 (regs [(2,.reg 15)]) := by decide +kernel
private theorem topAvx3 : Scan.Decodes topAvx.image 11 3 (regs [(1,.reg 14)]) := by decide +kernel
private theorem topAvx4 : Scan.Decodes topAvx.image 14 3 (regs [(8,.reg 13)]) := by decide +kernel
private theorem topAvx5 : Scan.Decodes topAvx.image 17 3 (regs [(9,.reg 5)]) := by decide +kernel
private theorem topAvx6 : Scan.Decodes topAvx.image 20 5 (direct topAvx.disp) := by decide +kernel

def topAvxEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 3+24) (s.mem.word (s.reg 3+24) 8 0) true,
   loadEvent (s.rip+4) (s.reg 3+32) (s.mem.word (s.reg 3+32) 8 0) true,
   quiet (s.rip+8),
   quiet (s.rip+11),
   quiet (s.rip+14),
   quiet (s.rip+17),
   ⟨s.rip+20,s.reg 4-8,8,true,[]⟩]

theorem topAvxInvoke (s : State) (hm : topAvx.image.In s.rip s.mem) (equal : s.reg 14 = s.mem.word (s.reg 3+32) 8 0)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (topAvxEvents s) (Invoked topAvx (topAvxArgs s) s) := by
  unfold topAvxEvents
  refine load (b := s.rip) (s := s) rfl topAvx0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl topAvx1 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topAvx2 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topAvx3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topAvx4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topAvx5 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl topAvx6 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,equal,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

def packingAvxArgs (s : State) : Args :=
  ⟨get s 3 0, s.reg 8, s.reg 15, get s 4 32 ++ get s 4 184⟩

private theorem packingAvx0 : Scan.Decodes packingAvx.image 0 3 (read 7 3 0 true) := by decide +kernel
private theorem packingAvx1 : Scan.Decodes packingAvx.image 3 3 (regs [(6,.reg 15)]) := by decide +kernel
private theorem packingAvx2 : Scan.Decodes packingAvx.image 6 3 (regs [(2,.reg 8)]) := by decide +kernel
private theorem saveAvx : Scan.Decodes packingAvx.image 9 3 (regs [(13,.reg 1)]) := by decide +kernel
private theorem packingAvx3 : Scan.Decodes packingAvx.image 12 3 (regs [(1,.reg 15)]) := by decide +kernel
private theorem packingAvx4 : Scan.Decodes packingAvx.image 15 8 (read 8 4 184 true) := by decide +kernel
private theorem packingAvx5 : Scan.Decodes packingAvx.image 23 5 (read 9 4 32 true) := by decide +kernel
private theorem packingAvx6 : Scan.Decodes packingAvx.image 28 5 (direct packingAvx.disp) := by decide +kernel

def packingAvxEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 3+0) (s.mem.word (s.reg 3+0) 8 0) true,
   quiet (s.rip+3),
   quiet (s.rip+6),
   quiet (s.rip+9),
   quiet (s.rip+12),
   loadEvent (s.rip+15) (s.reg 4+184) (s.mem.word (s.reg 4+184) 8 0) true,
   loadEvent (s.rip+23) (s.reg 4+32) (s.mem.word (s.reg 4+32) 8 0) true,
   ⟨s.rip+28,s.reg 4-8,8,true,[]⟩]

theorem packingAvxInvoke (s : State) (hm : packingAvx.image.In s.rip s.mem)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (packingAvxEvents s) (Invoked packingAvx (packingAvxArgs s) s) := by
  unfold packingAvxEvents
  refine load (b := s.rip) (s := s) rfl packingAvx0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl packingAvx1 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl packingAvx2 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl saveAvx hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl packingAvx3 hm rfl ?_
  refine load (b := s.rip) (s := _) rfl packingAvx4 hm rfl rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl packingAvx5 hm rfl rfl rfl ?_
  refine call (b := s.rip) (s := _) rfl packingAvx6 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun e => nomatch e),(fun e => nomatch e),rfl⟩

def beepAvxArgs (s : State) : Args :=
  ⟨get s 13 24, s.reg 15, s.reg 6, get s 13 8 ++ get s 13 0⟩

private theorem beepAvx0 : Scan.Decodes beepAvx.image 0 4 (read 7 13 24 true) := by decide +kernel
private theorem beepAvx1 : Scan.Decodes beepAvx.image 4 4 (read 8 13 0 true) := by decide +kernel
private theorem beepAvx2 : Scan.Decodes beepAvx.image 8 4 (read 9 13 8 true) := by decide +kernel
private theorem beepAvx3 : Scan.Decodes beepAvx.image 12 3 (regs [(2,.reg 15)]) := by decide +kernel
private theorem beepAvx4 : Scan.Decodes beepAvx.image 15 3 (regs [(1,.reg 6)]) := by decide +kernel
private theorem beepAvx5 : Scan.Decodes beepAvx.image 18 3 (regs [(12,.reg 6)]) := by decide +kernel
private theorem beepAvx6 : Scan.Decodes beepAvx.image 21 5 (direct beepAvx.disp) := by decide +kernel

def beepAvxEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 13+24) (s.mem.word (s.reg 13+24) 8 0) true,
   loadEvent (s.rip+4) (s.reg 13+0) (s.mem.word (s.reg 13+0) 8 0) true,
   loadEvent (s.rip+8) (s.reg 13+8) (s.mem.word (s.reg 13+8) 8 0) true,
   quiet (s.rip+12),
   quiet (s.rip+15),
   quiet (s.rip+18),
   ⟨s.rip+21,s.reg 4-8,8,true,[]⟩]

theorem beepAvxInvoke (s : State) (hm : beepAvx.image.In s.rip s.mem)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (beepAvxEvents s) (Invoked beepAvx (beepAvxArgs s) s) := by
  unfold beepAvxEvents
  refine load (b := s.rip) (s := s) rfl beepAvx0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl beepAvx1 hm rfl rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl beepAvx2 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepAvx3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepAvx4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepAvx5 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl beepAvx6 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

def splitAvxArgs (s : State) : Args :=
  ⟨get s 4 48, (s.reg 6 <<< (4 : Nat)) + get s 4 48, s.reg 6, s.reg 9 ++ s.reg 8⟩

private theorem splitAvx0 : Scan.Decodes splitAvx.image 0 3 (regs [(2,.reg 6)]) := by decide +kernel
private theorem splitAvx1 : Scan.Decodes splitAvx.image 3 4 (regs scale [Loc.of]) := by decide +kernel
private theorem splitAvx2 : Scan.Decodes splitAvx.image 7 5 (read 7 4 48 true) := by decide +kernel
private theorem splitAvx3 : Scan.Decodes splitAvx.image 12 3 (regs addDst) := by decide +kernel
private theorem splitAvx4 : Scan.Decodes splitAvx.image 15 3 (regs halfLen) := by decide +kernel
private theorem splitAvx5 : Scan.Decodes splitAvx.image 18 3 (regs (increment 14)) := by decide +kernel
private theorem splitAvx6 : Scan.Decodes splitAvx.image 21 3 (regs [(1,.reg 0)]) := by decide +kernel
private theorem splitAvx7 : Scan.Decodes splitAvx.image 24 3 (regs [(13,.reg 10)]) := by decide +kernel
private theorem splitAvx8 : Scan.Decodes splitAvx.image 27 5 (direct splitAvx.disp) := by decide +kernel

def splitAvxEvents (s : State) : List Event :=
  [quiet (s.rip+0),
   quiet (s.rip+3),
   loadEvent (s.rip+7) (s.reg 4+48) (s.mem.word (s.reg 4+48) 8 0) true,
   quiet (s.rip+12),
   quiet (s.rip+15),
   quiet (s.rip+18),
   quiet (s.rip+21),
   quiet (s.rip+24),
   ⟨s.rip+27,s.reg 4-8,8,true,[]⟩]

theorem splitAvxInvoke (s : State) (hm : splitAvx.image.In s.rip s.mem) (h : s.reg 0 = s.reg 6 + s.reg 6)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (splitAvxEvents s) (Invoked splitAvx (splitAvxArgs s) s) := by
  unfold splitAvxEvents
  refine Wide.reg (b := s.rip) (s := s) rfl splitAvx0 hm (BitVec.add_zero _).symm ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx1 hm rfl ?_
  refine load (b := s.rip) (s := _) rfl splitAvx2 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx5 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx6 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitAvx7 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl splitAvx8 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,double s h,rfl,rfl,(fun e => nomatch e),(fun e => nomatch e),rfl⟩

def topPclArgs (s : State) : Args :=
  ⟨get s 3 24, s.reg 15, get s 3 32, s.reg 12 ++ s.reg 5⟩

private theorem topPcl0 : Scan.Decodes topPcl.image 0 4 (read 7 3 24 true) := by decide +kernel
private theorem topPcl1 : Scan.Decodes topPcl.image 4 4 (read 6 3 32 true) := by decide +kernel
private theorem topPcl2 : Scan.Decodes topPcl.image 8 3 (regs [(2,.reg 15)]) := by decide +kernel
private theorem topPcl3 : Scan.Decodes topPcl.image 11 3 (regs [(1,.reg 14)]) := by decide +kernel
private theorem topPcl4 : Scan.Decodes topPcl.image 14 3 (regs [(8,.reg 5)]) := by decide +kernel
private theorem topPcl5 : Scan.Decodes topPcl.image 17 3 (regs [(9,.reg 12)]) := by decide +kernel
private theorem topPcl6 : Scan.Decodes topPcl.image 20 5 (direct topPcl.disp) := by decide +kernel

def topPclEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 3+24) (s.mem.word (s.reg 3+24) 8 0) true,
   loadEvent (s.rip+4) (s.reg 3+32) (s.mem.word (s.reg 3+32) 8 0) true,
   quiet (s.rip+8),
   quiet (s.rip+11),
   quiet (s.rip+14),
   quiet (s.rip+17),
   ⟨s.rip+20,s.reg 4-8,8,true,[]⟩]

theorem topPclInvoke (s : State) (hm : topPcl.image.In s.rip s.mem) (equal : s.reg 14 = s.mem.word (s.reg 3+32) 8 0)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (topPclEvents s) (Invoked topPcl (topPclArgs s) s) := by
  unfold topPclEvents
  refine load (b := s.rip) (s := s) rfl topPcl0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl topPcl1 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topPcl2 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topPcl3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topPcl4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl topPcl5 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl topPcl6 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,equal,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

def packingPclArgs (s : State) : Args :=
  ⟨get s 3 0, s.reg 2, s.reg 14, get s 4 208 ++ s.reg 8⟩

private theorem packingPcl0 : Scan.Decodes packingPcl.image 0 3 (read 7 3 0 true) := by decide +kernel
private theorem packingPcl1 : Scan.Decodes packingPcl.image 3 3 (regs [(6,.reg 14)]) := by decide +kernel
private theorem packingPcl2 : Scan.Decodes packingPcl.image 6 3 (regs [(1,.reg 14)]) := by decide +kernel
private theorem packingPcl3 : Scan.Decodes packingPcl.image 9 8 (read 9 4 208 true) := by decide +kernel
private theorem packingPcl4 : Scan.Decodes packingPcl.image 17 5 (direct packingPcl.disp) := by decide +kernel

def packingPclEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 3+0) (get s 3 0) true,
   quiet (s.rip+3), quiet (s.rip+6),
   loadEvent (s.rip+9) (s.reg 4+208) (get s 4 208) true,
   ⟨s.rip+17,s.reg 4-8,8,true,[]⟩]

theorem packingPclInvoke (s : State) (hm : packingPcl.image.In s.rip s.mem)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (packingPclEvents s) (Invoked packingPcl (packingPclArgs s) s) := by
  unfold packingPclEvents
  refine load (b := s.rip) (s := s) rfl packingPcl0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl packingPcl1 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl packingPcl2 hm rfl ?_
  refine load (b := s.rip) (s := _) rfl packingPcl3 hm rfl rfl rfl ?_
  refine call (b := s.rip) (s := _) rfl packingPcl4 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun e => nomatch e),(fun e => nomatch e),rfl⟩

def beepPclArgs (s : State) : Args :=
  ⟨get s 14 24, s.reg 3, s.reg 15, get s 14 8 ++ get s 14 0⟩

private theorem beepPcl0 : Scan.Decodes beepPcl.image 0 4 (read 7 14 24 true) := by decide +kernel
private theorem beepPcl1 : Scan.Decodes beepPcl.image 4 3 (read 8 14 0 true) := by decide +kernel
private theorem beepPcl2 : Scan.Decodes beepPcl.image 7 4 (read 9 14 8 true) := by decide +kernel
private theorem beepPcl3 : Scan.Decodes beepPcl.image 11 3 (regs [(6,.reg 15)]) := by decide +kernel
private theorem beepPcl4 : Scan.Decodes beepPcl.image 14 3 (regs [(2,.reg 3)]) := by decide +kernel
private theorem beepPcl5 : Scan.Decodes beepPcl.image 17 3 (regs [(1,.reg 5)]) := by decide +kernel
private theorem beepPcl6 : Scan.Decodes beepPcl.image 20 5 (direct beepPcl.disp) := by decide +kernel

def beepPclEvents (s : State) : List Event :=
  [loadEvent (s.rip+0) (s.reg 14+24) (get s 14 24) true,
   loadEvent (s.rip+4) (s.reg 14+0) (get s 14 0) true,
   loadEvent (s.rip+7) (s.reg 14+8) (get s 14 8) true,
   quiet (s.rip+11), quiet (s.rip+14), quiet (s.rip+17),
   ⟨s.rip+20,s.reg 4-8,8,true,[]⟩]

theorem beepPclInvoke (s : State) (hm : beepPcl.image.In s.rip s.mem) (equal : s.reg 5 = s.reg 15)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (beepPclEvents s) (Invoked beepPcl (beepPclArgs s) s) := by
  unfold beepPclEvents
  refine load (b := s.rip) (s := s) rfl beepPcl0 hm (BitVec.add_zero _).symm rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl beepPcl1 hm rfl rfl rfl ?_
  refine load (b := s.rip) (s := _) rfl beepPcl2 hm rfl rfl rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepPcl3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepPcl4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl beepPcl5 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl beepPcl6 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,equal,rfl,rfl,(fun e => nomatch e),(fun e => nomatch e),rfl⟩

def splitPclArgs (s : State) : Args :=
  let p := s.mem.word (s.reg 4) 8 0
  ⟨p, (s.reg 6 <<< (4 : Nat)) + p, s.reg 6, s.reg 9 ++ s.reg 8⟩

private theorem splitPcl0 : Scan.Decodes splitPcl.image 0 3 (regs [(2,.reg 6)]) := by decide +kernel
private theorem splitPcl1 : Scan.Decodes splitPcl.image 3 4 (regs scale [Loc.of]) := by decide +kernel
private theorem splitPcl2 : Scan.Decodes splitPcl.image 7 4 (read 7 4 0 true) := by decide +kernel
private theorem splitPcl3 : Scan.Decodes splitPcl.image 11 3 (regs addDst) := by decide +kernel
private theorem splitPcl4 : Scan.Decodes splitPcl.image 14 3 (regs halfLen) := by decide +kernel
private theorem splitPcl5 : Scan.Decodes splitPcl.image 17 3 (regs (increment 13)) := by decide +kernel
private theorem splitPcl6 : Scan.Decodes splitPcl.image 20 3 (regs [(1,.reg 0)]) := by decide +kernel
private theorem splitPcl7 : Scan.Decodes splitPcl.image 23 3 (regs [(5,.reg 10)]) := by decide +kernel
private theorem splitPcl8 : Scan.Decodes splitPcl.image 26 5 (direct splitPcl.disp) := by decide +kernel

def splitPclEvents (s : State) : List Event :=
  [quiet (s.rip+0), quiet (s.rip+3),
   loadEvent (s.rip+7) (s.reg 4) (s.mem.word (s.reg 4) 8 0) true,
   quiet (s.rip+11), quiet (s.rip+14), quiet (s.rip+17),
   quiet (s.rip+20), quiet (s.rip+23), ⟨s.rip+26,s.reg 4-8,8,true,[]⟩]

theorem splitPclInvoke (s : State) (hm : splitPcl.image.In s.rip s.mem) (h : s.reg 0 = s.reg 6 + s.reg 6)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (splitPclEvents s) (Invoked splitPcl (splitPclArgs s) s) := by
  unfold splitPclEvents
  refine Wide.reg (b := s.rip) (s := s) rfl splitPcl0 hm (BitVec.add_zero _).symm ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl1 hm rfl ?_
  refine load (b := s.rip) (s := _) rfl splitPcl2 hm rfl (BitVec.add_zero _) rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl3 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl4 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl5 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl6 hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) rfl splitPcl7 hm rfl ?_
  refine call (b := s.rip) (s := _) rfl splitPcl8 hm rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,double s h,rfl,rfl,(fun e => nomatch e),(fun e => nomatch e),rfl⟩

end Artifacts.HinokiSelfCheck.ShiftedSites
