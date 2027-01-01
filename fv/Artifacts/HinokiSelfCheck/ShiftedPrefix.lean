import Artifacts.HinokiSelfCheck.ShiftedSiteImages
import Artifacts.HinokiSelfCheck.ShiftedSiteKernel
import Callers.Hinoki.NovelBasis.LinkedLayout

/-! BEEP prefix windows. CMP and CMOVB select the shorter length for
both slice arguments. The destination still starts at the original RDX
element offset from the pointer loaded from the stack. Only the PCLMUL
map window saves RDI in RBP before reloading RDI. -/
namespace Artifacts.HinokiSelfCheck.ShiftedSites
open Isa Isa.Core Machine Kernels.BinaryField.X86 Callers.Hinoki.ScalarSites
open Callers.Hinoki.NovelBasis.Linked (cmp scale addDst)

theorem prefixMin (x y : W) :
    Op.mux.eval ((Op.borrow 64).eval x y 0) x y = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  have bo : (Op.borrow 64).eval x y 0 = W.ofBool (decide (x.toNat < y.toNat)) := by
    simp [Op.eval,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]
  rw [bo]
  by_cases lt : x.toNat < y.toNat
  · rw [decide_eq_true lt,Nat.min_eq_left (by omega)]
    change x = _
    simp
  · rw [decide_eq_false lt,Nat.min_eq_right (by omega)]
    change y = _
    simp

def prefixArgs (off : W) (s : State) : Args :=
  let src := s.mem.word (s.reg 4 + off) 8 0
  ⟨src,(s.reg 2 <<< (4 : Nat)) + src,
    BitVec.ofNat 64 (min (s.reg 2).toNat (s.reg 1).toNat),s.reg 9 ++ s.reg 8⟩

def prefixLoadAt (save : Bool) : Nat := if save then 14 else 11

structure PrefixLayout (c : Site) (off : W) (save : Bool) (w : Nat) : Prop where
  x : c.image.a64 = false
  atCall : c.offset = prefixLoadAt save + w + 3 + 3
  compare : Scan.Decodes c.image 0 3 (regs (cmp (.reg 2) (.reg 1)))
  cmov : Scan.Decodes c.image 3 4 (regs [(1,.op .mux (.reg Loc.cf) (.reg 2) (.reg 1))])
  shift : Scan.Decodes c.image 7 4 (regs scale [Loc.of])
  preserve : save = true → Scan.Decodes c.image 11 3 (regs [(5,.reg 7)])
  source : Scan.Decodes c.image (prefixLoadAt save) w (read 7 4 off true)
  add : Scan.Decodes c.image (prefixLoadAt save + w) 3 (regs addDst)
  length : Scan.Decodes c.image (prefixLoadAt save + w + 3) 3 (regs [(6,.reg 1)])
  invoke : Scan.Decodes c.image (prefixLoadAt save + w + 3 + 3) 5 (direct c.disp)

def prefixEvents (off : W) (save : Bool) (w : Nat) (s : State) : List Event :=
  let pc := fun (a : Nat) => s.rip + BitVec.ofNat 64 a
  let a := prefixLoadAt save
  [quiet (pc 0), quiet (pc 3), quiet (pc 7)] ++
    (if save then [quiet (pc 11)] else []) ++
    [loadEvent (pc a) (s.reg 4 + off) (prefixArgs off s).src true,
     quiet (pc (a+w)), quiet (pc (a+w+3)), ⟨pc (a+w+3+3),s.reg 4-8,8,true,[]⟩]

set_option maxHeartbeats 900000 in
theorem prefixInvoke {c : Site} {off : W} {save : Bool} {w : Nat}
    (lay : PrefixLayout c off save w) (s : State) (hm : c.image.In s.rip s.mem)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (prefixEvents off save w s) (Invoked c (prefixArgs off s) s) := by
  unfold prefixEvents
  refine Wide.reg (b := s.rip) (s := s) lay.x lay.compare hm (BitVec.add_zero _).symm ?_
  refine Wide.reg (b := s.rip) (s := _) lay.x lay.cmov hm rfl ?_
  refine Wide.reg (b := s.rip) (s := _) lay.x lay.shift hm rfl ?_
  cases save
  case' true => refine Wide.reg (b := s.rip) (s := _) lay.x (lay.preserve rfl) hm rfl ?_
  all_goals
    refine load (b := s.rip) (s := _) lay.x lay.source hm rfl rfl rfl ?_
    refine Wide.reg (b := s.rip) (s := _) lay.x lay.add hm rfl ?_
    refine Wide.reg (b := s.rip) (s := _) lay.x lay.length hm rfl ?_
    refine call (b := s.rip) (s := _) lay.x lay.invoke hm rfl ?_
    refine ⟨?_,rfl,rfl,rfl,prefixMin (s.reg 2) (s.reg 1),rfl,rfl,?_,fun _ => rfl,fun _ => rfl,rfl⟩
    · rw [Site.target,Site.ret,lay.atCall]
    · rw [Site.ret,lay.atCall]; rfl

theorem prefixMapAvxCall {s : State} (h : Safe prefixMapAvx (prefixArgs 0 s) s) :
    Executes prefixMapAvx (prefixArgs 0 s) s (prefixEvents 0 false 4 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixOneAvxCall {s : State} (h : Safe prefixOneAvx (prefixArgs 0 s) s) :
    Executes prefixOneAvx (prefixArgs 0 s) s (prefixEvents 0 false 4 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixManyAvxCall {s : State} (h : Safe prefixManyAvx (prefixArgs 16 s) s) :
    Executes prefixManyAvx (prefixArgs 16 s) s (prefixEvents 16 false 5 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixInterAvxCall {s : State} (h : Safe prefixInterAvx (prefixArgs 0 s) s) :
    Executes prefixInterAvx (prefixArgs 0 s) s (prefixEvents 0 false 4 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixMapPclCall {s : State} (h : Safe prefixMapPcl (prefixArgs 0 s) s) :
    Executes prefixMapPcl (prefixArgs 0 s) s (prefixEvents 0 true 4 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixOnePclCall {s : State} (h : Safe prefixOnePcl (prefixArgs 0 s) s) :
    Executes prefixOnePcl (prefixArgs 0 s) s (prefixEvents 0 false 4 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixManyPclCall {s : State} (h : Safe prefixManyPcl (prefixArgs 24 s) s) :
    Executes prefixManyPcl (prefixArgs 24 s) s (prefixEvents 24 false 5 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

theorem prefixInterPclCall {s : State} (h : Safe prefixInterPcl (prefixArgs 64 s) s) :
    Executes prefixInterPcl (prefixArgs 64 s) s (prefixEvents 64 false 5 s) := by
  apply execute h
  apply prefixInvoke _ s h.block
  constructor <;> decide +kernel

end Artifacts.HinokiSelfCheck.ShiftedSites
