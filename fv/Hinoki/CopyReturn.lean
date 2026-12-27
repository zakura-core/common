import Hinoki.Libc
import Hinoki.Call
import Hinoki.Copy

/-! Connect a return satisfying the common external contract to the
register and memory layout required by this kernel. -/
namespace Hinoki.CopyReturn
open Isa Isa.Core Machine
variable {base target : W} {scratch : Nat} {s v c w : State}

theorem compose (p : Prologue.Post s v base) (call : Call.Post base target v c)
    (ret : Libc.Post scratch c w) (push : 8 ≤ scratch)
    (st : scratch + 2088 ≤ (s.reg 4).toNat)
    (src : Apart (s.reg 6) 2048 (Copy.floor s scratch) (scratch+2088))
    (fits : (s.reg 6).toNat + 2048 ≤ 2^64) :
    Copy.Post base scratch v w := by
  have sp : (v.reg 4 - 8).toNat = (s.reg 4).toNat - 2096 := by
    rw [p.sp, BitVec.toNat_sub, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl,
      show (8 : W).toNat = 8 by rfl]; omega
  have bottom : c.reg 4 - BitVec.ofNat 64 (scratch-8) = Copy.floor s scratch := by
    rw [call.sp, p.sp, Copy.floor, BitVec.sub_sub, ← show BitVec.ofNat 64 8 = 8 by rfl,
      ← BitVec.ofNat_add, show 8+(scratch-8) = scratch by omega]
  have size : (c.reg 2).toNat = 2048 := by rw [call.regs 2 (by decide), p.count]; rfl
  refine ⟨ret.pc.trans call.ret, ?_, ?_, ?_, ?_⟩
  · rw [ret.sp, call.sp, BitVec.sub_add_cancel]
  · intro r hr
    exact (ret.saved r hr).trans (call.regs r fun eq =>
      (show (4 : Loc) ∉ calleeSaved by decide) (eq ▸ hr))
  · intro j hj
    have copy := ret.copied j (by omega)
    rw [call.regs 7 (by decide), call.regs 6 (by decide)] at copy
    refine copy.trans (call.frame _ ?_)
    rw [p.src, Within, Copy.offset _ j hj fits, sp]
    rw [Apart, Copy.floor_nat st] at src
    omega
  · intro a dst free
    rw [p.sp, ← show Copy.floor s scratch = s.reg 4 - 2088 - BitVec.ofNat 64 scratch from rfl,
      Within, Copy.floor_nat st] at free
    refine (ret.frame a ?_ ?_).trans (call.frame a ?_)
    · rw [size, call.regs 7 (by decide)]; exact dst
    · rw [bottom, Within, Copy.floor_nat st]; omega
    · rw [Within, sp]
      intro h
      apply free
      refine ⟨Nat.le_trans (Nat.sub_le_sub_left (show 2096 ≤ scratch + 2088 by omega) _) h.1, ?_⟩
      have sub : (s.reg 4).toNat - (scratch + 2088) + scratch = (s.reg 4).toNat - 2088 := by omega
      rw [sub]
      omega

end Hinoki.CopyReturn
