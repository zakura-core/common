import Hinoki.Call
import Hinoki.Copy

/-! The external routine starts with the return address already on the stack.
Its contract permits stack writes below that word. The scratch budget for
the caller includes the eight bytes of the word itself. -/
namespace Hinoki.Libc
open Isa Isa.Core Machine

structure Args (target : W) (scratch : Nat) (c : State) : Prop where
  pc : c.rip = target
  count : c.reg 2 = 2048
  align : (c.reg 4).toNat % 16 = 8
  room : scratch - 8 ≤ (c.reg 4).toNat
  dstFits : (c.reg 7).toNat + 2048 ≤ 2^64
  srcFits : (c.reg 6).toNat + 2048 ≤ 2^64
  separate : Apart (c.reg 7) 2048 (c.reg 6) 2048
  above : c.reg 7 = c.reg 4 + 8

/-- Contract from libc entry through its return. No kernel base or expected
continuation is passed in. Both the address and length come from c. -/
structure Post (scratch : Nat) (c w : State) : Prop where
  pc : w.rip = c.mem.word (c.reg 4) 8 0
  sp : w.reg 4 = c.reg 4 + 8
  saved : ∀ r, r ∈ calleeSaved → w.reg r = c.reg r
  copied : ∀ j : Nat, j < (c.reg 2).toNat →
    w.mem (c.reg 7 + BitVec.ofNat 64 j) = c.mem (c.reg 6 + BitVec.ofNat 64 j)
  frame : ∀ a, ¬ Within a (c.reg 7) (c.reg 2).toNat →
    ¬ Within a (c.reg 4 - BitVec.ofNat 64 (scratch-8)) (scratch-8) → w.mem a = c.mem a

variable {base target : W} {scratch : Nat} {s v c w : State}

theorem possible (h : Args target scratch c) : ∃ w, Post scratch c w := by
  let m : Mem := fun a => if a.toNat - (c.reg 7).toNat < 2048 ∧ (c.reg 7).toNat ≤ a.toNat then
    c.mem (c.reg 6 + BitVec.ofNat 64 (a.toNat - (c.reg 7).toNat)) else c.mem a
  let reg := fun r : Loc => if r = 4 then c.reg 4 + 8 else c.reg r
  refine ⟨⟨reg,m,c.mem.word (c.reg 4) 8 0⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro r hr
    have ne : r ≠ 4 := fun eq => (show (4 : Loc) ∉ calleeSaved by decide) (eq ▸ hr)
    exact ite_eq_right ne
  · intro j hj
    rw [h.count, show (2048 : W).toNat = 2048 by rfl] at hj
    have addr := Copy.offset _ j hj h.dstFits
    change m _ = _
    simp only [m, addr, Nat.add_sub_cancel_left, hj, Nat.le_add_right, and_self, ite_true]
  · intro a out _
    rw [Within, h.count, show (2048 : W).toNat = 2048 by rfl] at out
    change m a = _
    unfold m
    rw [ite_eq_right (by omega)]

theorem compose (p : Prologue.Post s v base) (call : Call.Post base target v c)
    (ret : Post scratch c w) (push : 8 ≤ scratch)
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

end Hinoki.Libc
