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

end Hinoki.Libc
