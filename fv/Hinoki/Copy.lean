import Hinoki.Prologue
import Hinoki.Row

/-! A proposed external contract for the memory-indirect call at +0x1e.
It covers the call instruction, dynamic binding, copy and return together.
No semantics or trace for that interval are inferred from the ELF check. -/
namespace Hinoki.Copy
open Isa Isa.Core Machine

/-- Scratch covers the return-address push and any stack used by the callee.
Only the destination and this scratch space may change. -/
structure Post (base : W) (scratch : Nat) (v w : State) : Prop where
  pc : w.rip = base + 0x24
  sp : w.reg 4 = v.reg 4
  saved : ∀ r, r ∈ calleeSaved → w.reg r = v.reg r
  copied : ∀ j : Nat, j < 2048 →
    w.mem (v.reg 7 + BitVec.ofNat 64 j) = v.mem (v.reg 6 + BitVec.ofNat 64 j)
  frame : ∀ a, ¬ Within a (v.reg 7) 2048 → ¬ Within a (v.reg 4 - BitVec.ofNat 64 scratch) scratch →
    w.mem a = v.mem a

private theorem offset (p : W) (j : Nat) (h : j < 2048) (fits : p.toNat + 2048 ≤ 2^64) :
    (p + BitVec.ofNat 64 j).toNat = p.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Exhibit a post-state for any non-wrapping destination, independently
of the source contents. This checks consistency, not the libc implementation. -/
theorem possible (base : W) (scratch : Nat) (v : State)
    (fits : (v.reg 7).toNat + 2048 ≤ 2^64) : ∃ w, Post base scratch v w := by
  let m : Mem := fun a => if a.toNat - (v.reg 7).toNat < 2048 ∧ (v.reg 7).toNat ≤ a.toNat then
    v.mem (v.reg 6 + BitVec.ofNat 64 (a.toNat - (v.reg 7).toNat)) else v.mem a
  refine ⟨⟨v.reg, m, base+0x24⟩, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro j hj
    change m _ = _
    simp only [m, offset _ j hj fits, Nat.add_sub_cancel_left, hj, Nat.le_add_right, and_self, ite_true]
  · intro a h _
    change m a = _
    unfold m
    unfold Within at h
    rw [ite_eq_right (by omega)]

variable {base : W} {s v w : State} {scratch : Nat}

theorem source (pro : Prologue.Post s v base) (post : Post base scratch v w)
    (stack : 2088 ≤ (s.reg 4).toNat) (fits : (s.reg 6).toNat + 2048 ≤ 2^64)
    (sep : Apart (s.reg 6) 2048 (s.reg 4 - 2088) 2088) (i : Fin 128) :
    weight w.mem (w.reg 4) i = weight s.mem (s.reg 6) i := by
  have word (k : Nat) :
      w.mem.word (address (v.reg 7) i) 16 k = s.mem.word (address (s.reg 6) i) 16 k := by
    apply Abi.word_congr
    intro j hj hk
    unfold address
    rw [Abi.add_ofNat, Abi.add_ofNat, post.copied _ (by omega), pro.src]
    apply pro.frame
    rw [Within, offset _ _ (by omega) fits, BitVec.toNat_sub]
    unfold Apart at sep
    rw [BitVec.toNat_sub] at sep
    change (s.reg 6).toNat + 2048 ≤ (2^64 - 2088 + (s.reg 4).toNat) % 2^64 ∨
      (2^64 - 2088 + (s.reg 4).toNat) % 2^64 + 2088 ≤ (s.reg 6).toNat at sep
    rw [show (40 : W).toNat = 40 by rfl]
    omega
  rw [weight, post.sp, ← pro.dst, word, word]; rfl

/-- The full stack footprint extends down from the incoming RSP. -/
def floor (s : State) (scratch : Nat) := s.reg 4 - 2088 - BitVec.ofNat 64 scratch

theorem floor_nat (stack : scratch + 2088 ≤ (s.reg 4).toNat) :
    (floor s scratch).toNat = (s.reg 4).toNat - (scratch + 2088) := by
  rw [floor, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (2088 : W).toNat = 2088 by rfl]; omega

theorem outside (pro : Prologue.Post s v base) (post : Post base scratch v w)
    (stack : scratch + 2088 ≤ (s.reg 4).toNat) (a : W)
    (h : ¬ Within a (floor s scratch) (scratch+2088)) : w.mem a = s.mem a := by
  rw [Within, floor_nat stack] at h
  refine (post.frame a ?_ ?_).trans (pro.frame a ?_)
  · rw [pro.dst, pro.sp, Within, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
    omega
  · rw [pro.sp]
    change ¬ Within a (floor s scratch) scratch
    rw [Within, floor_nat stack]
    omega
  · rw [Within, BitVec.toNat_sub, show (40 : W).toNat = 40 by rfl]
    omega

theorem savedWord (pro : Prologue.Post s v base) (post : Post base scratch v w)
    (stack : scratch + 2088 ≤ (s.reg 4).toNat) (ret : (s.reg 4).toNat + 8 ≤ 2^64)
    (k : Nat) (hk : k ≤ 40) :
    w.mem.word (s.reg 4 - BitVec.ofNat 64 k) 8 0 =
      v.mem.word (s.reg 4 - BitVec.ofNat 64 k) 8 0 := by
  apply Abi.word_congr
  intro j hj _
  have atByte : (s.reg 4 - BitVec.ofNat 64 k + BitVec.ofNat 64 (8*0+j)).toNat =
      (s.reg 4).toNat - k + j := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  apply post.frame
  · rw [pro.dst, pro.sp, Within, atByte, BitVec.toNat_sub, show (2088 : W).toNat = 2088 by rfl]
    omega
  · rw [pro.sp, Within, atByte, ← show floor s scratch = s.reg 4 - 2088 - BitVec.ofNat 64 scratch from rfl, floor_nat stack]
    omega

theorem returnWord (pro : Prologue.Post s v base) (post : Post base scratch v w)
    (stack : scratch + 2088 ≤ (s.reg 4).toNat) (ret : (s.reg 4).toNat + 8 ≤ 2^64) :
    w.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  apply Abi.word_congr
  intro j hj _
  apply outside pro post stack
  rw [Within, floor_nat stack, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Hinoki.Copy
