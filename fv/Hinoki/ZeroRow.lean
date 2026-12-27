import Hinoki.Iteration

/-! When all remaining weights are zero, the set-bit loop is never entered.
The machine still writes the stack. Recover byte equality as well as the
exact trace of those writes. -/
namespace Hinoki.ZeroRow
open Isa Isa.Core Machine

private theorem limbs {x y a b : W} (h : x ++ y = a ++ b) : x = a ∧ y = b := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e := congrArg (fun v : BitVec 128 => v.getLsbD (i+64)) h
    simp only [BitVec.getLsbD_append, ite_eq_right (show ¬ i+64 < 64 by omega),
      Nat.add_sub_cancel] at e
    exact e
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e := congrArg (fun v : BitVec 128 => v.getLsbD i) h
    simpa only [BitVec.getLsbD_append, ite_eq_left hi] using e

private theorem unchanged {s t : State} {base : W} {i : Fin 128}
    (post : Advance.Post s t base i) (z : weight s.mem (s.reg 4) i = 0) : t.mem = s.mem := by
  have eq := post.row i
  rw [ite_eq_left rfl, z, show Spec.F128.mulByX 0 = 0 by decide, ← z] at eq
  obtain ⟨hi,lo⟩ := limbs eq
  funext a
  by_cases h : Within a (address (s.reg 4) i) 16
  · let p := address (s.reg 4) i
    let d := a.toNat - p.toNat
    have r : p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 16 := h
    have atByte : a = p + BitVec.ofNat 64 d := by
      rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold d
      omega
    have small : d < 16 := by unfold d; omega
    rw [atByte]
    by_cases low : d < 8
    · rw [show d = 8 * 0 + d by omega, Abi.word_byte t.mem p 16 0 d low (by omega), Abi.word_byte s.mem p 16 0 d low (by omega), lo]
    · have offset : d = 8 * 1 + (d - 8) := by omega
      rw [offset, Abi.word_byte t.mem p 16 1 (d-8) (by omega) (by omega),
        Abi.word_byte s.mem p 16 1 (d-8) (by omega) (by omega), hi]
  · exact post.frame a h

def events (base sp : W) : Nat → List Event
  | 0 => []
  | n+1 => Iteration.zeroEvents base (sp + BitVec.ofNat 64 (16 * (128 - (n+1)))) ++
      events base sp n

theorem suffix (n : Nat) (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x9e)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (count : 0 < n ∧ n ≤ 128)
    (idx : s.reg 2 = BitVec.ofNat 64 (128-n))
    (z : ∀ i : Fin 128, 128-n ≤ i.val → weight s.mem (s.reg 4) i = 0) :
    ∃ t, runM X86.fetch .standard (19*n) u s = some (t, events base (s.reg 4) n) ∧
      t.rip = base + 0x40 ∧ t.reg 2 = 128 ∧ t.mem = s.mem ∧
      ∀ r : Loc, r ∉ [2,6,7,8,9,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r := by
  induction n generalizing s u with
  | zero => omega
  | succ n ih =>
    let i : Fin 128 := ⟨128-(n+1), by omega⟩
    obtain ⟨v, run, post⟩ := Iteration.zero s u base i hm pc fits stack sep idx (z i (by exact Nat.le_refl _))
    have mem := unchanged post (z i (by exact Nat.le_refl _))
    have sp := post.registers 4 (by decide)
    have next : i.val + 1 = 128-n := by simp only [i]; omega
    have ip := post.pc
    have ix := post.index
    rw [Advance.exitPC, next] at ip
    rw [next] at ix
    rw [events]
    by_cases last : n = 0
    · subst n
      rw [ite_eq_left rfl] at ip
      rw [events, List.append_nil]
      exact ⟨v, run, ip, ix, mem, post.registers⟩
    · rw [ite_eq_right (by omega)] at ip
      obtain ⟨t, rest, exit, finalIdx, same, regs⟩ := ih v (fun j => u (j+19)) post.mapped ip
        (by rw [sp]; exact stack) (by rw [sp]; exact sep) (by omega) ix
        (by rw [mem, sp]; intro j hj; exact z j (by omega))
      rw [sp] at rest
      rw [show 19*(n+1) = 19+19*n by omega]
      exact ⟨t, Link.runM_append run rest, exit, finalIdx, same.trans mem,
        fun r h => (regs r h).trans (post.registers r h)⟩

end Hinoki.ZeroRow
