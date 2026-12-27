import Hinoki.Load

/-! A loaded zero weight skips the coordinate loop. On both exits keep the
registers needed for the subsequent weight update. -/
namespace Hinoki.Branch
open Isa Isa.Core Machine

private def bits := E.or (.reg 9) (.reg 6)
private theorem mov : decode Kernel.image 0xae = some (regs [(9,.reg 7)], 3) := by decide +kernel
private theorem combine : decode Kernel.image 0xb1 = some (regs
    ((9,bits) :: X86.logicFlags 64 bits), 3) := by decide +kernel
private theorem je : decode Kernel.image 0xb4 =
    some ({ next := .branch (.reg .zf) (.add .next (.c 0xffffffffffffffba)) }, 2) := by
  decide +kernel

def events (base : W) := [quiet (base+0xae), quiet (base+0xb1), quiet (base+0xb4)]

private theorem zero (lo hi : W) : (lo ||| hi = 0) ↔ hi ++ lo = 0#128 := by
  rw [BitVec.toNat_eq, BitVec.toNat_eq (x := hi ++ lo), BitVec.toNat_or,
    BitVec.toNat_append, Nat.shiftLeft_eq]
  change lo.toNat ||| hi.toNat = 0 ↔ hi.toNat * 2^64 ||| lo.toNat = 0
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
  omega

def exitPC (base : W) (w : BitVec 128) := if w = 0 then base+0x70 else base+0xb6

private theorem branchPC (base lo hi : W) :
    (if W.ofBool (decide (lo ||| hi = 0)) = 0 then base+0xb6
     else base+0xb6+0xffffffffffffffba) = exitPC base (hi ++ lo) := by
  unfold exitPC W.ofBool
  rw [BitVec.add_assoc, show (0xb6 : W) + 0xffffffffffffffba = 0x70 by decide]
  by_cases z : lo ||| hi = 0
  · erw [decide_eq_true z, ite_eq_left ((zero _ _).mp z)]; rfl
  · erw [decide_eq_false z, ite_eq_right (mt (zero _ _).mpr z)]; rfl

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xae) :
    ∃ t, runM X86.fetch .standard 3 u s = some (t, events base) ∧
      t.rip = exitPC base (s.reg 6 ++ s.reg 7) ∧ t.mem = s.mem ∧
      ∀ r : Loc, r ∉ [9, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r := by
  change Runs s u (events base) fun t =>
    t.rip = exitPC base (s.reg 6 ++ s.reg 7) ∧ t.mem = s.mem ∧
    ∀ r : Loc, r ∉ [9, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r
  unfold events
  rw [← pc]
  apply regStep rfl mov hm pc
  refine regStep (base := base) rfl combine ?_ ?_ ?_
  · exact hm
  · rfl
  let mid := update (update s (base+0xb1) (u 0) [(9,.reg 7)] []) (base+0xb4) (u 1)
    ((9,bits) :: X86.logicFlags 64 bits) []
  let t := {mid with rip := if W.ofBool (decide (s.reg 7 ||| s.reg 6 = 0)) = 0 then base+0xb6
      else base+0xb6+0xffffffffffffffba}
  apply cons (t := t)
  · have h : Kernel.image.In base mid.mem := hm
    erw [stepAt rfl je h rfl]
    rfl
  refine ⟨t, rfl, branchPC _ _ _, rfl, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h9,cf,zf,sf,ofl⟩ := h
  simp only [t, mid, update, X86.logicFlags, X86.zs, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, setAll, h9, cf, zf, sf, ofl, ite_false]

end Hinoki.Branch
