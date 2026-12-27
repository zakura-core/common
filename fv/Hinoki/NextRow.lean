import Hinoki.Kernel

/-! The outer row counter is a byte offset into the slice array.
The last increment exits directly to the epilogue. -/
namespace Hinoki.NextRow
open Isa Isa.Core Machine

private def addSet : List (Loc × E) :=
  let v := E.add (.reg 0) (.c 16)
  (0,v) :: X86.addFlags 64 (.reg 0) (.c 16) (.c 0) v

private def cmpSet := X86.subFlags 64 (.reg 0) (.c 2048) (.c 0) (.sub (.reg 0) (.c 2048))

private theorem add : decode Kernel.image 0x40 = some (regs addSet, 4) := by decide +kernel
private theorem cmp : decode Kernel.image 0x44 = some (regs cmpSet, 6) := by decide +kernel
private theorem je : decode Kernel.image 0x4a = some
    ({ next := .branch (.reg .zf) (.add .next (.c 0x113)) }, 6) := by decide +kernel

def events (base : W) := [quiet (base+0x40), quiet (base+0x44), quiet (base+0x4a)]
def exitPC (base : W) (i : Fin 128) :=
  if i.val + 1 = 128 then base + 0x163 else base + 0x50

private theorem branchPC (base : W) (i : Fin 128) :
    (if W.ofBool (decide (BitVec.ofNat 64 (16*(i.val+1)) - 2048 = 0)) = 0 then base+0x50
     else base+0x50+0x113) = exitPC base i := by
  have eq : BitVec.ofNat 64 (16*(i.val+1)) - 2048 = 0 ↔ i.val+1 = 128 := by
    rw [BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (2048 : W).toNat = 2048 by rfl, show (0 : W).toNat = 0 by rfl]
    omega
  unfold exitPC W.ofBool
  rw [BitVec.add_assoc, show (0x50 : W) + 0x113 = 0x163 by decide]
  by_cases h : i.val + 1 = 128
  · rw [decide_eq_true (eq.mpr h), ite_eq_left h]; rfl
  · rw [decide_eq_false (mt eq.mp h), ite_eq_right h]; rfl

theorem correct (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x40)
    (idx : s.reg 0 = BitVec.ofNat 64 (16*i.val)) :
    ∃ t, runM X86.fetch .standard 3 u s = some (t, events base) ∧
      t.rip = exitPC base i ∧ t.mem = s.mem ∧
      t.reg 0 = BitVec.ofNat 64 (16*(i.val+1)) ∧
      ∀ r : Loc, r ∉ [0, Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r := by
  let a := update s (base+0x44) (u 0) addSet []
  let b := update a (base+0x4a) (u 1) cmpSet []
  let t := {b with rip := exitPC base i}
  have index : a.reg 0 = BitVec.ofNat 64 (16*(i.val+1)) := by
    change s.reg 0 + 16 = _
    rw [idx, Nat.mul_add, BitVec.ofNat_add]; rfl
  refine ⟨t, Link.runM_cons (s1 := a) ?_ (Link.runM_cons (s1 := b) ?_
    (Link.runM_cons (s1 := t) ?_ rfl)), rfl, rfl, index, ?_⟩
  · rw [stepAt rfl add hm pc]
    change some (a, quiet s.rip) = _
    rw [pc]
  · have ha : Kernel.image.In base a.mem := hm
    rw [stepAt rfl cmp ha rfl]; rfl
  · have hb : Kernel.image.In base b.mem := hm
    rw [stepAt rfl je hb rfl]
    change some (State.mk b.reg b.mem (
      if W.ofBool (decide (a.reg 0 - 2048 = 0)) = 0 then base+0x50
      else base+0x50+0x113), quiet (base+0x4a)) = _
    rw [index, branchPC]
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h0,cf,zf,sf,ofl⟩ := h
    simp only [t, b, a, update, addSet, cmpSet, X86.addFlags, X86.subFlags, X86.zs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, setAll,
      h0, cf, zf, sf, ofl, ite_false]

end Hinoki.NextRow
