import Hinoki.Branch

/-! The loop tail at +0x70. Both the zero path and the coordinate loop arrive
here with RDX still holding the old index and R8 still its byte offset. -/
namespace Hinoki.Advance
open Isa Isa.Core Machine

private def incSet : List (Loc × E) :=
  let v := E.add (.reg 2) (.c 1)
  [(2,v), (.of, .op (.ovfAdd 64) (.reg 2) (.c 1) (.c 0))] ++ X86.zs 64 v

private def cmpSet := X86.subFlags 64 (.reg 2) (.c 128) (.c 0) (.sub (.reg 2) (.c 128))

private theorem inc : decode Kernel.image 0x70 = some (regs incSet, 3) := by decide +kernel
private theorem cmp : decode Kernel.image 0x95 = some (regs cmpSet, 7) := by decide +kernel
private theorem je : decode Kernel.image 0x9c = some
    ({ next := .branch (.reg .zf) (.add .next (.c 0xffffffffffffffa2)) }, 2) := by decide +kernel

def exitPC (base : W) (i : Fin 128) :=
  if i.val + 1 = 128 then base + 0x40 else base + 0x9e

private theorem branchPC (base : W) (i : Fin 128) :
    (if W.ofBool (decide (BitVec.ofNat 64 (i.val+1) - 128 = 0)) = 0 then base+0x9e
     else base+0x9e+0xffffffffffffffa2) = exitPC base i := by
  have eq : BitVec.ofNat 64 (i.val+1) - 128 = 0 ↔ i.val+1 = 128 := by
    rw [BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (128 : W).toNat = 128 by rfl, show (0 : W).toNat = 0 by rfl]
    omega
  unfold exitPC W.ofBool
  rw [BitVec.add_assoc, show (0x9e : W) + 0xffffffffffffffa2 = 0x40 by decide]
  by_cases h : i.val + 1 = 128
  · rw [decide_eq_true (eq.mpr h), ite_eq_left h]; rfl
  · rw [decide_eq_false (mt eq.mp h), ite_eq_right h]; rfl

private theorem finish (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x95)
    (idx : s.reg 2 = BitVec.ofNat 64 (i.val+1)) :
    ∃ t, runM X86.fetch .standard 2 u s = some (t, [quiet (base+0x95), quiet (base+0x9c)]) ∧
      t.rip = exitPC base i ∧ t.mem = s.mem ∧
      ∀ r : Loc, r ∉ [Loc.cf, Loc.zf, Loc.sf, Loc.of] → t.reg r = s.reg r := by
  let mid := update s (base+0x9c) (u 0) cmpSet []
  let t := {mid with rip := exitPC base i}
  refine ⟨t, Link.runM_cons (s1 := mid) ?_ (Link.runM_cons (s1 := t) ?_ rfl), rfl, rfl, ?_⟩
  · rw [stepAt rfl cmp hm pc]
    change some (mid, quiet s.rip) = _
    rw [pc]
  · have hm' : Kernel.image.In base mid.mem := hm
    rw [stepAt rfl je hm' rfl]
    change some (State.mk mid.reg mid.mem (
      if W.ofBool (decide (s.reg 2 - 128 = 0)) = 0 then base+0x9e
      else base+0x9e+0xffffffffffffffa2), quiet (base+0x9c)) = _
    rw [idx, branchPC]
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨cf,zf,sf,ofl⟩ := h
    simp only [t, mid, update, cmpSet, X86.subFlags, X86.zs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, setAll, cf, zf, sf, ofl, ite_false]

private theorem leafMapped {base : W} {m : Mem} (h : Kernel.image.In base m) :
    image.In (base+0x73) m := by
  intro k b hk
  have lt : k < code.length := (List.getElem?_eq_some_iff.mp hk).1
  change code[k]? = some b at hk
  have w : ((Kernel.code.drop 0x73).take code.length)[k]? = some b := by
    rw [Kernel.update_bytes]; exact hk
  rw [List.getElem?_take, ite_eq_left lt, List.getElem?_drop] at w
  erw [Link.at_add]
  exact h _ _ w

def events (base p : W) :=
  quiet (base+0x70) :: (trace (base+0x73) p ++ [quiet (base+0x95), quiet (base+0x9c)])

structure Post (s t : State) (base : W) (i : Fin 128) : Prop where
  pc : t.rip = exitPC base i
  index : t.reg 2 = BitVec.ofNat 64 (i.val+1)
  registers : ∀ r : Loc, r ∉ [2,6,7,8,9,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r
  row : ∀ j, weight t.mem (s.reg 4) j = if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
      else weight s.mem (s.reg 4) j
  frame : ∀ a, ¬ Within a (address (s.reg 4) i) 16 → t.mem a = s.mem a
  mapped : Kernel.image.In base t.mem

theorem correct (s : State) (u : Choices) (base : W) (i : Fin 128)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x70)
    (fits : base.toNat + 372 ≤ 2^64)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (sep : Apart base 372 (s.reg 4) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i) :
    ∃ t, runM X86.fetch .standard 12 u s = some (t, events base (address (s.reg 4) i)) ∧
      Post s t base i := by
  let mid := update s (base+0x73) (u 0) incSet []
  have h1 : stepM X86.fetch .standard (u 0) s = some (mid, quiet (base+0x70)) := by
    rw [stepAt rfl inc hm pc]
    change some (mid, quiet s.rip) = _
    rw [pc]
  have addr : (base+0x73).toNat = base.toNat + 115 := by
    rw [BitVec.toNat_add, show (0x73 : W).toNat = 115 by rfl]; omega
  have atLeaf : image.At (fun _ => True) mid.rip :=
    ⟨by change (base+0x73).toNat + 34 ≤ 2^64; omega, trivial⟩
  have sepLeaf : Apart mid.rip code.length (mid.reg 4) 2048 := by
    change Apart (base+0x73) 34 (s.reg 4) 2048
    unfold Apart at *; omega
  obtain ⟨v, run, result, sp, row⟩ :=
    update_weight mid (fun j => u (j+1)) i (leafMapped hm) atLeaf stack sepLeaf scaled loaded
  have slotEq : slot mid = address (s.reg 4) i := by
    change s.reg 8 + s.reg 4 = _
    rw [scaled, BitVec.add_comm]; rfl
  have frame : ∀ a, ¬ Within a (address (s.reg 4) i) 16 → v.mem a = s.mem a :=
    slotEq ▸ result.frame
  have still : Kernel.image.In base v.mem := by
    intro k b hk
    have lt : k < Kernel.code.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [Kernel.layout.1] at lt
    refine (frame _ ?_).trans (hm k b hk)
    unfold Within address
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold Apart at sep
    omega
  have next : v.reg 2 = BitVec.ofNat 64 (i.val+1) := by
    rw [result.registers 2 (by decide)]
    change s.reg 2 + 1 = _
    rw [idx, BitVec.ofNat_add]; rfl
  have endPC : v.rip = base + 0x95 := by
    rw [result.exitPC]
    change base + 0x73 + 34 = _
    rw [BitVec.add_assoc]; rfl
  obtain ⟨t, last, exit, mem, reg⟩ := finish v (fun j => u (j+9+1)) base i still endPC next
  refine ⟨t, Link.runM_cons h1 (Link.runM_append run last), exit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg 2 (by decide), next]
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h2,h6,h7,h8,h9,cf,zf,sf,ofl⟩ := h
    rw [reg r (by simp [cf,zf,sf,ofl]), result.registers r (by simp [h6,h7,h8,h9,cf,zf,sf,ofl])]
    simp only [mid, incSet, update, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, X86.zs, setAll, h2, zf, sf, ofl, ite_false]
  · rw [mem]
    rw [sp] at row
    exact row
  · rw [mem]; exact frame
  · rw [mem]; exact still

end Hinoki.Advance
