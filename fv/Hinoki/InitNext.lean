import Hinoki.ReducePrefix
import Machine.ScanStep

/-! Finish one initialized lane. RCX counts elements, R9 counts bytes. -/
namespace Hinoki.InitNext
open Isa Isa.Core Machine
set_option maxRecDepth 5000

private def inc :=
  let x := E.add (.reg 1) (.c 1)
  (1,x) :: (.of, E.op (.ovfAdd 64) (.reg 1) (.c 1) (.c 0)) :: X86.zs 64 x
private def bump :=
  let x := E.add (.reg 9) (.c 16)
  (9,x) :: X86.addFlags 64 (.reg 9) (.c 16) (.c 0) x
private def check := X86.subFlags 64 (.reg 1) (.c 128) (.c 0) (.sub (.reg 1) (.c 128))
private def jump : Micro :=
  { next := .branch (.op1 .eqz (.reg .zf)) (.add .next (.c 0xffffffffffffff0e)) }

private theorem count : Scan.Decodes ReducePrefix.image 0x18e 3 (regs inc) := by decide +kernel
private theorem scale : Scan.Decodes ReducePrefix.image 0x191 4 (regs bump) := by decide +kernel
private theorem cmp : Scan.Decodes ReducePrefix.image 0x195 7 (regs check) := by decide +kernel
private theorem jne : Scan.Decodes ReducePrefix.image 0x19c 6 jump := by decide +kernel

def events (b : W) :=
  [quiet (b+0x18e), quiet (b+0x191), quiet (b+0x195), quiet (b+0x19c)]

def atIndex (b : W) (n : Nat) := if n = 128 then b+0x1a2 else b+0xb0

structure Post (b : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = atIndex b (i.val+1)
  idx : t.reg 1 = BitVec.ofNat 64 (i.val+1)
  scaled : t.reg 9 = BitVec.ofNat 64 (16*(i.val+1))
  mem : t.mem = s.mem
  kept : ∀ r : Loc, r ∉ [1,9,Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (b : W) (i : Fin 128)
    (hm : ReducePrefix.image.In b s.mem) (pc : s.rip = b+0x18e)
    (idx : s.reg 1 = BitVec.ofNat 64 i.val) (scaled : s.reg 9 = BitVec.ofNat 64 (16*i.val)) :
    ∃ t, Scan.run bmi1 4 u s = some (t,events b) ∧ Post b s t i := by
  let v := update s (b+0x191) (u 0) inc []
  let w := update v (b+0x195) (u 1) bump []
  let x := update w (b+0x19c) (u 2) check []
  let t := {x with rip := atIndex b (i.val+1)}
  have one : Scan.step bmi1 (u 0) s = some (v,[quiet (b+0x18e)]) := by
    refine Scan.atOffset bmi1 rfl count hm pc ?_
    change some (v, quiet s.rip) = _
    rw [pc]
  have two : Scan.step bmi1 (u 1) v = some (w,[quiet (b+0x191)]) :=
    Scan.atOffset bmi1 rfl scale (base := b) hm rfl rfl
  have three : Scan.step bmi1 (u 2) w = some (x,[quiet (b+0x195)]) :=
    Scan.atOffset bmi1 rfl cmp (base := b) hm rfl rfl
  have next : w.reg 1 = BitVec.ofNat 64 (i.val+1) := by
    change s.reg 1 + 1 = _
    rw [idx, BitVec.ofNat_add]; rfl
  have four : Scan.step bmi1 (u 3) x = some (t,[quiet (b+0x19c)]) := by
    refine Scan.atOffset bmi1 rfl jne (base := b) hm rfl ?_
    change some ((⟨x.reg, x.mem, if W.ofBool (decide (W.ofBool (decide
      (w.reg 1 - 128 = 0)) = 0)) = 0 then b+0x1a2 else b+0x1a2+0xffffffffffffff0e⟩ : State),
      quiet (b+0x19c)) = _
    have eq : w.reg 1 - 128 = 0 ↔ i.val+1 = 128 := by
      rw [next, BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
        show (128 : W).toNat = 128 by rfl, show (0 : W).toNat = 0 by rfl]
      omega
    rw [BitVec.add_assoc, show (0x1a2 : W) + 0xffffffffffffff0e = 0xb0 by rfl]
    unfold t atIndex
    by_cases h : i.val+1 = 128
    · rw [decide_eq_true (eq.mpr h), ite_eq_left h]; rfl
    · rw [decide_eq_false (mt eq.mp h), ite_eq_right h]; rfl
  have same : t.reg 1 = w.reg 1 := by
    simp [t,x,update,check,X86.subFlags,X86.zs,setAll,Loc.cf,Loc.zf,Loc.sf,Loc.of]
  refine ⟨t, ?_, rfl, same.trans next, ?_, rfl, ?_⟩
  · rw [Scan.run, one]
    simp only [bind, Option.bind, Scan.run, two, three, four, pure]
    rfl
  · change s.reg 9 + 16 = _
    rw [scaled, Nat.mul_add, BitVec.ofNat_add]; rfl
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h1,h9,cf,ofl,zf,sf⟩ := h
    simp only [t,x,w,v,update,inc,bump,check,X86.zs,X86.addFlags,X86.subFlags,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,setAll,h1,h9,cf,ofl,zf,sf,ite_false]

end Hinoki.InitNext
