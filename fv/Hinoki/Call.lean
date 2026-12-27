import Hinoki.Prologue

/-! At +0x1e the linked FF 15 instruction reads an eight-byte target
through the GOT and pushes the address of the next instruction. The loader
supplies the value in that slot. Neither operation runs any libc code. -/
namespace Hinoki.Call
open Isa Isa.Core Machine

def slot (base : W) := base + 0x20dda8

def events (base sp target : W) :=
  [Indirect.readTarget (base+0x1e) (slot base) target, Prologue.store (base+0x1e) (sp-8)]

structure Post (base target : W) (v c : State) : Prop where
  pc : c.rip = target
  sp : c.reg 4 = v.reg 4 - 8
  ret : c.mem.word (c.reg 4) 8 0 = base + 0x24
  regs : ∀ r : Loc, r ≠ 4 → c.reg r = v.reg r
  frame : ∀ a, ¬ Within a (v.reg 4 - 8) 8 → c.mem a = v.mem a

private def window := (Kernel.code.drop 0x1e).take 15

theorem decode : X86.decode window = none ∧
    Indirect.displacement window = some 0x20dd84 := by decide +kernel

private theorem fetch {m : Mem} {base : W} (hm : Kernel.image.In base m) :
    m.bytes (base+0x1e) 15 = window := by
  refine List.ext_getElem ?_ fun i p q => ?_
  · rw [Mem.bytes, List.length_map, List.length_range]; decide +kernel
  · have lim : 0x1e + i < Kernel.code.length := by
      rw [Kernel.layout.1]
      simp only [Mem.bytes, List.length_map, List.length_range] at p
      omega
    simp only [Mem.bytes, List.getElem_map, List.getElem_range, window,
      List.getElem_take, List.getElem_drop]
    erw [Link.at_add]
    exact hm _ _ (List.getElem?_eq_getElem lim)

theorem correct (v : State) (u : Loc → W) (base target : W)
    (hm : Kernel.image.In base v.mem) (pc : v.rip = base+0x1e)
    (resolved : v.mem.word (slot base) 8 0 = target)
    (space : 8 ≤ (v.reg 4).toNat) :
    ∃ c, Indirect.step u v = some (c, events base (v.reg 4) target) ∧ Post base target v c := by
  let p := v.reg 4 - 8
  let c : State := ⟨fun r => if r = 4 then p else v.reg r,
    v.mem.write p 8 [base+0x24], target⟩
  refine ⟨c, ?_, rfl, rfl, Prologue.read_same _ _ _, ?_, ?_⟩
  · have missing : (X86.fetch v.mem).code v.rip = none := by
      simp only [X86.fetch, pc, fetch hm, decode.1, Option.map_none]
    rw [Indirect.step, missing]
    simp only [pc, fetch hm, decode.2, Option.bind_some]
    change Indirect.call v u 0x20dd84 = _
    have got : base + 0x24 + 0x20dd84 = slot base := by rw [BitVec.add_assoc]; rfl
    simp only [Indirect.call, got, resolved, X86.pushWord, Micro.step, Nat.mod_one, pc,
      BitVec.add_assoc, show (0x1e : W) + 6 = 0x24 by rfl]
    <;> rfl
  · intro r ne; exact ite_eq_right ne
  · intro a h
    exact Prologue.write_out _ _ _ _ (by
      unfold p
      rw [BitVec.toNat_sub, show (8 : W).toNat = 8 by rfl]; omega) h

end Hinoki.Call
