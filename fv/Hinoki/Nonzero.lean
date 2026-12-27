import Hinoki.Coordinates
import Hinoki.Advance

/-! From the first bit scan through the row test. The working row lives on
the stack and is separate from the output array. This is what lets the
weight update use the original limbs after every contribution store. -/
namespace Hinoki.Nonzero
open Isa Isa.Core Machine

private theorem disjoint {m n : Mem} {p q : W} (i : Fin 128)
    (fits : p.toNat + 2048 ≤ 2^64) (sep : Apart p 2048 q 2048)
    (frame : ∀ a, ¬ Within a q 2048 → n a = m a) :
    weight n p i = weight m p i := by
  have off := address_nat fits i
  have word (k : Nat) : n.word (address p i) 16 k = m.word (address p i) 16 k := by
    apply Abi.word_congr
    intro j _ hj
    apply frame
    rw [Within, BitVec.toNat_add, BitVec.toNat_ofNat, off]
    unfold Apart at sep
    omega
  rw [weight, weight, word, word]

def events (base : W) (s : State) (i : Fin 128) :=
  Coordinates.trace base (s.reg 14) (ClearBit.coordinate s) ++
    Advance.events base (address (s.reg 4) i)

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = Advance.exitPC base i
  index : t.reg 2 = BitVec.ofNat 64 (i.val+1)
  regs : ∀ r : Loc, r ∉ [2,6,7,8,9,11,12,13,15,Loc.cf,Loc.zf,Loc.sf,Loc.of] → t.reg r = s.reg r
  output : ∀ j : Fin 128, weight t.mem (s.reg 14) j =
    if (weight s.mem (s.reg 4) i).getLsbD j.val then
      Spec.F128.add (weight s.mem (s.reg 14) j) (Coordinates.contribution s)
    else weight s.mem (s.reg 14) j
  row : ∀ j, weight t.mem (s.reg 4) j = if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
      else weight s.mem (s.reg 4) j
  frame : ∀ a, ¬ Within a (s.reg 14) 2048 → ¬ Within a (address (s.reg 4) i) 16 → t.mem a = s.mem a
  mapped : Kernel.image.In base t.mem

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (safe : Coordinates.Safe base s) (pc : s.rip = base+0x120)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (code : Apart base 372 (s.reg 4) 2048)
    (sep : Apart (s.reg 4) 2048 (s.reg 14) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i)
    (mask : ClearBit.coordinate s = s.reg 6 ++ s.reg 7)
    (nz : weight s.mem (s.reg 4) i ≠ 0) :
    Scan.Runs bmi1 s u (events base s i) (Post base s · i) := by
  obtain ⟨v, run, loop⟩ := Coordinates.correct bmi1 s u base safe pc (by rw [mask,loaded]; exact nz)
  have same := fun j => disjoint j stack sep loop.mem
  have sp := loop.regs 4 (by decide)
  obtain ⟨t, last, p⟩ := Advance.correct v
    (fun j => u (j+(Coordinates.trace base (s.reg 14) (ClearBit.coordinate s)).length))
    base i (loop.toPreserved.safe safe).code loop.pc safe.fits
    (by rw [sp]; exact stack) (by rw [sp]; exact code)
    ((loop.regs 2 (by decide)).trans idx) ((loop.regs 8 (by decide)).trans scaled)
    (by rw [sp, same, loop.regs 6 (by decide), loop.regs 7 (by decide), loaded])
  rw [sp] at last
  have saved := p.frame
  rw [sp] at saved
  refine ⟨t, ?_, p.pc, p.index, ?_, ?_, ?_, ?_, p.mapped⟩
  · unfold events
    have off := address_nat stack i
    have steps := Scan.lift bmi1 (loop.toPreserved.safe safe).code last
      (Ordinary.advance base _ safe.fits (by omega) (by unfold Apart at *; omega))
    rw [List.length_append]; exact Scan.append run steps
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨a,b,c,d,e,f,g,k,l,cf,zf,sf,ofl⟩ := h
    rw [p.registers r (by simp [a,b,c,d,e,cf,zf,sf,ofl]),
      loop.regs r (by simp [f,g,k,l,cf,zf,sf,ofl])]
  · intro j
    have outside : ∀ a, ¬ Within a (s.reg 4) 2048 → t.mem a = v.mem a := by
      intro a h
      apply saved
      have off := address_nat stack i
      unfold Within at *
      omega
    rw [disjoint j safe.out (Or.symm sep) outside, loop.row, mask, loaded]
  · intro j
    have row := p.row j
    rw [sp, same, same] at row
    exact row
  · exact fun a out slot => (saved a slot).trans (loop.mem a out)

end Hinoki.Nonzero
