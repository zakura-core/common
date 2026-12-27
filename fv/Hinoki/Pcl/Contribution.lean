import Hinoki.Pcl.Product
import Hinoki.Pcl.FromProduct

/-! The nonzero branch from the dual-basis load to the row-end test.
The contribution for each set bit of the weight is the field product
of the loaded basis element and the current slice. -/
namespace Hinoki.Pcl.Contribution
open Isa Isa.Core Machine

def events (base : W) (s : State) (i : Fin 128) :=
  Product.events base (ProductStart.pointer s) ++ FromProduct.events base s i

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = Advance.exitPC base i
  index : t.reg 2 = BitVec.ofNat 64 (i.val+1)
  regs : ∀ r : Loc, r ∉ [2,6,7,8,9,10,11,12,13,15,Loc.cf,Loc.zf,Loc.sf,Loc.of] →
    (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r
  output : ∀ j : Fin 128, weight t.mem (s.reg 14) j =
    if (weight s.mem (s.reg 4) i).getLsbD j.val then
      Spec.F128.add (weight s.mem (s.reg 14) j) (Spec.F128.mul (Product.dual s) (Product.slice s))
    else weight s.mem (s.reg 14) j
  row : ∀ j, weight t.mem (s.reg 4) j = if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
      else weight s.mem (s.reg 4) j
  frame : ∀ a, ¬ Within a (s.reg 14) 2048 → ¬ Within a (address (s.reg 4) i) 16 → t.mem a = s.mem a
  mapped : Kernel.image.In base t.mem

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (safe : Coordinates.Safe base s) (pc : s.rip = base+0xb6)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (code : Apart base 388 (s.reg 4) 2048)
    (sep : Apart (s.reg 4) 2048 (s.reg 14) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i)
    (nz : weight s.mem (s.reg 4) i ≠ 0)
    (aligned : (ProductStart.pointer s).toNat % 16 = 0)
    (poly : s.reg (.v 0 0) = 0x87)
    (cross : s.reg (.v 2 0) = s.reg (.v 1 1) ^^^ s.reg (.v 1 0)) :
    Scan.Runs bmi1 s u (events base s i) (Post base s · i) := by
  obtain ⟨v, first, p⟩ := Product.correct bmi1 s u base safe.code pc aligned poly cross
  have sp := p.frame 4 (by decide)
  have out := p.frame 14 (by decide)
  have hi := p.frame 6 (by decide)
  have lo := p.frame 7 (by decide)
  have product : FromProduct.contribution v = Spec.F128.mul (Product.dual s) (Product.slice s) :=
    p.product
  have ready : Coordinates.Safe base v := ⟨by rw [p.mem]; exact safe.code, safe.fits,
    by rw [out]; exact safe.out, by rw [out]; exact safe.apart⟩
  obtain ⟨t, last, q⟩ := FromProduct.correct bmi1 v (fun j => u (j+18)) base i ready p.pc
    (by rw [sp]; exact stack) (by rw [sp]; exact code) (by rw [sp,out]; exact sep)
    ((p.frame 2 (by decide)).trans idx) ((p.frame 8 (by decide)).trans scaled)
    (by rw [hi, lo, p.mem, sp, loaded]) (by rw [p.mem, sp]; exact nz)
  refine ⟨t, ?_, q.pc, q.index, ?_, ?_, ?_, ?_, q.mapped⟩
  · rw [FromProduct.events, out, hi, lo, sp] at last
    rw [events, List.length_append]
    exact Scan.append first last
  · exact fun r h outside => (q.regs r h outside).trans (p.frame r outside)
  · simpa only [p.mem, sp, out, product] using q.output
  · simpa only [p.mem, sp] using q.row
  · simpa only [p.mem, sp, out] using q.frame

end Hinoki.Pcl.Contribution
