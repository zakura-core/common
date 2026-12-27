import Hinoki.Pcl.ProductExit
import Hinoki.Pcl.Nonzero

/-! From the 128-bit contribution in XMM5 through the row-end test.
The code extracts both limbs and copies the weight before the first scan.
No working mask or contribution in general-purpose registers is required. -/
namespace Hinoki.Pcl.FromProduct
open Isa Isa.Core Machine

def contribution (s : State) := s.reg (.v 5 1) ++ s.reg (.v 5 0)

def events (base : W) (s : State) (i : Fin 128) :=
  ProductExit.events base ++ (Coordinates.trace base (s.reg 14) (s.reg 6 ++ s.reg 7) ++
    Advance.events base (address (s.reg 4) i))

structure Post (base : W) (s t : State) (i : Fin 128) : Prop where
  pc : t.rip = Advance.exitPC base i
  index : t.reg 2 = BitVec.ofNat 64 (i.val+1)
  regs : ∀ r : Loc, r ∉ [2,6,7,8,9,10,11,12,13,15,Loc.cf,Loc.zf,Loc.sf,Loc.of] →
    (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r
  output : ∀ j : Fin 128, weight t.mem (s.reg 14) j =
    if (weight s.mem (s.reg 4) i).getLsbD j.val then
      Spec.F128.add (weight s.mem (s.reg 14) j) (contribution s)
    else weight s.mem (s.reg 14) j
  row : ∀ j, weight t.mem (s.reg 4) j = if j = i then Spec.F128.mulByX (weight s.mem (s.reg 4) i)
      else weight s.mem (s.reg 4) j
  frame : ∀ a, ¬ Within a (s.reg 14) 2048 → ¬ Within a (address (s.reg 4) i) 16 → t.mem a = s.mem a
  mapped : Kernel.image.In base t.mem

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W) (i : Fin 128)
    (safe : Coordinates.Safe base s) (pc : s.rip = base+0x10d)
    (stack : (s.reg 4).toNat + 2048 ≤ 2^64)
    (code : Apart base 388 (s.reg 4) 2048)
    (sep : Apart (s.reg 4) 2048 (s.reg 14) 2048)
    (idx : s.reg 2 = BitVec.ofNat 64 i.val)
    (scaled : s.reg 8 = BitVec.ofNat 64 (16 * i.val))
    (loaded : s.reg 6 ++ s.reg 7 = weight s.mem (s.reg 4) i)
    (nz : weight s.mem (s.reg 4) i ≠ 0) :
    Scan.Runs bmi1 s u (events base s i) (Post base s · i) := by
  obtain ⟨v, first, p⟩ := ProductExit.correct s u base safe.code pc
  have sp := p.frame 4 (by decide)
  have out := p.frame 14 (by decide)
  have mask : ClearBit.coordinate v = s.reg 6 ++ s.reg 7 := by
    rw [ClearBit.coordinate, p.maskHi, p.maskLo]
  have product : Coordinates.contribution v = contribution s := p.product
  have ready : Coordinates.Safe base v := ⟨by rw [p.mem]; exact safe.code, safe.fits,
    by rw [out]; exact safe.out, by rw [out]; exact safe.apart⟩
  obtain ⟨t, last, q⟩ := Nonzero.correct bmi1 v (fun j => u (j+6)) base i ready p.pc
    (by rw [sp]; exact stack) (by rw [sp]; exact code) (by rw [sp,out]; exact sep)
    ((p.frame 2 (by decide)).trans idx) ((p.frame 8 (by decide)).trans scaled)
    (by rw [p.frame 6 (by decide), p.frame 7 (by decide), p.mem, sp, loaded])
    p.mask (by rw [p.mem, sp]; exact nz)
  refine ⟨t, ?_, q.pc, q.index, ?_, ?_, ?_, ?_, q.mapped⟩
  · rw [Nonzero.events, mask, out, sp] at last
    rw [events, List.length_append]
    exact Scan.append (Scan.lift bmi1 safe.code first (ProductExit.plain base)) last
  · intro r h outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h2,h6,h7,h8,h9,h10,h11,h12,h13,h15,cf,zf,sf,ofl⟩ := h
    rw [q.regs r (by simp [h2,h6,h7,h8,h9,h11,h12,h13,h15,cf,zf,sf,ofl]),
      p.frame r (by simp [h9,h10,h11,h15]; constructor <;> rintro rfl <;> revert outside <;> decide)]
  · simpa only [p.mem, sp, out, product] using q.output
  · simpa only [p.mem, sp] using q.row
  · simpa only [p.mem, sp, out] using q.frame

end Hinoki.Pcl.FromProduct
