import Hinoki.InitProductDefs
import Hinoki.InitProductSteps

/-! First reduce the seed square. The mixed products cancel in characteristic two. -/
namespace Hinoki.InitProduct.Seed
open Isa Isa.Core Machine Hinoki.InitProductSteps Spec.F128

private theorem db0 : Scan.Decodes ReducePrefix.image 0xb0 6
    (load true 3 9 15 0 16 16 1) := by decide +kernel
private theorem db6 : Scan.Decodes ReducePrefix.image 0xb6 6
    (product true 4 3 0 3 0) := by decide +kernel
private theorem dbc : Scan.Decodes ReducePrefix.image 0xbc 6
    (product true 3 3 1 3 1) := by decide +kernel
private theorem dc2 : Scan.Decodes ReducePrefix.image 0xc2 6
    (product true 5 3 1 2 0) := by decide +kernel
private theorem dc8 : Scan.Decodes ReducePrefix.image 0xc8 5
    (shuf true 6 5) := by decide +kernel
private theorem dcd : Scan.Decodes ReducePrefix.image 0xcd 4
    (xorVec true 3 3 6) := by decide +kernel
private theorem dd1 : Scan.Decodes ReducePrefix.image 0xd1 6
    (product true 3 3 0 2 0) := by decide +kernel
private theorem dd7 : Scan.Decodes ReducePrefix.image 0xd7 5
    (shift true 5) := by decide +kernel
private theorem ddc : Scan.Decodes ReducePrefix.image 0xdc 4
    (xorVec true 4 4 5) := by decide +kernel
private theorem de0 : Scan.Decodes ReducePrefix.image 0xe0 4
    (xorVec true 3 3 4) := by decide +kernel

def events (base p : W) : List Event :=
  [⟨base+0xb0, p, 16, false, []⟩, quiet (base+0xb6), quiet (base+0xbc),
   quiet (base+0xc2), quiet (base+0xc8), quiet (base+0xcd),
   quiet (base+0xd1), quiet (base+0xd7), quiet (base+0xdc),
   quiet (base+0xe0)]

structure Done (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xe4
  mem : t.mem = s.mem
  value : (t.reg (.v 3 1) ++ t.reg (.v 3 0)) =
    mul (word s.mem (seedPtr s)) (word s.mem (seedPtr s))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

private theorem reverse (a b c d : W) : (a ^^^ b) ++ (c ^^^ d) = (b ^^^ a) ++ (d ^^^ c) := by
  rw [BitVec.xor_comm a b, BitVec.xor_comm c d]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xb0)
    (aligned : (seedPtr s).toNat % 16 = 0)
    (poly : s.reg (.v 2 0) = 0x87) :
    ∃ t, Scan.run bmi1 10 u s = some (t, events base (seedPtr s)) ∧ Done base s t := by
  change Scan.Runs bmi1 s u (events base (seedPtr s)) (Done base s)
  unfold events
  refine readStep (base := base) db0 rfl hm pc ?_ aligned ?_
  · rw [show s.reg 15 + 0 = s.reg 15 from BitVec.add_zero _, BitVec.add_comm]; rfl
  refine productStep (base := base) db6 rfl hm rfl ?_
  refine productStep (base := base) dbc rfl hm rfl ?_
  refine productStep (base := base) dc2 rfl hm rfl ?_
  refine shuffleStep (base := base) dc8 rfl hm rfl ?_
  refine xorStep (base := base) dcd rfl hm rfl ?_
  refine productStep (base := base) dd1 rfl hm rfl ?_
  refine shiftStep (base := base) dd7 rfl hm rfl ?_
  refine xorStep (base := base) ddc rfl hm rfl ?_
  refine xorStep (base := base) de0 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · let l := s.mem.word (seedPtr s) 16 0
    let h := s.mem.word (seedPtr s) 16 1
    let a := times h h
    let b := times l l
    let r := times a.2 (s.reg (.v 2 0))
    let z := times (a.1 ^^^ r.2) (s.reg (.v 2 0))
    change (z.2 ^^^ (b.2 ^^^ r.1)) ++ (z.1 ^^^ (b.1 ^^^ 0#64)) = mul (h ++ l) (h ++ l)
    simp only [a, b, r, z, poly, mul, Spec.Basis.expand_sq, reduce, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right, show residue.extractLsb' 0 64 = 0x87 by decide,
      BitVec.xor_zero]
    exact reverse _ _ _ _
  · intro r out
    simp (disch := decide) only [keeps _ out]

end Hinoki.InitProduct.Seed
