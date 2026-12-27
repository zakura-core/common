import Hinoki.Pcl.InitProductDefs
import Hinoki.InitProductSteps

/-! First reduce the seed square. The mixed products cancel in characteristic two. -/
namespace Hinoki.Pcl.InitProduct.Seed
open Isa Isa.Core Machine Hinoki.InitProductSteps Spec.F128

private theorem db0 : Scan.Decodes ReducePrefix.image 0xb0 6
    (load false 3 9 15 0 16 16 1) := by decide +kernel
private theorem db6 : Scan.Decodes ReducePrefix.image 0xb6 4
    (copyVec 5 3) := by decide +kernel
private theorem dba : Scan.Decodes ReducePrefix.image 0xba 6
    (product false 5 5 0 3 0) := by decide +kernel
private theorem dc0 : Scan.Decodes ReducePrefix.image 0xc0 6
    (product false 3 3 1 3 1) := by decide +kernel
private theorem dc6 : Scan.Decodes ReducePrefix.image 0xc6 4
    (copyVec 4 3) := by decide +kernel
private theorem dca : Scan.Decodes ReducePrefix.image 0xca 6
    (product false 4 4 1 2 0) := by decide +kernel
private theorem dd0 : Scan.Decodes ReducePrefix.image 0xd0 5
    (shuf false 6 4) := by decide +kernel
private theorem dd5 : Scan.Decodes ReducePrefix.image 0xd5 4
    (xorVec false 6 6 3) := by decide +kernel
private theorem dd9 : Scan.Decodes ReducePrefix.image 0xd9 6
    (product false 6 6 0 2 0) := by decide +kernel
private theorem ddf : Scan.Decodes ReducePrefix.image 0xdf 5
    (shift false 4) := by decide +kernel
private theorem de4 : Scan.Decodes ReducePrefix.image 0xe4 4
    (xorVec false 4 4 5) := by decide +kernel
private theorem de8 : Scan.Decodes ReducePrefix.image 0xe8 4
    (xorVec false 4 4 6) := by decide +kernel

def events (base p : W) : List Event :=
  [⟨base+0xb0, p, 16, false, []⟩, quiet (base+0xb6), quiet (base+0xba),
   quiet (base+0xc0), quiet (base+0xc6), quiet (base+0xca),
   quiet (base+0xd0), quiet (base+0xd5), quiet (base+0xd9),
   quiet (base+0xdf), quiet (base+0xe4), quiet (base+0xe8)]

structure Done (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xec
  mem : t.mem = s.mem
  value : (t.reg (.v 4 1) ++ t.reg (.v 4 0)) =
    mul (word s.mem (seedPtr s)) (word s.mem (seedPtr s))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) → t.reg r = s.reg r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In base s.mem) (pc : s.rip = base + 0xb0)
    (aligned : (seedPtr s).toNat % 16 = 0)
    (poly : s.reg (.v 2 0) = 0x87) :
    ∃ t, Scan.run bmi1 12 u s = some (t, events base (seedPtr s)) ∧ Done base s t := by
  change Scan.Runs bmi1 s u (events base (seedPtr s)) (Done base s)
  unfold events
  refine readStep (base := base) db0 rfl hm pc ?_ aligned ?_
  · rw [show s.reg 15 + 0 = s.reg 15 from BitVec.add_zero _, BitVec.add_comm]; rfl
  refine copyStep (base := base) db6 rfl hm rfl ?_
  refine productStep (base := base) dba rfl hm rfl ?_
  refine productStep (base := base) dc0 rfl hm rfl ?_
  refine copyStep (base := base) dc6 rfl hm rfl ?_
  refine productStep (base := base) dca rfl hm rfl ?_
  refine shuffleStep (base := base) dd0 rfl hm rfl ?_
  refine xorStep (base := base) dd5 rfl hm rfl ?_
  refine productStep (base := base) dd9 rfl hm rfl ?_
  refine shiftStep (base := base) ddf rfl hm rfl ?_
  refine xorStep (base := base) de4 rfl hm rfl ?_
  refine xorStep (base := base) de8 rfl hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · let l := s.mem.word (seedPtr s) 16 0
    let h := s.mem.word (seedPtr s) 16 1
    let a := times h h
    let b := times l l
    let r := times a.2 (s.reg (.v 2 0))
    let z := times (r.2 ^^^ a.1) (s.reg (.v 2 0))
    change ((r.1 ^^^ b.2) ^^^ z.2) ++ ((0#64 ^^^ b.1) ^^^ z.1) = mul (h ++ l) (h ++ l)
    simp only [a, b, r, z, poly, mul, Spec.Basis.expand_sq, reduce, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right, show residue.extractLsb' 0 64 = 0x87 by decide,
      BitVec.zero_xor]
    rw [BitVec.xor_comm (times (times h h).2 0x87).2, BitVec.xor_comm (times (times h h).2 0x87).1]
  · intro r out
    simp (disch := decide) only [keeps _ out]

end Hinoki.Pcl.InitProduct.Seed
