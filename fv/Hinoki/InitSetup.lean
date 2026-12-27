import Hinoki.InitTailCommon
import Hinoki.ReducePrefix
import Hinoki.AccumulateShifted

/-! The inlined row entry consumes the two limbs returned by dot, loads
the target from Claim and materializes the linked dual basis address. -/
namespace Hinoki.InitSetup
open Isa Isa.Core Machine Hinoki.InitTailCommon

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def mask (s : State) := s.reg 2 ++ s.reg 0
def lo (s : State) := s.mem.word (s.reg 5 + 32) 8 0
def hi (s : State) := s.mem.word (s.reg 5 + 40) 8 0

private def fetch (r : Loc) (d : W) : Micro :=
  { acc := some { addr := .add (.reg 5) (.c d), size := 8, load := true },
    sets := [(r,.m 0)], leaks := [.m 0] }

private def vec (r : Nat) (a b : E) :=
  regs (X86.Vec.setLanes r 2 fun i => if i = 0 then a else b)
private def cross := vec 1 (.xor (.reg (.v 1 0)) (.reg (.v 0 0)))
  (.xor (.reg (.v 1 1)) (.reg (.v 0 1)))

private theorem a0 : Scan.Decodes ReducePrefix.image 0x76 4 (fetch 6 32) := by decide +kernel
private theorem a1 : Scan.Decodes ReducePrefix.image 0x7a 4 (fetch 7 40) := by decide +kernel
private theorem a2 : Scan.Decodes ReducePrefix.image 0x7e 5 (vec 1 (.reg 2) (.c 0)) := by decide +kernel
private theorem a3 : Scan.Decodes ReducePrefix.image 0x83 5 (vec 0 (.reg 0) (.c 0)) := by decide +kernel
private theorem a4 : Scan.Decodes ReducePrefix.image 0x88 4
    (vec 0 (.reg (.v 0 0)) (.reg (.v 1 0))) := by decide +kernel
private theorem a5 : Scan.Decodes ReducePrefix.image 0x8c 4 cross := by decide +kernel
private theorem a6 : Scan.Decodes ReducePrefix.image 0x90 2 (zero32 0) := by decide +kernel
private theorem a7 : Scan.Decodes ReducePrefix.image 0x92 5 (regs [(1,(E.c 0x87).ext 0 32)]) := by
  decide +kernel
private theorem a8 : Scan.Decodes ReducePrefix.image 0x97 5 (vec 2 (.reg 1) (.c 0)) := by decide +kernel
private theorem a9 : Scan.Decodes ReducePrefix.image 0x9c 7
    (regs [(2,.add .next (.c 0xffffffffffd9113d))]) := by decide +kernel
private theorem a10 : Scan.Decodes ReducePrefix.image 0xa3 6 (regs [(8,(E.c 1).ext 0 32)]) := by
  decide +kernel
private theorem a11 : Scan.Decodes ReducePrefix.image 0xa9 3 (zero32 9) := by decide +kernel
private theorem a12 : Scan.Decodes ReducePrefix.image 0xac 2 (zero32 1) := by decide +kernel
private theorem a13 : Scan.Decodes ReducePrefix.image 0xae 2 (regs []) := by decide +kernel

def events (b : W) (s : State) : List Event :=
  [⟨b+0x76,s.reg 5+32,8,false,[lo s]⟩, ⟨b+0x7a,s.reg 5+40,8,false,[hi s]⟩,
   quiet (b+0x7e), quiet (b+0x83), quiet (b+0x88), quiet (b+0x8c),
   quiet (b+0x90), quiet (b+0x92), quiet (b+0x97), quiet (b+0x9c),
   quiet (b+0xa3), quiet (b+0xa9), quiet (b+0xac), quiet (b+0xae)]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = ReducePrefix.entry base + 0xb0
  mem : t.mem = s.mem
  ax : t.reg 0 = 0
  idx : t.reg 1 = 0
  dual : t.reg 2 = AccumulateShifted.basis base
  sp : t.reg 4 = s.reg 4
  claim : t.reg 5 = s.reg 5
  lower : t.reg 6 = lo s
  upper : t.reg 7 = hi s
  one : t.reg 8 = 1
  scaled : t.reg 9 = 0
  slices : t.reg 14 = s.reg 14
  seeds : t.reg 15 = s.reg 15
  poly : t.reg (.v 2 0) = 0x87
  dot : t.reg (.v 0 1) ++ t.reg (.v 0 0) = mask s
  mixed : t.reg (.v 1 0) = t.reg (.v 0 1) ^^^ t.reg (.v 0 0)

theorem correct (bmi1 : Bool) (s : State) (u : Choices) (base : W)
    (hm : ReducePrefix.image.In (ReducePrefix.entry base) s.mem)
    (pc : s.rip = ReducePrefix.entry base + 0x76) :
    Scan.Runs bmi1 s u (events (ReducePrefix.entry base) s) (Post base s) := by
  let b := ReducePrefix.entry base
  let v : State := ⟨fun r => if r = 6 then lo s else s.reg r, s.mem, b+0x7a⟩
  let w : State := ⟨fun r => if r = 7 then hi s else v.reg r, s.mem, b+0x7e⟩
  have first : Scan.step bmi1 (u 0) s = some (v,[⟨b+0x76,s.reg 5+32,8,false,[lo s]⟩]) := by
    refine Scan.atOffset bmi1 rfl a0 hm pc ?_
    simp only [fetch, Micro.step, Nat.mod_one, pc]
    rfl
  have second : Scan.step bmi1 (u 1) v = some (w,[⟨b+0x7a,s.reg 5+40,8,false,[hi s]⟩]) := by
    refine Scan.atOffset bmi1 rfl a1 (base := b) hm rfl ?_
    simp only [fetch, Micro.step, Nat.mod_one]
    rfl
  have ptr : b + 0xa3 + 0xffffffffffd9113d = AccumulateShifted.basis base := by
    unfold b ReducePrefix.entry AccumulateShifted.basis
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have go : Scan.Runs bmi1 w (fun j => u (j+2)) ((events b s).drop 2) (Post base s) := by
    simp only [events, List.drop_succ_cons, List.drop_zero]
    refine reg rfl a2 hm rfl rfl ?_
    refine reg rfl a3 hm rfl rfl ?_
    refine reg rfl a4 hm rfl rfl ?_
    refine reg rfl a5 hm rfl rfl ?_
    refine reg rfl a6 hm rfl rfl ?_
    refine reg rfl a7 hm rfl rfl ?_
    refine reg rfl a8 hm rfl rfl ?_
    refine reg rfl a9 hm rfl rfl ?_
    refine reg rfl a10 hm rfl rfl ?_
    refine reg rfl a11 hm rfl rfl ?_
    refine reg rfl a12 hm rfl rfl ?_
    refine reg rfl a13 hm rfl rfl ?_
    refine ⟨_, rfl, rfl, rfl, ?_, ?_, ptr, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · change W.ext (W.ext (s.reg 0) 0 32 ^^^ W.ext (s.reg 0) 0 32) 0 32 = 0
      rw [BitVec.xor_self]; rfl
    · change W.ext (0x87 ^^^ 0x87) 0 32 = 0
      rw [BitVec.xor_self]; rfl
    · change W.ext (W.ext (s.reg 9) 0 32 ^^^ W.ext (s.reg 9) 0 32) 0 32 = 0
      rw [BitVec.xor_self]; rfl
  obtain ⟨t,steps,post⟩ := go
  have pair : Scan.run bmi1 2 u s = some (w,(events b s).take 2) := by
    rw [Scan.run, first]
    simp only [bind, Option.bind, Scan.run, second, pure]
    rfl
  exact ⟨t, Scan.append pair steps, post⟩

end Hinoki.InitSetup
