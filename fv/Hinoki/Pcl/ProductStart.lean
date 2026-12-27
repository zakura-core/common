import Hinoki.Pcl.Ordinary
import Hinoki.Pcl.ProductSteps

/-! Load the aligned dual element once. MOVDQA and PSHUFD preserve copies
for the high and cross terms before the three destructive PCLMULQDQ steps. -/
namespace Hinoki.Pcl.ProductStart
open Isa Isa.Core Machine ProductSteps

private def readVec : Micro :=
  { acc := some { addr := .add (.reg 1) (.add (.reg 8) (.c 0)), size := 16, align := 16, load := true },
    sets := lanes 3 (.m 0) (.m 1) }

private theorem load : decode Kernel.image 0xb6 = some (readVec, 6) := by decide +kernel
private theorem duplicate : decode Kernel.image 0xbc = some (copy 4 3, 4) := by decide +kernel
private theorem highCopy : decode Kernel.image 0xc0 =
    some (vec 5 (shuffle 3) (shuffle 3), 5) := by decide +kernel
private theorem combine : decode Kernel.image 0xc5 = some (xorVec 5 3, 4) := by decide +kernel
private theorem low : decode Kernel.image 0xc9 = some (multiply 3 1 0 0, 6) := by decide +kernel
private theorem high : decode Kernel.image 0xcf = some (multiply 4 1 1 1, 6) := by decide +kernel
private theorem cross : decode Kernel.image 0xd5 = some (multiply 5 2 0 0, 6) := by decide +kernel

def pointer (s : State) := s.reg 8 + s.reg 1

def events (base p : W) : List Event :=
  [⟨base+0xb6, p, 16, false, []⟩, quiet (base+0xbc), quiet (base+0xc0), quiet (base+0xc5),
    quiet (base+0xc9), quiet (base+0xcf), quiet (base+0xd5)]

theorem plain (base p : W) : ∀ e ∈ events base p, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨⟨0xb6, 0x66, rfl, rfl, by decide⟩, nofun⟩, ?_⟩
  repeat' first | apply Ordinary.silent | apply And.intro
  all_goals decide +kernel

def lo (s : State) := s.mem.word (pointer s) 16 0
def hi (s : State) := s.mem.word (pointer s) 16 1

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xdb
  mem : t.mem = s.mem
  x3lo : t.reg (.v 3 0) = Op.clmulLo.eval (lo s) (s.reg (.v 1 0)) 0
  x3hi : t.reg (.v 3 1) = Op.clmulHi.eval (lo s) (s.reg (.v 1 0)) 0
  x4lo : t.reg (.v 4 0) = Op.clmulLo.eval (hi s) (s.reg (.v 1 1)) 0
  x4hi : t.reg (.v 4 1) = Op.clmulHi.eval (hi s) (s.reg (.v 1 1)) 0
  x5lo : t.reg (.v 5 0) = Op.clmulLo.eval (hi s ^^^ lo s) (s.reg (.v 2 0)) 0
  x5hi : t.reg (.v 5 1) = Op.clmulHi.eval (hi s ^^^ lo s) (s.reg (.v 2 0)) 0
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

private theorem frame {r d : Nat} {s : State} {nx lo hi : W} (hd : 3 ≤ d ∧ d ≤ 6)
    (out : r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) : (write s nx d lo hi).reg r = s.reg r := by
  apply keeps
  change r < 56 ∨ 88 ≤ r at out
  change r < 32 + 8*d + 0 ∨ 32 + 8*(d+1) + 0 ≤ r
  omega

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xb6)
    (aligned : (pointer s).toNat % 16 = 0) :
    ∃ t, runM X86.fetch .standard 7 u s = some (t, events base (pointer s)) ∧
      Post base s t := by
  change Runs s u (events base (pointer s)) (Post base s)
  unfold events
  refine cons (t := write s (base+0xbc) 3 (lo s) (hi s)) ?_ ?_
  · rw [stepAt rfl load hm pc]
    have ptr : s.reg 1 + (s.reg 8 + 0) = pointer s := by
      rw [show s.reg 8 + 0 = s.reg 8 by exact BitVec.add_zero _, BitVec.add_comm]; rfl
    simp only [readVec, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
      Op.eval, pc, ptr, aligned]
    rfl
  refine vecStep (base := base) rfl duplicate hm rfl ?_
  refine vecStep (base := base) rfl highCopy hm rfl ?_
  dsimp only
  rw [shuffle_eq]
  refine vecStep (base := base) rfl combine hm rfl ?_
  refine vecStep (base := base) rfl low hm rfl ?_
  refine vecStep (base := base) rfl high hm rfl ?_
  refine vecStep (base := base) rfl cross hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r out
  simp (disch := decide) only [frame _ out]

end Hinoki.Pcl.ProductStart
