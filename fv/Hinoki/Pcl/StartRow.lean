import Hinoki.Pcl.Kernel
import Hinoki.Pcl.ProductSteps

/-! Begin one row. MOVDQA reads the slice once, then PSHUFD duplicates
its high limb and PXOR forms the cross-term for the product. -/
namespace Hinoki.Pcl.StartRow
open Isa Isa.Core Machine ProductSteps

private def readVec : Micro :=
  { acc := some { addr := .add (.reg 0) (.add (.reg 3) (.c 0)),
                  size := 16, align := 16, load := true },
    sets := lanes 1 (.m 0) (.m 1) }

private def clear := E.xor ((E.reg 2).ext 0 32) ((E.reg 2).ext 0 32)

private theorem mov : decode Kernel.image 0x50 = some (readVec, 5) := by decide +kernel
private theorem dup : decode Kernel.image 0x55 =
    some (vec 2 (shuffle 1) (shuffle 1), 5) := by decide +kernel
private theorem cross : decode Kernel.image 0x5a =
    some (xorVec 2 1, 4) := by decide +kernel
private theorem reset : decode Kernel.image 0x5e = some (regs
    ((2, clear.ext 0 32) :: X86.logicFlags 32 clear), 2) := by decide +kernel
private theorem jump : decode Kernel.image 0x60 =
    some ({ next := .jump (.add .next (.c 0x3c)) }, 2) := by decide +kernel

def pointer (s : State) := s.reg 3 + s.reg 0

def events (base p : W) : List Event :=
  [⟨base+0x50, p, 16, false, []⟩, quiet (base+0x55),
   quiet (base+0x5a), quiet (base+0x5e), quiet (base+0x60)]

private theorem readStep {s : State} {u : Choices} {base : W}
    {es : List Event} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x50)
    (ok : (pointer s).toNat % 16 = 0)
    (k : Runs (write s (base + 0x55) 1 (s.mem.word (pointer s) 16 0)
      (s.mem.word (pointer s) 16 1)) (fun i => u (i+1)) es P) :
    Runs s u (⟨base+0x50, pointer s, 16, false, []⟩ :: es) P := by
  refine cons ?_ k
  have ptr : s.reg 0 + (s.reg 3 + 0) = pointer s := by
    rw [show s.reg 3 + 0 = s.reg 3 by exact BitVec.add_zero _, BitVec.add_comm]; rfl
  rw [stepAt rfl mov hm pc]
  simp only [readVec, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
    Op.eval, pc, ptr, ok]
  rfl

private theorem jumpStep {s : State} {u : Choices} {base : W} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x60)
    (k : P {s with rip := base+0x9e}) :
    Runs s u [quiet (base+0x60)] P := by
  apply cons (t := {s with rip := base+0x9e})
  · rw [stepAt rfl jump hm pc]
    change some ({s with rip := base+0x62+0x3c}, quiet s.rip) = _
    rw [BitVec.add_assoc, pc]; rfl
  · exact ⟨_, rfl, k⟩

private theorem reset_frame (s : State) (next : W) (u : Loc → W) {r : Loc}
    (h : r ∉ [2, Loc.cf, Loc.zf, Loc.sf, Loc.of]) :
    (update s next u ((2, clear.ext 0 32) :: X86.logicFlags 32 clear) []).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h2, cf, zf, sf, ofl⟩ := h
  simp only [update, X86.logicFlags, X86.zs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, setAll, h2, cf, zf, sf, ofl, ite_false]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x9e
  mem : t.mem = s.mem
  index : t.reg 2 = 0
  low : t.reg (.v 1 0) = s.mem.word (pointer s) 16 0
  high : t.reg (.v 1 1) = s.mem.word (pointer s) 16 1
  cross : t.reg (.v 2 0) = t.reg (.v 1 1) ^^^ t.reg (.v 1 0)
  zero : t.reg (.v 2 1) = 0
  frame : ∀ r : Loc, r ∉ [2, Loc.cf, Loc.zf, Loc.sf, Loc.of] →
    (r < Loc.v 1 0 ∨ Loc.v 3 0 ≤ r) → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x50)
    (aligned : (pointer s).toNat % 16 = 0) :
    ∃ t, runM X86.fetch .standard 5 u s = some (t, events base (pointer s)) ∧
      Post base s t := by
  change Runs s u (events base (pointer s)) (Post base s)
  unfold events
  refine readStep hm pc aligned ?_
  refine vecStep (base := base) rfl dup hm rfl ?_
  dsimp only
  rw [shuffle_eq]
  refine vecStep (base := base) rfl cross hm rfl ?_
  refine regStep (base := base) rfl reset hm rfl ?_
  refine jumpStep (base := base) hm rfl ?_
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · change W.ext ((W.ext (s.reg 2) 0 32) ^^^ (W.ext (s.reg 2) 0 32)) 0 32 = 0
    rw [BitVec.xor_self]; rfl
  · exact BitVec.xor_self (x := s.mem.word (pointer s) 16 1)
  · intro r h out
    have out1 : r < Loc.v 1 0 ∨ Loc.v 2 0 ≤ r :=
      out.imp_right (Nat.le_trans (by decide : Loc.v 2 0 ≤ Loc.v 3 0))
    have out2 : r < Loc.v 2 0 ∨ Loc.v 3 0 ≤ r :=
      out.imp_left (fun h => Nat.lt_trans h (by decide : Loc.v 1 0 < Loc.v 2 0))
    dsimp only
    rw [reset_frame _ _ _ h, keeps _ _ _ _ (d := 2) out2, keeps _ _ _ _ (d := 2) out2,
      keeps _ _ _ _ (d := 1) out1]

end Hinoki.Pcl.StartRow
