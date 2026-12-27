import Hinoki.Kernel

/-! Start an outer iteration of `accumulate_shifted`. Load the slice,
form its cross-term for the carry-less product, and enter the weight
loop at index zero. The jump skips the padding and the weight update. -/
namespace Hinoki.StartRow
open Isa Isa.Core Machine

/-- A 128-bit VEX destination clears the higher lanes in the model. -/
private def lanes {α : Type} (d : Nat) (lo hi zero : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi), (.v d 2, zero), (.v d 3, zero),
   (.v d 4, zero), (.v d 5, zero), (.v d 6, zero), (.v d 7, zero)]

private def readVec (disp : W) (size align d high : Nat) : Micro :=
  { acc := some { addr := .add (.reg 0) (.add (.reg 3) (.c disp)), size, align, load := true },
    sets := lanes d (.m 0) (.m high) (.c 0) }

private def mix (i : Nat) := E.xor (.reg (.v 2 i)) (.reg (.v 1 i))
private def clear := E.xor ((E.reg 2).ext 0 32) ((E.reg 2).ext 0 32)

private theorem mov : decode Kernel.image 0x50 = some (readVec 0 16 16 1 1, 5) := by
  decide +kernel
private theorem broadcast : decode Kernel.image 0x55 = some (readVec 8 8 1 2 0, 7) := by
  decide +kernel
private theorem cross : decode Kernel.image 0x5c =
    some (regs (lanes 2 (mix 0) (mix 1) (.c 0)), 4) := by decide +kernel
private theorem reset : decode Kernel.image 0x60 = some (regs
    ((2, clear.ext 0 32) :: X86.logicFlags 32 clear), 2) := by decide +kernel
private theorem jump : decode Kernel.image 0x62 =
    some ({ next := .jump (.add .next (.c 0x3a)) }, 2) := by decide +kernel

def pointer (s : State) := s.reg 3 + s.reg 0

def events (base p : W) : List Event :=
  [⟨base+0x50, p, 16, false, []⟩, ⟨base+0x55, p+8, 8, false, []⟩,
   quiet (base+0x5c), quiet (base+0x60), quiet (base+0x62)]

private def loaded (s : State) (next p : W) (size d high : Nat) : State :=
  ⟨setAll s.reg (lanes d (s.mem.word p size 0) (s.mem.word p size high) 0), s.mem, next⟩

private theorem readStep {s : State} {u : Choices} {a n size align d high : Nat} {disp p base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (readVec disp size align d high, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 0 + (s.reg 3 + disp) = p) (ok : p.toNat % align = 0)
    (k : Runs (loaded s (base + BitVec.ofNat 64 (a+n)) p size d high)
      (fun i => u (i+1)) es P) :
    Runs s u (⟨base + BitVec.ofNat 64 a, p, size, false, []⟩ :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl inst hm pc]
  simp only [readVec, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
    Op.eval, pc, ptr, ok]
  rfl

private theorem jumpStep {s : State} {u : Choices} {base : W} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0x62)
    (k : P {s with rip := base+0x9e}) :
    Runs s u [quiet (base+0x62)] P := by
  apply cons (t := {s with rip := base+0x9e})
  · rw [stepAt rfl jump hm pc]
    change some ({s with rip := base+0x64+0x3a}, quiet s.rip) = _
    rw [BitVec.add_assoc, pc]; rfl
  · exact ⟨_, rfl, k⟩

private theorem lanes_frame (reg : Loc → W) (lo hi z : W) {r d : Nat}
    (hd : 1 ≤ d ∧ d ≤ 2) (out : r < Loc.v 1 0 ∨ Loc.v 3 0 ≤ r) :
    setAll reg (lanes d lo hi z) r = reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 40 ∨ 56 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [lanes, setAll, keep, ite_false]

private theorem reset_frame (s : State) (next : W) (u : Loc → W) {r : Loc}
    (h : r ∉ [2, Loc.cf, Loc.zf, Loc.sf, Loc.of]) :
    (update s next u ((2, clear.ext 0 32) :: X86.logicFlags 32 clear) []).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h2, cf, zf, sf, ofl⟩ := h
  simp only [update, X86.logicFlags, X86.zs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, setAll, h2, cf, zf, sf, ofl, ite_false]

private theorem cross_frame (s : State) (next : W) (u : Loc → W) {r : Loc}
    (out : r < Loc.v 1 0 ∨ Loc.v 3 0 ≤ r) :
    (update s next u (lanes 2 (mix 0) (mix 1) (.c 0)) []).reg r = s.reg r := by
  exact lanes_frame s.reg (s.reg (.v 2 0) ^^^ s.reg (.v 1 0))
    (s.reg (.v 2 1) ^^^ s.reg (.v 1 1)) 0 (d := 2) (by decide) out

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
  change Runs s u (events base (pointer s)) (fun t => Post base s t)
  unfold events
  refine readStep (base := base) mov hm pc ?_ aligned ?_
  · rw [show s.reg 3 + 0 = s.reg 3 by exact BitVec.add_zero _, BitVec.add_comm]; rfl
  refine readStep (base := base) broadcast ?_ ?_ ?_ (Nat.mod_one _) ?_
  · exact hm
  · rfl
  · change s.reg 0 + (s.reg 3 + 8) = _
    rw [← BitVec.add_assoc, BitVec.add_comm _ (s.reg 3)]; rfl
  refine regStep (base := base) rfl cross ?_ ?_ ?_
  · exact hm
  · rfl
  refine regStep (base := base) rfl reset ?_ ?_ ?_
  · exact hm
  · rfl
  refine jumpStep (base := base) ?_ ?_ ?_
  · exact hm
  · rfl
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change W.ext ((W.ext (s.reg 2) 0 32) ^^^ (W.ext (s.reg 2) 0 32)) 0 32 = 0
    rw [BitVec.xor_self]; rfl
  · change s.mem.word (pointer s+8) 8 0 ^^^ s.mem.word (pointer s) 16 0 =
      s.mem.word (pointer s) 16 1 ^^^ s.mem.word (pointer s) 16 0
    simp only [Mem.word, Nat.mul_zero, BitVec.add_zero]
    rfl
  · change s.mem.word (pointer s+8) 8 0 ^^^ s.mem.word (pointer s) 16 1 = 0
    simp only [Mem.word, Nat.mul_zero, BitVec.add_zero]
    exact BitVec.xor_self
  · intro r h out
    dsimp only
    rw [reset_frame _ _ _ h, cross_frame _ _ _ out]
    dsimp only [loaded]
    rw [lanes_frame _ _ _ _ (d := 2) (by decide) out,
        lanes_frame _ _ _ _ (d := 1) (by decide) out]

end Hinoki.StartRow
