import Hinoki.Ordinary

/-! The first three carry-less products of the nonzero path. XMM1 contains
the two slice limbs, and XMM2 supplies the other factor for the cross term.
Here XMM1 and XMM2 are arbitrary. The row setup establishes their relation. -/
namespace Hinoki.ProductStart
open Isa Isa.Core Machine

private def lanes {α : Type} (d : Nat) (lo hi zero : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi), (.v d 2, zero), (.v d 3, zero),
   (.v d 4, zero), (.v d 5, zero), (.v d 6, zero), (.v d 7, zero)]

private def readVec (disp : W) (size align d high : Nat) : Micro :=
  { acc := some { addr := .add (.reg 1) (.add (.reg 8) (.c disp)), size, align, load := true },
    sets := lanes d (.m 0) (.m high) (.c 0) }

private def mul (d b i : Nat) : Micro :=
  let a := E.reg (.v 3 i)
  let y := E.reg (.v b i)
  regs (lanes d (.op2 .clmulLo a y) (.op2 .clmulHi a y) (.c 0))

private def mix (i : Nat) := E.xor (.reg (.v 6 i)) (.reg (.v 3 i))

private theorem load : decode Kernel.image 0xb6 = some (readVec 0 16 16 3 1, 6) := by
  decide +kernel
private theorem low : decode Kernel.image 0xbc = some (mul 4 1 0, 6) := by decide +kernel
private theorem high : decode Kernel.image 0xc2 = some (mul 5 1 1, 6) := by decide +kernel
private theorem broadcast : decode Kernel.image 0xc8 = some (readVec 8 8 1 6 0, 7) := by
  decide +kernel
private theorem combine : decode Kernel.image 0xcf =
    some (regs (lanes 3 (mix 0) (mix 1) (.c 0)), 4) := by decide +kernel
private theorem cross : decode Kernel.image 0xd3 = some (mul 3 2 0, 6) := by decide +kernel

def pointer (s : State) := s.reg 8 + s.reg 1

def events (base p : W) : List Event :=
  [⟨base+0xb6, p, 16, false, []⟩, quiet (base+0xbc), quiet (base+0xc2),
   ⟨base+0xc8, p+8, 8, false, []⟩, quiet (base+0xcf), quiet (base+0xd3)]

theorem plain (base p : W) : ∀ e ∈ events base p, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨⟨0xb6, 0xc4, rfl, rfl, by decide⟩, nofun⟩, Ordinary.silent ?_, Ordinary.silent ?_,
    ⟨⟨0xc8, 0xc4, rfl, rfl, by decide⟩, nofun⟩, Ordinary.silent ?_, Ordinary.silent ?_⟩
  all_goals decide +kernel

private def put (s : State) (nx : W) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg (lanes d lo hi 0), s.mem, nx⟩

private theorem readStep {s : State} {u : Choices} {a n size align d high : Nat} {disp p base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (readVec disp size align d high, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 1 + (s.reg 8 + disp) = p) (ok : p.toNat % align = 0)
    (k : Runs (put s (base + BitVec.ofNat 64 (a+n)) d (s.mem.word p size 0)
      (s.mem.word p size high)) (fun i => u (i+1)) es P) :
    Runs s u (⟨base + BitVec.ofNat 64 a, p, size, false, []⟩ :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl inst hm pc]
  simp only [readVec, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
    Op.eval, pc, ptr, ok]
  rfl

private theorem mulStep {s : State} {u : Choices} {a n d b i : Nat} {base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (mul d b i, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : Runs (put s (base + BitVec.ofNat 64 (a+n)) d
      (Op.clmulLo.eval (s.reg (.v 3 i)) (s.reg (.v b i)) 0)
      (Op.clmulHi.eval (s.reg (.v 3 i)) (s.reg (.v b i)) 0))
      (fun j => u (j+1)) es P) :
    Runs s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl inst hm pc, ← pc]
  rfl

private theorem mixStep {s : State} {u : Choices} {base : W}
    {es : List Event} {P : State → Prop}
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xcf)
    (k : Runs (put s (base+0xd3) 3
      (s.reg (.v 6 0) ^^^ s.reg (.v 3 0)) (s.reg (.v 6 1) ^^^ s.reg (.v 3 1)))
      (fun j => u (j+1)) es P) :
    Runs s u (quiet (base+0xcf) :: es) P := by
  refine cons ?_ k
  rw [stepAt rfl combine hm pc, ← pc]
  rfl

private theorem frame {r d : Nat} {s : State} {nx lo hi : W} (hd : 3 ≤ d ∧ d ≤ 6)
    (out : r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) : (put s nx d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 56 ∨ 88 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [put, lanes, setAll, keep, ite_false]

def lo (s : State) := s.mem.word (pointer s) 16 0
def hi (s : State) := s.mem.word (pointer s) 16 1

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0xd9
  mem : t.mem = s.mem
  x4lo : t.reg (.v 4 0) = Op.clmulLo.eval (lo s) (s.reg (.v 1 0)) 0
  x4hi : t.reg (.v 4 1) = Op.clmulHi.eval (lo s) (s.reg (.v 1 0)) 0
  x5lo : t.reg (.v 5 0) = Op.clmulLo.eval (hi s) (s.reg (.v 1 1)) 0
  x5hi : t.reg (.v 5 1) = Op.clmulHi.eval (hi s) (s.reg (.v 1 1)) 0
  x3lo : t.reg (.v 3 0) = Op.clmulLo.eval (hi s ^^^ lo s) (s.reg (.v 2 0)) 0
  x3hi : t.reg (.v 3 1) = Op.clmulHi.eval (hi s ^^^ lo s) (s.reg (.v 2 0)) 0
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xb6)
    (aligned : (pointer s).toNat % 16 = 0) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, events base (pointer s)) ∧
      Post base s t := by
  change Runs s u (events base (pointer s)) (Post base s)
  unfold events
  refine readStep (base := base) load hm pc ?_ aligned ?_
  · rw [show s.reg 8 + 0 = s.reg 8 by exact BitVec.add_zero _, BitVec.add_comm]; rfl
  refine mulStep (base := base) low hm rfl ?_
  refine mulStep (base := base) high hm rfl ?_
  refine readStep (base := base) broadcast hm rfl ?_ (Nat.mod_one _) ?_
  · change s.reg 1 + (s.reg 8 + 8) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (s.reg 1)]; rfl
  refine mixStep (base := base) hm rfl ?_
  refine mulStep (base := base) cross hm rfl ?_
  have same : s.mem.word (pointer s + 8) 8 0 = hi s := by
    simp only [hi, Mem.word, Nat.mul_zero, BitVec.add_zero]
    rfl
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← same]; rfl
  · rw [← same]; rfl
  · intro r out
    simp (disch := decide) only [frame _ out]

end Hinoki.ProductStart
