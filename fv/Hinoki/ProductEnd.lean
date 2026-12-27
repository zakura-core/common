import Hinoki.Ordinary

/-! Finish the carry-less product at +0xeb. PSHUFD duplicates the high
limb for the final multiply. PSLLDQ moves the original low limb into the
high half of XMM3. The multiplier in XMM0 is left arbitrary. -/
namespace Hinoki.ProductEnd
open Isa Isa.Core Machine

private def lanes {α : Type} (d : Nat) (lo hi zero : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi), (.v d 2, zero), (.v d 3, zero),
   (.v d 4, zero), (.v d 5, zero), (.v d 6, zero), (.v d 7, zero)]

private def vec (d : Nat) (lo hi : E) := regs (lanes d lo hi (.c 0))
private def shuffle := X86.Vec.pack 32 (fun i => (E.reg (.v 3 1)).ext (32*i) 32) 0
private def mix (a b i : Nat) := E.xor (.reg (.v a i)) (.reg (.v b i))
private def product (op : Op) := E.op2 op (.reg (.v 5 0)) (.reg (.v 0 0))
private def zeros := X86.Vec.pack 8 (fun _ => .c 0) 0
private def shifted := X86.Vec.pack 8 (fun i => (E.reg (.v 3 0)).ext (8*i) 8) 0

private theorem shuf : decode Kernel.image 0xeb = some (vec 6 shuffle shuffle, 5) := by
  decide +kernel
private theorem prep : decode Kernel.image 0xf0 = some (vec 5 (mix 5 6 0) (mix 5 6 1), 4) := by
  decide +kernel
private theorem mul : decode Kernel.image 0xf4 =
    some (vec 5 (product .clmulLo) (product .clmulHi), 6) := by decide +kernel
private theorem shift : decode Kernel.image 0xfa = some (vec 3 zeros shifted, 5) := by
  decide +kernel
private theorem combine : decode Kernel.image 0xff = some (vec 3 (mix 3 4 0) (mix 3 4 1), 4) := by
  decide +kernel
private theorem finish : decode Kernel.image 0x103 = some (vec 3 (mix 5 3 0) (mix 5 3 1), 4) := by
  decide +kernel

def events (base : W) :=
  [quiet (base+0xeb), quiet (base+0xf0), quiet (base+0xf4),
   quiet (base+0xfa), quiet (base+0xff), quiet (base+0x103)]

theorem plain (base : W) : ∀ e ∈ events base, Scan.Plain Kernel.image base e := by
  simp only [events, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' first | apply Ordinary.silent | apply And.intro
  all_goals decide +kernel

/-- The model extracts a byte or doubleword and truncates it once more
when packing it into a 64-bit lane. -/
private def part (x : W) (start width : Nat) := W.ext (W.ext x start width) 0 width <<< start

private theorem part_bit (x : W) (start width i : Nat) (bound : i < 64) :
    (part x start width).getLsbD i =
      if start ≤ i ∧ i < start + width then x.getLsbD i else false := by
  unfold part W.ext
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, BitVec.testBit_toNat]
  by_cases h : i < start
  · simp [h, Nat.not_le.mpr h]
  have le : start ≤ i := Nat.le_of_not_gt h
  have small : i-start < 64 := by omega
  by_cases top : i < start + width
  · simp [bound, h, small, le, top, Nat.add_sub_of_le le, show i-start < width by omega]
  · simp [bound, h, small, le, top, show ¬ i-start < width by omega]

private def eval (s : State) (next : W) := E.eval (fun _ => 0) next s.reg (fun _ => 0)

private theorem shuffle_eq (s : State) (next : W) :
    eval s next shuffle = s.reg (.v 3 1) := by
  let x := s.reg (.v 3 1)
  change part x 0 32 ||| part x 32 32 = x
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_or, part_bit _ _ _ _ bound]
  grind

private theorem shift_eq (s : State) (next : W) :
    eval s next shifted = s.reg (.v 3 0) := by
  let x := s.reg (.v 3 0)
  change part x 0 8 ||| (part x 8 8 ||| (part x 16 8 ||| (part x 24 8 |||
    (part x 32 8 ||| (part x 40 8 ||| (part x 48 8 ||| part x 56 8)))))) = x
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_or, part_bit _ _ _ _ bound]
  grind

private theorem zero_eq (s : State) (next : W) : eval s next zeros = 0 := by
  simp [eval, zeros, X86.Vec.pack, X86.Vec.orAll, List.range_succ, E.shl, E.ext,
    E.or, E.op2, E.op1, E.nat, E.c, E.eval, Src.eval, Op.eval, W.ext]

private def write (s : State) (next : W) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg (lanes d lo hi 0), s.mem, next⟩

private theorem vecStep {s : State} {u : Choices} {a n d : Nat} {lo hi : E} {base : W}
    {es : List Event} {P : State → Prop}
    (inst : decode Kernel.image a = some (vec d lo hi, n))
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : let next := base + BitVec.ofNat 64 (a+n)
         Runs (write s next d (eval s next lo) (eval s next hi)) (fun i => u (i+1)) es P) :
    Runs s u (quiet s.rip :: es) P :=
  regStep rfl inst hm pc k

private theorem keeps (s : State) (next lo hi : W) {d r : Nat}
    (hd : d = 3 ∨ d = 5 ∨ d = 6)
    (out : r < Loc.v 3 0 ∨ (Loc.v 4 0 ≤ r ∧ r < Loc.v 5 0) ∨ Loc.v 7 0 ≤ r) :
    (write s next d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 56 ∨ (64 ≤ r ∧ r < 72) ∨ 88 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [write, lanes, setAll, keep, ite_false]

structure Post (base : W) (s t : State) : Prop where
  pc : t.rip = base + 0x107
  mem : t.mem = s.mem
  low : t.reg (.v 3 0) =
    Op.clmulLo.eval (s.reg (.v 5 0) ^^^ s.reg (.v 3 1)) (s.reg (.v 0 0)) 0 ^^^ s.reg (.v 4 0)
  high : t.reg (.v 3 1) =
    Op.clmulHi.eval (s.reg (.v 5 0) ^^^ s.reg (.v 3 1)) (s.reg (.v 0 0)) 0 ^^^
      (s.reg (.v 3 0) ^^^ s.reg (.v 4 1))
  frame : ∀ r : Loc, (r < Loc.v 3 0 ∨ (Loc.v 4 0 ≤ r ∧ r < Loc.v 5 0) ∨ Loc.v 7 0 ≤ r) →
    t.reg r = s.reg r

theorem correct (s : State) (u : Choices) (base : W)
    (hm : Kernel.image.In base s.mem) (pc : s.rip = base + 0xeb) :
    ∃ t, runM X86.fetch .standard 6 u s = some (t, events base) ∧ Post base s t := by
  change Runs s u (events base) (Post base s)
  unfold events
  rw [← pc]
  apply vecStep shuf hm pc
  dsimp only
  rw [shuffle_eq]
  refine vecStep (base := base) prep hm rfl ?_
  refine vecStep (base := base) mul hm rfl ?_
  refine vecStep (base := base) shift hm rfl ?_
  dsimp only
  rw [zero_eq, shift_eq]
  refine vecStep (base := base) combine hm rfl ?_
  refine vecStep (base := base) finish hm rfl ?_
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change Op.clmulLo.eval (s.reg (.v 5 0) ^^^ s.reg (.v 3 1)) (s.reg (.v 0 0)) 0 ^^^
      (0#64 ^^^ s.reg (.v 4 0)) = _
    rw [BitVec.zero_xor]
  · rfl
  · intro r h
    repeat' rw [keeps _ _ _ _ (d := 3) (by decide) h]
    repeat' rw [keeps _ _ _ _ (d := 5) (by decide) h]
    rw [keeps _ _ _ _ (d := 6) (by decide) h]

end Hinoki.ProductEnd
