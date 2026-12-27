import Machine.Segment

/-! Legacy XMM instructions write two 64-bit lanes and preserve the upper
lanes. The packing lemmas recover the source word from the byte and
doubleword selections used by PSLLDQ and PSHUFD. -/
namespace Hinoki.Pcl.ProductSteps
open Isa Isa.Core Machine

def lanes {α : Type} (d : Nat) (lo hi : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi)]

def vec (d : Nat) (lo hi : E) := regs (lanes d lo hi)
def shuffle (r : Nat) := X86.Vec.pack 32 (fun i => (E.reg (.v r 1)).ext (32*i) 32) 0
def mix (a b i : Nat) := E.xor (.reg (.v a i)) (.reg (.v b i))
def xorVec (a b : Nat) := vec a (mix a b 0) (mix a b 1)
def copy (a b : Nat) := vec a (.reg (.v b 0)) (.reg (.v b 1))
def multiply (a b i j : Nat) : Micro :=
  let x := E.reg (.v a i)
  let y := E.reg (.v b j)
  vec a (.op2 .clmulLo x y) (.op2 .clmulHi x y)
def zeros := X86.Vec.pack 8 (fun _ => .c 0) 0
def shifted (r : Nat) := X86.Vec.pack 8 (fun i => (E.reg (.v r 0)).ext (8*i) 8) 0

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

def eval (s : State) (next : W) := E.eval (fun _ => 0) next s.reg (fun _ => 0)

theorem shuffle_eq (s : State) (next : W) (r : Nat) :
    eval s next (shuffle r) = s.reg (.v r 1) := by
  let x := s.reg (.v r 1)
  change part x 0 32 ||| part x 32 32 = x
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_or, part_bit _ _ _ _ bound]
  grind

theorem shift_eq (s : State) (next : W) (r : Nat) :
    eval s next (shifted r) = s.reg (.v r 0) := by
  let x := s.reg (.v r 0)
  change part x 0 8 ||| (part x 8 8 ||| (part x 16 8 ||| (part x 24 8 |||
    (part x 32 8 ||| (part x 40 8 ||| (part x 48 8 ||| part x 56 8)))))) = x
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [BitVec.getLsbD_or, part_bit _ _ _ _ bound]
  grind

theorem zero_eq (s : State) (next : W) : eval s next zeros = 0 := by
  simp [eval, zeros, X86.Vec.pack, X86.Vec.orAll, List.range_succ, E.shl, E.ext,
    E.or, E.op2, E.op1, E.nat, E.c, E.eval, Src.eval, Op.eval, W.ext]

def write (s : State) (next : W) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg (lanes d lo hi), s.mem, next⟩

theorem vecStep {I : Image} {s : State} {u : Choices} {a n d : Nat} {lo hi : E} {base : W}
    {es : List Event} {P : State → Prop}
    (x : I.a64 = false) (inst : decode I a = some (vec d lo hi, n))
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : let next := base + BitVec.ofNat 64 (a+n)
         Runs (write s next d (eval s next lo) (eval s next hi)) (fun i => u (i+1)) es P) :
    Runs s u (quiet s.rip :: es) P :=
  regStep x inst hm pc k

theorem keeps (s : State) (next lo hi : W) {d r : Nat}
    (out : r < Loc.v d 0 ∨ Loc.v (d+1) 0 ≤ r) :
    (write s next d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 2) : r ≠ Loc.v d i := by
    change r < 32 + 8*d + 0 ∨ 32 + 8*(d+1) + 0 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [write, lanes, setAll, keep, ite_false]

end Hinoki.Pcl.ProductSteps
