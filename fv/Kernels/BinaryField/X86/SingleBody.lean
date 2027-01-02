import Kernels.BinaryField.X86.SingleLayout
import Kernels.BinaryField.Reduction

namespace Kernels.BinaryField.X86.Single
open Isa Isa.Core Machine Spec.F128

def put (s : State) (nx : W) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg (lanes d lo hi 0), s.mem, nx⟩

def eval (s : State) (next : W) := E.eval (fun _ => 0) next s.reg (fun _ => 0)

theorem keeps {s : State} {nx lo hi : W} {d r : Nat}
    (hd : d < 5) (out : r < Loc.v 0 0 ∨ Loc.v 5 0 ≤ r) :
    (put s nx d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 32 ∨ 72 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [put, lanes, setAll, keep, ite_false]

section Steps
variable {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n d : Nat} {es : List Event} {P : State → Prop}

theorem next {t : State} {e : Event}
    (one : Scan.step bmi (u 0) s = some (t,[e]))
    (rest : Scan.Runs bmi t (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (e :: es) P := by
  obtain ⟨v,run,post⟩ := rest
  exact ⟨v, Scan.cons one run, post⟩

theorem vector {lo hi : E} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (vec d lo hi))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : let nx := b + BitVec.ofNat 64 (a+n)
         Scan.Runs bmi (put s nx d (eval s nx lo) (eval s nx hi)) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

end Steps

def Kept (s t : State) := ∀ r : Loc, r ≠ 0 → (r < Loc.v 0 0 ∨ Loc.v 5 0 ≤ r) → t.reg r = s.reg r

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

def result (t : State) := t.reg (.v 0 1) ++ t.reg (.v 0 0)

def loadElement (m : Mem) (p : W) : Element := m.word p 16 1 ++ m.word p 16 0
def storeElement (m : Mem) (p : W) (v : Element) :=
  m.write p 16 [v.extractLsb' 0 64, v.extractLsb' 64 64]

end Kernels.BinaryField.X86.Single
