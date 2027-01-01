import Artifacts.HinokiSelfCheck.ShiftedAvxLayout

namespace Artifacts.HinokiSelfCheck.ShiftedAvx
open Isa Isa.Core Machine Kernels.BinaryField.X86 ShiftedImages
open Wide (put lanes vector half word_eq)
open Spec.F128 Kernels.BinaryField.ShiftedScalar
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

structure Ready (t : State) (b0 b1 : W) : Prop where
  lo : t.reg (.v 1 0) = b0
  shiftedLo : t.reg (.v 1 1) = c0 b1
  hi : t.reg (.v 0 0) = b1
  shiftedHi : t.reg (.v 0 1) = c1 b0 b1
  lo2 : t.reg (.v 1 2) = b0
  shiftedLo2 : t.reg (.v 1 3) = c0 b1
  hi2 : t.reg (.v 0 2) = b1
  shiftedHi2 : t.reg (.v 0 3) = c1 b0 b1
  poly : t.reg (.v 2 0) = 0x87
  poly2 : t.reg (.v 2 2) = 0x87

def calcEvents (b : W) (a : Nat) :=
  let q := fun i => quiet (b+BitVec.ofNat 64 (a+i))
  [q 0,q 6,q 12,q 16,q 22,q 28,q 32,q 38,q 43,q 47]

def Held (s t : State) := ∀ r : Loc, r < Loc.v 3 0 → t.reg r = s.reg r

theorem keep {s : State} {nx x y z w : W} {d r : Nat} (hd : 3 ≤ d)
    (out : r < Loc.v 3 0) : (put s nx d x y z w).reg r = s.reg r := by
  have ne (i : Nat) : r ≠ Loc.v d i := by
    change r < 56 at out
    change r ≠ 32+8*d+i
    omega
  simp only [put,lanes,setAll,ne,ite_false]

def KeepRight (p : Block) (s t : State) := p = .left →
  ∀ i, i < 4 → t.reg (.v 4 i) = s.reg (.v 4 i)

private theorem keep4 {s : State} {nx x y z w : W} {d i : Nat} (hd : d ≠ 4)
    (hi : i < 4) : (put s nx d x y z w).reg (.v 4 i) = s.reg (.v 4 i) := by
  have ne (j : Nat) (hj : j < 8) : Loc.v 4 i ≠ Loc.v d j := by
    change 64 + i ≠ 32+8*d+j
    omega
  simp (disch := decide) only [put,lanes,setAll,ne,ite_false]

/-- The linked code reverses the XOR inputs and shifts before adding the reduction. -/
def raw (a0 a1 b0 s0 b1 s1 r : W) : Element :=
  let p := cl a0 b0
  let q := cl a1 s0
  let u := cl a0 b1
  let v := cl a1 s1
  let z := cl (v.2 ^^^ u.2) r
  (q.2 ^^^ p.2 ^^^ (v.1 ^^^ u.1) ^^^ z.2) ++ (q.1 ^^^ p.1 ^^^ 0#64 ^^^ z.1)

theorem raw_eq (a0 a1 b0 b1 : W) :
    raw a0 a1 b0 (c0 b1) b1 (c1 b0 b1) 0x87 = mul (a1 ++ a0) (b1 ++ b0) := by
  rw [← value_eq]
  simp only [raw,value,BitVec.xor_comm]
  congr 1 <;> ac_rfl

theorem calculate {I : Image} {b c d : W} {s : State} {p : Block}
    (arch : I.a64 = false) (h : Arithmetic I p)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 p.start)
    (sc : Ready s c d) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (calcEvents b p.start) (fun t =>
      t.rip = b+BitVec.ofNat 64 (p.start+51) ∧ t.mem = s.mem ∧
      half t 3 0 = mul (half s p.data 0) (d ++ c) ∧
      half t 3 2 = mul (half s p.data 2) (d ++ c) ∧ Held s t ∧ KeepRight p s t) := by
  unfold calcEvents
  cases p <;> (
    refine vector arch h.low hm pc ?_
    refine vector (b := b) arch h.high hm rfl ?_
    refine vector (b := b) arch h.mix hm rfl ?_
    refine vector (b := b) arch h.low2 hm rfl ?_
    refine vector (b := b) arch h.high2 hm rfl ?_
    refine vector (b := b) arch h.mix2 hm rfl ?_
    refine vector (b := b) arch h.fold hm rfl ?_
    refine vector (b := b) arch h.shifted hm rfl ?_
    dsimp only
    simp only [Single.zero_eq,word_eq]
    refine vector (b := b) arch h.addShift hm rfl ?_
    refine vector (b := b) arch h.finish hm rfl ?_
    refine ⟨_,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · change raw (s.reg (.v _ 0)) (s.reg (.v _ 1)) (s.reg (.v 1 0)) (s.reg (.v 1 1))
        (s.reg (.v 0 0)) (s.reg (.v 0 1)) (s.reg (.v 2 0)) = _
      rw [sc.lo,sc.shiftedLo,sc.hi,sc.shiftedHi,sc.poly,raw_eq]
      rfl
    · change raw (s.reg (.v _ 2)) (s.reg (.v _ 3)) (s.reg (.v 1 2)) (s.reg (.v 1 3))
        (s.reg (.v 0 2)) (s.reg (.v 0 3)) (s.reg (.v 2 2)) = _
      rw [sc.lo2,sc.shiftedLo2,sc.hi2,sc.shiftedHi2,sc.poly2,raw_eq]
      rfl
    · intro r hr
      simp (disch := decide) only [keep _ hr]
    · intro e
      cases e <;> (intro i hi; simp (disch := decide) only [keep4 _ hi]))

end Artifacts.HinokiSelfCheck.ShiftedAvx
