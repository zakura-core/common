import Kernels.BinaryField.X86.ShiftedPclLayout

namespace Kernels.BinaryField.X86.ShiftedPcl
open Isa Isa.Core Machine Spec.F128
open Pcl (put next vector load addr)
open ShiftedScalar (cl c0 c1)

private theorem keeps {s : State} {nx lo hi : W} {d r : Nat}
    (hd : 3 ≤ d ∧ d < 7) (out : r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) :
    (put s nx d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 2) : r ≠ Loc.v d i := by
    change r < 56 ∨ 88 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  simp (disch := decide) only [put,setAll,keep,ite_false]

section Steps
variable {s : State} {u : Choices} {b : W} {I : Image} {bmi : Bool}
    {a n d : Nat} {es : List Event} {P : State → Prop}

private theorem read {p : W}
    (h : Layout I) (hm : I.In b s.mem) (pc : s.rip = b + 96)
    (ptr : s.reg 0 + (s.reg 7 + 0) = p) (ok : p.toNat % 16 = 0)
    (k : Scan.Runs bmi (put s (b+101) 3 (s.mem.word p 16 0) (s.mem.word p 16 1))
       (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b+96,p,16,false,[]⟩ :: es) P := by
  refine next (Scan.atOffset bmi h.x h.input hm pc ?_) k
  simp only [load, Pcl.addr, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
    Op.eval, pc, ptr, ok]
  rfl

end Steps

structure Scalar (s : State) (c d : W) : Prop where
  lo : s.reg (.v 0 0) = c
  shiftedLo : s.reg (.v 0 1) = c0 d
  hi : s.reg (.v 1 0) = d
  shiftedHi : s.reg (.v 1 1) = c1 c d
  residue : s.reg (.v 2 0) = 0x87

def calculation (b p : W) :=
  [⟨b+96,p,16,false,[]⟩,
  quiet (b+101), quiet (b+105), quiet (b+111), quiet (b+115),
  quiet (b+121), quiet (b+125), quiet (b+129), quiet (b+135),
  quiet (b+141), quiet (b+145), quiet (b+149), quiet (b+155),
  quiet (b+160), quiet (b+164)]

private def value (a b c x d y r : W) : Element :=
  let p := cl a c
  let q := cl b x
  let l := (q.1 ^^^ p.1, q.2 ^^^ p.2)
  let u := cl a d
  let v := cl b y
  let h := (v.1 ^^^ u.1, v.2 ^^^ u.2)
  let z := cl h.2 r
  (h.1 ^^^ l.2 ^^^ z.2) ++ (0#64 ^^^ l.1 ^^^ z.1)

private theorem value_eq (a b c d : W) :
    value a b c (c0 d) d (c1 c d) 0x87 = mul (b ++ a) (d ++ c) := by
  rw [← ShiftedScalar.value_eq]
  simp only [value, ShiftedScalar.value, BitVec.xor_comm]
  congr 1 <;> ac_rfl

def Keeps (s t : State) := ∀ r : Loc, (r < Loc.v 3 0 ∨ Loc.v 7 0 ≤ r) → t.reg r = s.reg r
private def result (t : State) := t.reg (.v 3 1) ++ t.reg (.v 3 0)

private theorem calculate {I : Image} {b p c d : W} {s : State} (h : Layout I)
    (hm : I.In b s.mem) (pc : s.rip = b+96)
    (ptr : s.reg 0 + (s.reg 7 + 0) = p) (ok : p.toNat % 16 = 0)
    (sc : Scalar s c d) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (calculation b p) (fun t => t.rip = b+168 ∧ t.mem = s.mem ∧
      result t = mul (Single.loadElement s.mem p) (d ++ c) ∧ Keeps s t) := by
  unfold calculation
  refine read h hm pc ptr ok ?_
  refine vector (b := b) h.x h.duplicate hm rfl ?_
  refine vector (b := b) h.x h.low hm rfl ?_
  refine vector (b := b) h.x h.saveHigh hm rfl ?_
  refine vector (b := b) h.x h.shiftedLo hm rfl ?_
  refine vector (b := b) h.x h.addLow hm rfl ?_
  refine vector (b := b) h.x h.dup hm rfl ?_
  refine vector (b := b) h.x h.high hm rfl ?_
  refine vector (b := b) h.x h.shiftedHi hm rfl ?_
  refine vector (b := b) h.x h.addHigh hm rfl ?_
  refine vector (b := b) h.x h.prep hm rfl ?_
  refine vector (b := b) h.x h.reduceHi hm rfl ?_
  refine vector (b := b) h.x h.shift hm rfl ?_
  dsimp only
  rw [Single.zero_eq, Single.shift_eq]
  refine vector (b := b) h.x h.addShift hm rfl ?_
  refine vector (b := b) h.x h.addSecond hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,?_,?_⟩
  · change value (s.mem.word p 16 0) (s.mem.word p 16 1) (s.reg (.v 0 0))
      (s.reg (.v 0 1)) (s.reg (.v 1 0)) (s.reg (.v 1 1)) (s.reg (.v 2 0)) = _
    rw [sc.lo, sc.shiftedLo, sc.hi, sc.shiftedHi, sc.residue, value_eq]
    rfl
  · intro r hr
    simp (disch := decide) only [keeps _ hr]

def stepEvents (b p q : W) := calculation b p ++ [⟨b+168,q,16,true,[]⟩]

theorem step {I : Image} {b p q c d : W} {s : State} (h : Layout I)
    (hm : I.In b s.mem) (pc : s.rip = b+96)
    (src : s.reg 7 + s.reg 0 = p) (dst : s.reg 2 + s.reg 0 = q)
    (ap : p.toNat % 16 = 0) (aq : q.toNat % 16 = 0)
    (sc : Scalar s c d) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 16 u s = some (t,stepEvents b p q) ∧ t.rip = b+173 ∧
      t.mem = Single.storeElement s.mem q (mul (Single.loadElement s.mem p) (d ++ c)) ∧
      Keeps s t := by
  have ptr : s.reg 0 + (s.reg 7 + 0) = p := by
    rw [show s.reg 7 + 0 = s.reg 7 by exact BitVec.add_zero _,BitVec.add_comm,src]
  obtain ⟨v,run,rip,mem,prod,k⟩ := calculate h hm pc ptr ap sc bmi u
  let z : State := ⟨v.reg,Single.storeElement v.mem q (result v),b+173⟩
  have addrEq : v.reg 0 + (v.reg 2 + 0) = q := by
    rw [show v.reg 2 + 0 = v.reg 2 by exact BitVec.add_zero _,k 0 (by decide),
      k 2 (by decide),BitVec.add_comm,dst]
  have last : Scan.step bmi (u 15) v = some (z,[⟨b+168,q,16,true,[]⟩]) := by
    refine Scan.atOffset bmi h.x h.output (by rw [mem]; exact hm) rip ?_
    simp only [store, Pcl.addr, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval,
      Op.eval, rip, addrEq, aq, z, Single.storeElement, result, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]
    rfl
  have done : Scan.run bmi 1 (fun i => u (i+15)) v =
      some (z,[⟨b+168,q,16,true,[]⟩]) := by rw [Scan.run,last]; rfl
  refine ⟨z,Scan.append run done,rfl,?_,k⟩
  change Single.storeElement v.mem q (result v) = _
  rw [mem,prod]

end Kernels.BinaryField.X86.ShiftedPcl
