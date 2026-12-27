import Hinoki.Pcl.ProductSteps
import Hinoki.Product
import Machine.ScanStep
import Spec.BasisTrace

/-! The two builds choose different operands and register allocations.
These lemmas execute one decoded instruction in either build. The VEX
forms clear the six 64-bit lanes above XMM, while legacy writes leave
them unchanged. -/
namespace Hinoki.InitProductSteps
open Isa Isa.Core Machine Spec.F128
open Pcl.ProductSteps (shuffle shifted zeros mix eval shuffle_eq shift_eq zero_eq)

def lanes {α : Type} (vex : Bool) (d : Nat) (lo hi z : α) : List (Loc × α) :=
  [(.v d 0, lo), (.v d 1, hi)] ++ if vex then
    [(.v d 2, z), (.v d 3, z), (.v d 4, z), (.v d 5, z), (.v d 6, z), (.v d 7, z)]
  else []

def put (s : State) (nx : W) (vex : Bool) (d : Nat) (lo hi : W) : State :=
  ⟨setAll s.reg (lanes vex d lo hi 0), s.mem, nx⟩

def vec (vex : Bool) (d : Nat) (x y : E) := regs (lanes vex d x y (.c 0))
def copyVec (d r : Nat) := vec false d (.reg (.v r 0)) (.reg (.v r 1))
def xorVec (vex : Bool) (d r q : Nat) := vec vex d (mix r q 0) (mix r q 1)
def shuf (vex : Bool) (d r : Nat) := vec vex d (shuffle r) (shuffle r)
def shift (vex : Bool) (d : Nat) := vec vex d zeros (shifted d)
def product (vex : Bool) (d r i q j : Nat) : Micro :=
  let x := E.reg (.v r i)
  let y := E.reg (.v q j)
  vec vex d (.op2 .clmulLo x y) (.op2 .clmulHi x y)
def load (vex : Bool) (d r q : Nat) (disp : W) (size align high : Nat) : Micro :=
  { acc := some { addr := .add (.reg r) (.add (.reg q) (.c disp)), size, align, load := true },
    sets := lanes vex d (.m 0) (.m high) (.c 0) }

variable {vex bmi1 : Bool} {s t : State} {I : Image} {a n d r q i j : Nat}
  {base : W} {u : Choices} {es : List Event} {P : State → Prop}

theorem keeps {nx lo hi : W} (hd : 3 ≤ d ∧ d ≤ 7)
    (out : r < Loc.v 3 0 ∨ Loc.v 8 0 ≤ r) : (put s nx vex d lo hi).reg r = s.reg r := by
  have keep (i : Nat) (hi : i < 8) : r ≠ Loc.v d i := by
    change r < 56 ∨ 96 ≤ r at out
    change r ≠ 32 + 8*d + i
    omega
  cases vex <;> simp (disch := decide) only [put, lanes, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_true, ite_false, setAll, keep]

private theorem prepend {e : Event} (h : Scan.step bmi1 (u 0) s = some (t,[e]))
    (k : Scan.Runs bmi1 t (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (e :: es) P := by
  obtain ⟨v, r, done⟩ := k
  exact ⟨v, Scan.cons h r, done⟩

theorem readStep {disp p : W} {size align high : Nat}
    (inst : Scan.Decodes I a n (load vex d r q disp size align high))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg r + (s.reg q + disp) = p) (ok : p.toNat % align = 0)
    (k : Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) vex d
        (s.mem.word p size 0) (s.mem.word p size high)) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (⟨base + BitVec.ofNat 64 a, p, size, false, []⟩ :: es) P := by
  apply prepend _ k
  refine Scan.atOffset bmi1 x inst hm pc ?_
  simp only [load, Micro.step, E.add, E.op2, E.c, E.reg, E.eval, Src.eval, Op.eval, pc, ptr, ok]
  cases vex <;> rfl

private theorem vecStep {lo hi : E}
    (inst : Scan.Decodes I a n (vec vex d lo hi))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : let nx := base + BitVec.ofNat 64 (a+n)
         Scan.Runs bmi1 (put s nx vex d (eval s nx lo) (eval s nx hi)) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  apply prepend _ k
  refine Scan.atOffset bmi1 x inst hm pc ?_
  rw [← pc]
  cases vex <;> rfl

theorem copyStep (inst : Scan.Decodes I a n (copyVec d r))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) false d
      (s.reg (.v r 0)) (s.reg (.v r 1))) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P :=
  vecStep inst x hm pc k

theorem xorStep (inst : Scan.Decodes I a n (xorVec vex d r q))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) vex d
      (s.reg (.v r 0) ^^^ s.reg (.v q 0)) (s.reg (.v r 1) ^^^ s.reg (.v q 1)))
      (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P :=
  vecStep inst x hm pc k

theorem shuffleStep (inst : Scan.Decodes I a n (shuf vex d r))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) vex d
      (s.reg (.v r 1)) (s.reg (.v r 1))) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  refine vecStep inst x hm pc ?_
  dsimp only [shuf]
  rw [shuffle_eq]
  exact k

theorem shiftStep (inst : Scan.Decodes I a n (shift vex d))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) vex d
      0 (s.reg (.v d 0))) (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  refine vecStep inst x hm pc ?_
  dsimp only [shift]
  rw [zero_eq, shift_eq]
  exact k

theorem productStep (inst : Scan.Decodes I a n (product vex d r i q j))
    (x : I.a64 = false) (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (k : let p := times (s.reg (.v r i)) (s.reg (.v q j))
         Scan.Runs bmi1 (put s (base + BitVec.ofNat 64 (a+n)) vex d p.1 p.2)
         (fun j => u (j+1)) es P) :
    Scan.Runs bmi1 s u (quiet (base + BitVec.ofNat 64 a) :: es) P := by
  refine vecStep inst x hm pc ?_
  dsimp only [product]
  change Scan.Runs bmi1 (put s _ vex d (Op.clmulLo.eval _ _ 0) (Op.clmulHi.eval _ _ 0)) _ _ _
  rw [Carryless.low, Carryless.high]
  exact k

end Hinoki.InitProductSteps
