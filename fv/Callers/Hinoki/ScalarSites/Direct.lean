import Kernels.BinaryField.X86.WideSetup

/-! A straight-line caller segment starts at the first argument move.
`Invoked` records the CALL relative to memory after any caller spill.
The spill proofs relate that memory to the original caller state. -/
namespace Callers.Hinoki.ScalarSites
open Isa Isa.Core Machine Kernels.BinaryField.X86

structure Args where
  src : W
  dst : W
  len : W
  factor : Spec.F128.Element

structure Site where
  avx : Bool
  image : Image
  offset : Nat
  disp : W
  top : Bool

def Site.ret (c : Site) (b : W) := b + BitVec.ofNat 64 (c.offset+5)
def Site.target (c : Site) (b : W) := c.ret b + c.disp
def push (s : State) (ret : W) := s.mem.write (s.reg 4-8) 8 [ret]

structure Invoked (c : Site) (q : Args) (s t : State) : Prop where
  pc : t.rip = c.target s.rip
  stack : t.reg 4 = s.reg 4 - 8
  src : t.reg 7 = q.src
  dst : t.reg 2 = q.dst
  length : t.reg 6 = q.len
  equal : t.reg 1 = t.reg 6
  scalar : t.reg 9 ++ t.reg 8 = q.factor
  mem : t.mem = push s (c.ret s.rip)
  t14 : c.top = true → t.reg 14 = s.reg 14
  t15 : c.top = true → t.reg 15 = s.reg 15
  mx : t.reg Loc.mxcsr = s.reg Loc.mxcsr

structure Resumed (c : Site) (q : Args) (s z : State) : Prop where
  pc : z.rip = c.ret s.rip
  stack : z.reg 4 = s.reg 4
  t14 : c.top = true → z.reg 14 = s.reg 14
  t15 : c.top = true → z.reg 15 = s.reg 15
  mx : z.reg Loc.mxcsr = s.reg Loc.mxcsr
  result : ∀ j, j < q.len.toNat → Single.loadElement z.mem (Pcl.ptr q.dst j) =
    Spec.F128.mul (Single.loadElement s.mem (Pcl.ptr q.src j)) q.factor
  frame : ∀ a, ¬ Within a (s.reg 4 - 32) 32 → ¬ Within a q.dst (16*q.len.toNat) →
    z.mem a = s.mem a

def read (d r : Loc) (o : W) (leak : Bool) : Micro :=
  { acc := some { addr := .add (.reg r) (.c o), size := 8, load := true },
    sets := [(d,.m 0)], leaks := if leak then [.m 0] else [] }

def loadEvent (pc p v : W) (leak : Bool) : Event :=
  ⟨pc,p,8,false,if leak then [v] else []⟩

def direct (disp : W) := X86.pushWord .next (.jump (.add .next (.c disp)))

variable {I : Image} {b : W} {s : State} {a n : Nat} {u : Choices}
  {bmi : Bool} {P : State → Prop}

theorem load {p v : W} {r d : Loc} {o : W} {leak : Bool} {es : List Event}
    (x : I.a64 = false) (inst : Scan.Decodes I a n (read d r o leak))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (addr : s.reg r+o = p) (val : s.mem.word p 8 0 = v)
    (k : Scan.Runs bmi
      ⟨fun l => if l = d then v else s.reg l,
        s.mem,b+BitVec.ofNat 64 (a+n)⟩ (fun j => u (j+1)) es P) :
    Scan.Runs bmi s u (loadEvent (b+BitVec.ofNat 64 a) p v leak :: es) P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) k
  rw [← val,← addr]
  cases leak <;> simp only [read,loadEvent,Micro.step,Nat.mod_one,List.map_cons,List.map_nil,
    List.append_nil,E.add,E.op2,E.reg,E.m,E.c,E.eval,Src.eval,Op.eval,pc,ite_true,
    Bool.false_eq_true,ite_false] <;> rfl

theorem call {disp : W} (x : I.a64 = false) (inst : Scan.Decodes I a 5 (direct disp))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : let ret := b + BitVec.ofNat 64 (a+5)
         P ⟨fun l => if l = 4 then s.reg 4-8 else s.reg l,push s ret,ret+disp⟩) :
    Scan.Runs bmi s u [⟨b+BitVec.ofNat 64 a,s.reg 4-8,8,true,[]⟩] P := by
  refine Pcl.next (Scan.atOffset bmi x inst hm pc ?_) ⟨_,rfl,k⟩
  rw [← pc]
  simp only [direct,X86.pushWord,Micro.step,Nat.mod_one]
  rfl

theorem pushed (s : State) (ret : W) : (push s ret).word (s.reg 4-8) 8 0 = ret := by
  apply Abi.eq_of_bytes
  intro j hj
  rw [← Abi.word_byte _ _ _ _ _ hj (by omega),push,Mem.write,BitVec.add_comm (s.reg 4-8),
    BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
  rw [Nat.mul_zero,Nat.zero_add]

end Callers.Hinoki.ScalarSites
