import Callers.Hinoki.NovelBasis.LinkedCall

namespace Callers.Hinoki.NovelBasis.Linked
open Isa Isa.Core Machine Kernels.BinaryField.X86

variable {I : Image} {s t : State} {b : W} {i n : Nat} {q : Config}

def normTrace (q : Config) : List Event :=
  if q.avx then [⟨q.base+320,q.sp+0,8,false,[]⟩, quiet (q.base+324)]
  else [quiet (q.base+338),quiet (q.base+341),quiet (q.base+347)]

def normCost (q : Config) := if q.avx then 2 else 3
def backTrace (q : Config) :=
  if q.avx then [quiet (q.base+442),quiet (q.base+446),quiet (q.base+449)]
  else [quiet (q.base+479),quiet (q.base+483),quiet (q.base+486),quiet (q.base+490)]
def backCost (q : Config) := if q.avx then 3 else 4

def Hold (s t : State) := ∀ r ∈ [2,3,4,5,13,14,15,Loc.mxcsr], t.reg r = s.reg r

theorem avxNorm (h : AvxTail I) (hm : I.In b s.mem) (pc : s.rip = b+320)
    (index : s.reg 13 = BitVec.ofNat 64 i) (len : s.mem.word (s.reg 4) 8 0 = BitVec.ofNat 64 n)
    (lt : i < n) (bound : n < 2^64) (mode : Bool) (u : Choices) :
    Scan.Runs mode s u [⟨b+320,s.reg 4+0,8,false,[]⟩,quiet (b+324)] (fun t =>
      t.rip = b+330 ∧ t.mem = s.mem ∧ t.reg 12 = s.reg 12 ∧ Hold s t) := by
  refine stackStep h.x h.norm hm pc ?_
  refine skipEq (b := b) h.x h.panicNorm hm rfl ?_ ⟨_,rfl,rfl,rfl,rfl,?_⟩
  · rw [checkInv,show s.reg 4+0 = s.reg 4 by exact BitVec.add_zero _]
    exact unequal len index lt bound
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> rfl

theorem pclNorm (h : PclTail I) (hm : I.In b s.mem) (pc : s.rip = b+338)
    (index : s.reg 12 = BitVec.ofNat 64 i) (len : s.reg 3 = BitVec.ofNat 64 n)
    (lt : i < n) (bound : n < 2^64) (mode : Bool) (u : Choices) :
    Scan.Runs mode s u [quiet (b+338),quiet (b+341),quiet (b+347)] (fun t =>
      t.rip = b+350 ∧ t.mem = s.mem ∧ t.reg 12 = s.reg 12 + 1 ∧ Hold s t) := by
  refine Wide.reg h.x h.norm hm pc ?_
  refine skipEq (b := b) h.x h.panicNorm hm rfl (unequal len index lt bound) ?_
  refine Wide.reg (b := b) h.x h.increment hm rfl ?_
  refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> rfl

private theorem branch {a : Nat} {d : W} {mode : Bool} {u : Choices} {P : State → Prop}
    (x : I.a64 = false) (inst : Scan.Decodes I a 6 (SliceGuard.jne d))
    (disp : BitVec.ofNat 64 (a+6)+d = 112)
    (hm : I.In b s.mem) (pc : s.rip = b+BitVec.ofNat 64 a)
    (flag : s.reg .zf = W.ofBool (decide (BitVec.ofNat 64 n - BitVec.ofNat 64 i = 0)))
    (le : i ≤ n) (bound : n < 63)
    (post : P {s with rip := if i = n then b+BitVec.ofNat 64 (a+6) else b+112}) :
    Scan.Runs mode s u [quiet (b+BitVec.ofNat 64 a)] P := by
  refine Pcl.next (Scan.atOffset mode x inst hm pc ?_) ⟨_,rfl,post⟩
  let nx := b+BitVec.ofNat 64 (a+6)
  change some ({s with rip := if W.ofBool (decide (s.reg .zf = 0)) = 0 then nx else nx+d},
    quiet s.rip) = _
  have target : nx+d = b+112 := by unfold nx; rw [BitVec.add_assoc,disp]
  rw [target,pc,flag]
  by_cases eq : i = n
  · rw [ite_eq_left eq,eq,BitVec.sub_self]; rfl
  · rw [ite_eq_right eq,unequal (j := n) (k := i) rfl rfl (by omega) (by omega)]; rfl

def Keeps (s t : State) := ∀ r ∈ [2,3,4,5,12,13,14,Loc.mxcsr], t.reg r = s.reg r

theorem avxBack (h : AvxTail I) (hm : I.In b s.mem) (pc : s.rip = b+442)
    (idx : s.reg 13 = BitVec.ofNat 64 (i+1)) (lim : s.reg 5 = BitVec.ofNat 64 n)
    (lt : i < n) (bound : n < 63) (mode : Bool) (u : Choices) :
    Scan.Runs mode s u [quiet (b+442),quiet (b+446),quiet (b+449)] (fun t =>
      t.rip = (if i+1 = n then b+455 else b+112) ∧ t.mem = s.mem ∧
      t.reg 15 = s.reg 15 + 16 ∧ t.reg (.v 5 0) = s.reg (.v 5 0) ∧ Keeps s t) := by
  refine Wide.reg h.x h.advance hm pc ?_
  refine Wide.reg (b := b) h.x h.stop hm rfl ?_
  refine branch (b := b) h.x h.back rfl hm rfl ?_ lt bound ⟨rfl,rfl,rfl,rfl,?_⟩
  · rw [← idx,← lim]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> rfl

theorem pclBack (h : PclTail I) (hm : I.In b s.mem) (pc : s.rip = b+479)
    (idx : s.reg 12 = BitVec.ofNat 64 (i+1)) (lim : s.reg 13 = BitVec.ofNat 64 n)
    (lt : i < n) (bound : n < 63) (mode : Bool) (u : Choices) :
    Scan.Runs mode s u [quiet (b+479),quiet (b+483),quiet (b+486),quiet (b+490)] (fun t =>
      t.rip = (if i+1 = n then b+496 else b+112) ∧ t.mem = s.mem ∧
      t.reg 15 = s.reg 15 + 16 ∧ t.reg (.v 4 0) = s.reg (.v 2 0) ∧ Keeps s t) := by
  refine Wide.reg h.x h.advance hm pc ?_
  refine Wide.reg (b := b) h.x h.stop hm rfl ?_
  refine Wide.reg (b := b) h.x h.copy hm rfl ?_
  refine branch (b := b) h.x h.back rfl hm rfl ?_ lt bound ⟨rfl,rfl,rfl,rfl,?_⟩
  · rw [← idx,← lim]; rfl
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> rfl

end Callers.Hinoki.NovelBasis.Linked
