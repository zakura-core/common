import Kernels.BinaryField.X86.Odd

/-! Common System V epilogue, parameterized by its offset in the two
linked images. The standard observer reports the six reloaded values. -/
namespace Callers.Hinoki.NovelBasis.End
open Isa Isa.Core Machine Kernels.BinaryField.X86

def release :=
  let v := E.add (.reg 4) (.c 72)
  (4,v) :: X86.addFlags 64 (.reg 4) (.c 72) (.c 0) v

def pop (r : Loc) : Micro :=
  { acc := some { addr := .reg 4, size := 8, load := true },
    sets := [(4,.add (.reg 4) (.c 8)),(r,.m 0)], leaks := [.m 0] }

structure Layout (I : Image) (a : Nat) : Prop where
  x : I.a64 = false
  free : Scan.Decodes I a 4 (regs release)
  bx : Scan.Decodes I (a+4) 1 (pop 3)
  r12 : Scan.Decodes I (a+5) 2 (pop 12)
  r13 : Scan.Decodes I (a+7) 2 (pop 13)
  r14 : Scan.Decodes I (a+9) 2 (pop 14)
  r15 : Scan.Decodes I (a+11) 2 (pop 15)
  bp : Scan.Decodes I (a+13) 1 (pop 5)
  ret : Scan.Decodes I (a+14) 1 Odd.ret

def reload (m : Mem) (pc p : W) : Event := ⟨pc,p,8,false,[m.word p 8 0]⟩
def events (base sp : W) (a : Nat) (m : Mem) : List Event :=
  let atPc := fun k => base + BitVec.ofNat 64 (a+k)
  [quiet (atPc 0), reload m (atPc 4) (sp+72), reload m (atPc 5) (sp+80),
   reload m (atPc 7) (sp+88), reload m (atPc 9) (sp+96),
   reload m (atPc 11) (sp+104), reload m (atPc 13) (sp+112), ⟨atPc 14,sp+120,8,false,[]⟩]

def popped (s : State) (nx p : W) (r : Loc) : State :=
  ⟨setAll s.reg [(4,p+8),(r,s.mem.word p 8 0)],s.mem,nx⟩

theorem popStep {s : State} {u : Choices} {a n : Nat} {r : Loc} {p base : W}
    {I : Image} {bmi : Bool} {es : List Event} {P : State → Prop} (x : I.a64 = false)
    (inst : Scan.Decodes I a n (pop r))
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 4 = p)
    (k : Scan.Runs bmi (popped s (base + BitVec.ofNat 64 (a+n)) p r) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (reload s.mem (base + BitVec.ofNat 64 a) p :: es) P := by
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) k
  rw [← ptr,← pc]
  simp only [pop,Micro.step,Nat.mod_one]
  rfl

def returned (s : State) (p : W) : State :=
  ⟨setAll s.reg [(4,p+8)], s.mem, s.mem.word p 8 0⟩

theorem retStep {s : State} {u : Choices} {a : Nat} {p base : W}
    {I : Image} {bmi : Bool} {P : State → Prop} (x : I.a64 = false)
    (inst : Scan.Decodes I a 1 Odd.ret)
    (hm : I.In base s.mem) (pc : s.rip = base + BitVec.ofNat 64 a)
    (ptr : s.reg 4 = p) (k : P (returned s p)) :
    Scan.Runs bmi s u [⟨base + BitVec.ofNat 64 a,p,8,false,[]⟩] P := by
  refine Single.next (t := returned s p) (Scan.atOffset bmi x inst hm pc ?_) ⟨_,rfl,k⟩
  rw [← ptr,← pc]
  simp only [Odd.ret,Micro.step,Nat.mod_one]
  rfl

structure Post (s t : State) : Prop where
  pc : t.rip = s.mem.word (s.reg 4+120) 8 0
  sp : t.reg 4 = s.reg 4+128
  bx : t.reg 3 = s.mem.word (s.reg 4+72) 8 0
  r12 : t.reg 12 = s.mem.word (s.reg 4+80) 8 0
  r13 : t.reg 13 = s.mem.word (s.reg 4+88) 8 0
  r14 : t.reg 14 = s.mem.word (s.reg 4+96) 8 0
  r15 : t.reg 15 = s.mem.word (s.reg 4+104) 8 0
  bp : t.reg 5 = s.mem.word (s.reg 4+112) 8 0
  mxcsr : t.reg Loc.mxcsr = s.reg Loc.mxcsr
  mem : t.mem = s.mem

theorem correct {I : Image} {a : Nat} {b : W} {s : State} (h : Layout I a)
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 8 u s = some (t,events b (s.reg 4) a s.mem) ∧ Post s t := by
  let v := update s (b + BitVec.ofNat 64 (a+4)) (u 0) release []
  have one : Scan.step bmi (u 0) s = some (v,[quiet (b + BitVec.ofNat 64 a)]) := by
    rw [← pc]
    exact Scan.atOffset bmi h.x h.free hm pc rfl
  change Scan.Runs bmi s u (events b (s.reg 4) a s.mem) (Post s)
  unfold events
  refine Single.next one ?_
  refine popStep (base := b) h.x h.bx hm rfl rfl ?_
  refine popStep (base := b) h.x h.r12 hm rfl (BitVec.add_assoc (s.reg 4) 72 8) ?_
  refine popStep (base := b) h.x h.r13 hm rfl (BitVec.add_assoc (s.reg 4) 80 8) ?_
  refine popStep (base := b) h.x h.r14 hm rfl (BitVec.add_assoc (s.reg 4) 88 8) ?_
  refine popStep (base := b) h.x h.r15 hm rfl (BitVec.add_assoc (s.reg 4) 96 8) ?_
  refine popStep (base := b) h.x h.bp hm rfl (BitVec.add_assoc (s.reg 4) 104 8) ?_
  refine retStep (base := b) h.x h.ret hm rfl (BitVec.add_assoc (s.reg 4) 112 8) ?_
  exact ⟨rfl,BitVec.add_assoc (s.reg 4) 120 8,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Callers.Hinoki.NovelBasis.End
