import Callers.Hinoki.NovelBasis.Start

namespace Callers.Hinoki.NovelBasis.Start
open Isa Isa.Core Machine Kernels.BinaryField.X86

variable {I : Image} {b p sp : W} {s : State} {avx bmi : Bool} {u : Choices}
    {a n r d : Nat} {o : W} {es : List Event} {P : State → Prop}

def moved (s : State) (nx : W) (d : Nat) (x : W) : State :=
  ⟨fun l => if l = d then x else s.reg l,s.mem,nx⟩

theorem read (x : I.a64 = false) (inst : Scan.Decodes I a n (get r d o))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a) {v : W}
    (addr : s.reg r + o = p) (word : s.mem.word p 8 0 = v)
    (k : Scan.Runs bmi (moved s (b + BitVec.ofNat 64 (a+n)) d v) (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + BitVec.ofNat 64 a,p,8,false,[v]⟩ :: es) P := by
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) k
  rw [← word,← addr,← pc]
  simp only [get,Micro.step,Nat.mod_one]
  rfl

theorem send (x : I.a64 = false) (inst : Scan.Decodes I a n (set r d o))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a) {v : W}
    (addr : s.reg r + o = p) (value : s.reg d = v)
    (k : Scan.Runs bmi ⟨s.reg,s.mem.write p 8 [v],b + BitVec.ofNat 64 (a+n)⟩
      (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (⟨b + BitVec.ofNat 64 a,p,8,true,[]⟩ :: es) P := by
  refine Single.next (Scan.atOffset bmi x inst hm pc ?_) k
  rw [← value,← addr,← pc]
  simp only [set,Micro.step,Nat.mod_one]
  rfl

theorem copy (x : I.a64 = false) (inst : Scan.Decodes I a n (regs [(d,.reg r)]))
    (hm : I.In b s.mem) (pc : s.rip = b + BitVec.ofNat 64 a)
    (k : Scan.Runs bmi (moved s (b + BitVec.ofNat 64 (a+n)) d (s.reg r))
      (fun i => u (i+1)) es P) :
    Scan.Runs bmi s u (quiet (b + BitVec.ofNat 64 a) :: es) P := by
  refine Single.next ?_ k
  rw [← pc]
  exact Scan.atOffset bmi x inst hm pc rfl

def testEvents (b sp : W) : List Event := [⟨b+14,sp+136,8,false,[]⟩,quiet (b+23)]

theorem guard (h : Layout I avx) (hm : I.In b s.mem) (pc : s.rip = b+14)
    (stack : s.reg 4 = sp) (size : s.mem.word (sp+136) 8 0 ≠ 0)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 2 u s = some (t,testEvents b sp) ∧ t.rip = b+29 ∧ t.mem = s.mem ∧
      ∀ l : Loc, l ∉ [Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg l = s.reg l := by
  let ev := E.eval (fun _ => 0) (b+23) s.reg (s.mem.word (sp+136) 8)
  let v : State := ⟨setAll s.reg (sizeTest.sets.map (fun q => (q.1, ev q.2))),s.mem,b+23⟩
  let z := { v with rip := b+29 }
  have one : Scan.step bmi (u 0) s = some (v,[⟨b+14,sp+136,8,false,[]⟩]) := by
    refine Scan.atOffset bmi h.stack.x h.len hm pc ?_
    simp only [sizeTest,ptr,Micro.step,Nat.mod_one,E.add,E.op2,E.reg,E.c,E.eval,Src.eval,
      Op.eval,pc,stack]
    rfl
  have two : Scan.step bmi (u 1) v = some (z,[quiet (b+23)]) := by
    refine Scan.atOffset bmi h.stack.x h.je (base := b) hm rfl ?_
    have flag : v.reg Loc.zf = 0 := by
      simp [v,sizeTest,X86.subFlags,X86.zs,ev,setAll,E.sub,E.m,E.c,E.op1,E.op2,E.eval,Src.eval,Op.eval,
        E.trunc,W.ofBool,Loc.zf,Loc.cf,Loc.of,Loc.sf]
      exact size
    change some ({v with rip := if v.reg Loc.zf = 0 then b+29
      else b+29+(if avx then 533 else 572)},quiet v.rip) = _
    rw [flag]; rfl
  refine ⟨z,?_,rfl,rfl,?_⟩
  · rw [Scan.run,one]
    simp only [bind,Option.bind,Scan.run,two,pure]
    rfl
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    obtain ⟨cf,ofl,zf,sf⟩ := hl
    simp only [z,v,sizeTest,X86.subFlags,X86.zs,List.map_cons,List.map_nil,
      setAll,cf,ofl,zf,sf,ite_false]

def seed (m : Mem) (p lo hi : W) := (m.write p 8 [lo]).write (p+8) 8 [hi]
def seedEvents (b sp p : W) : List Event :=
  [quiet (b+29),⟨b+32,sp+128,8,false,[p]⟩,⟨b+40,p,8,true,[]⟩,⟨b+43,p+8,8,true,[]⟩]

structure SeedRoom (I : Image) (b p : W) : Prop where
  code : b.toNat + I.bytes.length ≤ 2^64
  fit : p.toNat + 16 ≤ 2^64
  sep : Apart b I.bytes.length p 16

private theorem mapped {m : Mem} {q : W} (r : SeedRoom I b p)
    (hm : I.In b m) (h : q = p ∨ q = p+8) (x : W) : I.In b (m.write q 8 [x]) := by
  intro i v hv
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  have fit := r.fit
  have code := r.code
  have sep := r.sep
  unfold Apart at sep
  refine (SliceGuard.write_out _ _ _ _ ?_ ?_).trans (hm i v hv)
  all_goals rcases h with rfl | rfl <;>
    (try simp only [Within,BitVec.toNat_add,BitVec.toNat_ofNat,show (8 : W).toNat = 8 by rfl]) <;> omega

theorem seedRun (h : Layout I avx) (r : SeedRoom I b p)
    (hm : I.In b s.mem) (pc : s.rip = b+29)
    (stack : s.reg 4 = sp) (dest : s.mem.word (sp+128) 8 0 = p)
    (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (seedEvents b sp p) (fun t => t.rip = b+47 ∧
      t.mem = seed s.mem p (s.reg 8) (s.reg 9) ∧ I.In b t.mem ∧
      t.reg (limit avx) = s.reg 6 ∧
      ∀ l : Loc, l ≠ 0 → l ≠ limit avx → t.reg l = s.reg l) := by
  have hm' := mapped r hm (Or.inl rfl) (s.reg 8)
  have hm'' := mapped r hm' (Or.inr rfl) (s.reg 9)
  unfold seedEvents
  refine copy h.stack.x h.save hm pc ?_
  let v := moved s (b+32) (limit avx) (s.reg 6)
  let t := moved v (b+40) 0 p
  refine read (s := v) (b := b) h.stack.x h.dest hm rfl ?_ dest ?_
  · cases avx <;> exact congrArg (· + 128) stack
  refine send (s := t) (b := b) (p := p) (v := s.reg 8) h.stack.x h.lo hm rfl (BitVec.add_zero p) ?_ ?_
  · cases avx <;> rfl
  refine send (s := ⟨t.reg,s.mem.write p 8 [s.reg 8],b+43⟩) (b := b) (p := p+8) (v := s.reg 9) h.stack.x h.hi hm' rfl rfl ?_ ?_
  · cases avx <;> rfl
  refine ⟨_,rfl,rfl,rfl,hm'',?_,?_⟩
  · cases avx <;> rfl
  · intro l hl hl'
    simp only [t,v,moved,hl,hl',ite_false]

end Callers.Hinoki.NovelBasis.Start
