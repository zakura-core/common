import Callers.Hinoki.BinaryWeights.Stack

namespace Callers.Hinoki.BinaryWeights.Stack
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis

variable {I : Image} {b sp : W} {s : State}

private theorem guard (d : Layout I) (mem : I.In b s.mem) (pc : s.rip = b+14)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 2 u s = some (t,[quiet (b+14),quiet (b+17)]) ∧
      t.rip = (if s.reg 2 = 0 then b+238 else b+23) ∧
      t.mem = s.mem ∧ ∀ r : Loc, r ∉ [Loc.cf,Loc.of,Loc.zf,Loc.sf] → t.reg r = s.reg r := by
  let v := update s (b+17) (u 0) test []
  let t := {v with rip := if s.reg 2 = 0 then b+238 else b+23}
  have one : Scan.step bmi (u 0) s = some (v,[quiet (b+14)]) := by
    rw [← pc]
    exact Scan.atOffset bmi d.x d.check mem pc rfl
  have two : Scan.step bmi (u 1) v = some (t,[quiet (b+17)]) := by
    refine Scan.atOffset bmi d.x d.zero mem rfl ?_
    change some ((⟨v.reg, v.mem, if W.ofBool (decide (s.reg 2 &&& s.reg 2 = 0)) = 0
      then b+23 else b+23+215⟩ : State), quiet v.rip) = _
    rw [BitVec.and_self,BitVec.add_assoc]
    by_cases q : s.reg 2 = 0 <;> simp only [q,t,ite_true,ite_false,decide_true,decide_false] <;> rfl
  refine ⟨t,?_,rfl,rfl,?_⟩
  · rw [Scan.run,one]
    simp only [bind,Option.bind,Scan.run,two,pure]
    rfl
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    obtain ⟨cf,ofl,zf,sf⟩ := hl
    simp only [t,v,update,test,X86.logicFlags,X86.zs,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,setAll,cf,ofl,zf,sf,ite_false]

theorem shifted (sp : W) (d : Nat) :
    NovelBasis.Stack.loc (sp-32) (32+d) = sp + BitVec.ofNat 64 d := by
  rw [NovelBasis.Stack.loc,BitVec.ofNat_add,← BitVec.add_assoc,show BitVec.ofNat 64 32 = (32 : W) by rfl,BitVec.sub_add_cancel]

private theorem pushAll (d : Layout I) (r : Room I b sp) (hm : I.In b s.mem)
    (pc : s.rip = b) (stack : s.reg 4 = sp+88) (bmi : Bool) (u : Choices) :
    Scan.Runs bmi s u (NovelBasis.Stack.events b (sp-32)) (fun t =>
      t.rip = b+14 ∧ t.reg 4 = sp ∧ t.mem = saves s sp ∧ I.In b t.mem ∧
      ∀ l ∈ [2,6,7,Loc.mxcsr], t.reg l = s.reg l) := by
  have m1 := NovelBasis.Stack.mapped r.space hm (i := 112) (by decide) (s.reg 5)
  have m2 := NovelBasis.Stack.mapped r.space m1 (i := 104) (by decide) (s.reg 15)
  have m3 := NovelBasis.Stack.mapped r.space m2 (i := 96) (by decide) (s.reg 14)
  have m4 := NovelBasis.Stack.mapped r.space m3 (i := 88) (by decide) (s.reg 13)
  have m5 := NovelBasis.Stack.mapped r.space m4 (i := 80) (by decide) (s.reg 12)
  have m6 := NovelBasis.Stack.mapped r.space m5 (i := 72) (by decide) (s.reg 3)
  unfold NovelBasis.Stack.events
  rw [show b = b + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at pc
  have ptr := stack.trans (shifted sp 88).symm
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 112) d.x d.bp hm pc ptr ?_
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 104) d.x d.p15 m1 rfl rfl ?_
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 96) d.x d.p14 m2 rfl rfl ?_
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 88) d.x d.p13 m3 rfl rfl ?_
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 80) d.x d.p12 m4 rfl rfl ?_
  refine NovelBasis.Stack.push (b := b) (sp := sp-32) (i := 72) d.x d.bx m5 rfl rfl ?_
  refine NovelBasis.Stack.regStep (b := b) d.x d.sub m6 rfl ⟨_,rfl,rfl,?_,rfl,m6,?_⟩
  · change NovelBasis.Stack.loc (sp-32) (32+40) - 40 = _
    rw [shifted]; exact BitVec.add_sub_cancel sp 40
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e|e|e|e <;> subst l <;> rfl

theorem start (d : Layout I) (r : Room I b sp) (hm : I.In b s.mem)
    (pc : s.rip = b) (stack : s.reg 4 = sp+88) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi 9 u s = some (t,startEvents b sp) ∧ Begun I b sp s t := by
  obtain ⟨v,run,rip,ptr,mem,image,keep⟩ := pushAll d r hm pc stack bmi u
  obtain ⟨t,last,p,m,k⟩ := guard d image rip bmi (fun j => u (j+7))
  rw [keep 2 (by decide)] at p
  refine ⟨t,Scan.append run last,p,(k 4 (by decide)).trans ptr,m.trans mem,m ▸ image,?_⟩
  intro l hl
  refine (k l ?_).trans (keep _ hl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with e|e|e|e <;> subst l <;> decide

end Callers.Hinoki.BinaryWeights.Stack
