import Artifacts.HinokiSelfCheck.ShiftedNovelFactor

namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

variable {q : Config} {i : Nat} {s t : State}

structure Next (q : Config) (j : Nat) (s : State) : Prop extends Registers q j s where
  pc : s.rip = if j = q.log then q.finish else q.base+112
  point : s.reg q.high ++ s.reg 2 = q.current j
  residue : s.reg q.residue = 0x87

private theorem normStep (h : NovelReady q) (lt : i < q.log) (regs : Registers q i s)
    (pc : s.rip = q.ret) (st : Stable q s.mem) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (normCost q) u s = some (t,normTrace q) ∧
      t.rip = q.base+(if q.avx then 330 else 350) ∧ t.mem = s.mem ∧
      t.reg q.index = (if q.avx then s.reg q.index else s.reg q.index + 1) ∧
      t.reg q.high = s.reg q.high ∧ Hold s t := by
  have hm := st.image h.toSafe
  have idx := regs.index
  have nl := Nat.lt_of_lt_of_le lt h.nl
  cases eq : q.avx with
  | true =>
    have len : s.mem.word (s.reg 4) 8 0 = BitVec.ofNat 64 q.nlen := by
      rw [regs.stack,st.top h.toSafe,h.normCount eq]
    simp only [novelImage,Config.ret,Config.index,eq] at hm pc idx
    obtain ⟨t,run,rip,mem,high,k⟩ := avxNorm tailAvx hm pc idx len nl h.nb bmi u
    rw [regs.stack] at run
    simp only [normCost,normTrace,Config.index,Config.high,eq]
    exact ⟨t,run,rip,mem,k 13 (by decide),high,k⟩
  | false =>
    have len := regs.table
    simp only [novelImage,Config.ret,Config.index,eq] at hm pc idx len
    obtain ⟨t,run,rip,mem,idx',k⟩ := pclNorm tailPcl hm pc idx len nl h.nb bmi u
    simp only [normCost,normTrace,Config.index,Config.high,eq]
    exact ⟨t,run,rip,mem,idx',k 5 (by decide),k⟩

private def HoldExceptPoint (s t : State) :=
  ∀ r ∈ [3,4,14,15,Loc.mxcsr], t.reg r = s.reg r

private theorem updateStep {c d : W} (h : NovelReady q) (lt : i < q.log)
    (st : Stable q s.mem) (pc : s.rip = q.base+(if q.avx then 330 else 350))
    (sp : s.reg 4 = q.sp) (addr : s.reg 14 + s.reg 15 = Pcl.ptr q.norm i)
    (idx : s.reg q.index = (if q.avx then BitVec.ofNat 64 i else BitVec.ofNat 64 i + 1))
    (saved : Spilled q i s c d) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (if q.avx then 22 else 26) u s = some (t,updateEvents q i) ∧
      t.rip = q.base+(if q.avx then 442 else 479) ∧ t.mem = s.mem ∧
      t.reg q.high ++ t.reg 2 = q.current (i+1) ∧ t.reg q.index = BitVec.ofNat 64 (i+1) ∧
      t.reg q.limit = s.reg q.limit ∧ HoldExceptPoint s t ∧
      t.reg (Loc.v (if q.avx then 5 else 2) 0) = 0x87 := by
  have hm := st.image h.toSafe
  have table := (st.frame h.toSafe).table h.normalizers h.normStack h.normArray lt
  have save : Factor.Saved q.avx s c d := by
    refine ⟨by rw [sp]; exact h.align,by rw [addr]; exact h.normalizers.align lt,
      saved.high,?_,?_,?_,?_⟩
    · rw [sp,st.slot h.toSafe (by decide),h.saved]
    · rw [sp,saved.lo]
    · rw [sp,saved.hi]
    · rw [sp,saved.mix]
  have val : Spec.F128.mul (d ++ c) ((d ++ c) ^^^ Single.loadElement s.mem (s.reg 14 + s.reg 15)) =
      q.current (i+1) := by rw [addr,table,saved.point,Config.current]; rfl
  cases eq : q.avx with
  | true =>
    simp only [novelImage,Config.index,eq,ite_true] at hm pc idx save
    obtain ⟨t,run,rip,mem,x,ix,k,r⟩ := avxUpdate hm pc save bmi u
    rw [sp,addr] at run
    rw [idx,← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1 by
      rw [BitVec.ofNat_add]; rfl] at ix
    simp only [updateEvents,Config.high,Config.index,Config.limit,eq]
    refine ⟨t,run,rip,mem,x.trans val,ix,k 5 (by decide),?_,r⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e|e|e|e|e <;> subst l <;> exact k _ (by decide)
  | false =>
    simp only [novelImage,Config.index,eq,Bool.false_eq_true,ite_false] at hm pc idx save
    obtain ⟨t,run,rip,mem,x,ix,k,r⟩ := pclUpdate hm pc save bmi u
    rw [sp,addr] at run
    rw [idx,← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1 by
      rw [BitVec.ofNat_add]; rfl] at ix
    simp only [updateEvents,Config.high,Config.index,Config.limit,eq]
    refine ⟨t,run,rip,mem,x.trans val,ix,k 13 (by decide),?_,r⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e|e|e|e|e <;> subst l <;> exact k _ (by decide)

private theorem backStep (h : NovelReady q) (lt : i < q.log)
    (st : Stable q s.mem) (pc : s.rip = q.base+(if q.avx then 442 else 479))
    (idx : s.reg q.index = BitVec.ofNat 64 (i+1))
    (lim : s.reg q.limit = BitVec.ofNat 64 q.log)
    (res : s.reg (Loc.v (if q.avx then 5 else 2) 0) = 0x87) (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (backCost q) u s = some (t,backTrace q) ∧
      t.rip = (if i+1 = q.log then q.finish else q.base+112) ∧ t.mem = s.mem ∧
      t.reg 15 = s.reg 15 + 16 ∧ t.reg q.residue = 0x87 ∧ Keeps s t := by
  have hm := st.image h.toSafe
  cases eq : q.avx with
  | true =>
    simp only [novelImage,Config.index,Config.limit,eq] at hm pc idx lim res
    obtain ⟨t,run,rip,mem,off,r,k⟩ := avxBack tailAvx hm pc idx lim lt h.small bmi u
    simp only [backCost,backTrace,Config.finish,Config.residue,eq]
    exact ⟨t,run,rip,mem,off,r.trans res,k⟩
  | false =>
    simp only [novelImage,Config.index,Config.limit,eq] at hm pc idx lim res
    obtain ⟨t,run,rip,mem,off,r,k⟩ := pclBack tailPcl hm pc idx lim lt h.small bmi u
    simp only [backCost,backTrace,Config.finish,Config.residue,eq]
    exact ⟨t,run,rip,mem,off,r.trans res,k⟩

theorem novelPost {c d : W} (h : NovelReady q) (lt : i < q.log) (regs : Registers q i s)
    (pc : s.rip = q.ret) (st : Stable q s.mem) (saved : Spilled q i s c d)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (postCost q) u s = some (z,postEvents q i) ∧
      z.mem = s.mem ∧ Next q (i+1) z := by
  obtain ⟨t,first,rip,m,index,high,k⟩ := normStep h lt regs pc st bmi u
  have sp := (k 4 (by decide)).trans regs.stack
  have addr : t.reg 14 + t.reg 15 = Pcl.ptr q.norm i := by
    rw [k 14 (by decide),k 15 (by decide),regs.norm,regs.offset]; rfl
  rw [regs.index] at index
  have spill : Spilled q i t c d :=
    ⟨saved.point,high.trans saved.high,m ▸ saved.lo,m ▸ saved.hi,m ▸ saved.mix⟩
  obtain ⟨v,middle,vpc,mv,point,idx,lim,keep,res⟩ := updateStep h lt (m ▸ st) rip sp addr
    index spill bmi (fun j => u (j+normCost q))
  rw [k _ (by unfold Config.limit; split <;> decide),regs.limit] at lim
  have mem := mv.trans m
  obtain ⟨z,last,zpc,mz,off,r,p⟩ := backStep h lt (mem ▸ st) vpc idx lim res bmi
    (fun j => u (j+(normCost q + (if q.avx then 22 else 26))))
  refine ⟨z,Scan.append (Scan.append first middle) last,mz.trans mem,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,
    zpc,?_,r⟩⟩
  · rw [p 4 (by decide),keep 4 (by decide),sp]
  · rw [p _ (by unfold Config.limit; split <;> decide),lim]
  · rw [p _ (by unfold Config.index; split <;> decide),idx]
  · rw [off,keep 15 (by decide),k 15 (by decide),regs.offset,Pcl.offset,Pcl.offset,
      Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]; rfl
  · rw [p 14 (by decide),keep 14 (by decide),k 14 (by decide),regs.norm]
  · rw [p 3 (by decide),keep 3 (by decide),k 3 (by decide),regs.table]
  · rw [p Loc.mxcsr (by decide),keep Loc.mxcsr (by decide),k Loc.mxcsr (by decide),regs.mxcsr]
  · rw [p _ (by unfold Config.high; split <;> decide),p 2 (by decide),point]

end Artifacts.HinokiSelfCheck.Shifted
