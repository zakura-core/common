import Artifacts.HinokiSelfCheck.ShiftedNovelTrace
import Artifacts.HinokiSelfCheck.ShiftedNovelLayout
import Artifacts.HinokiSelfCheck.ShiftedFactorAvx
import Artifacts.HinokiSelfCheck.ShiftedFactorPcl
import Callers.Hinoki.NovelBasis.LinkedStage

namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

variable {q : Config} {i : Nat} {s t : State}

private theorem factor (h : NovelReady q) (lt : i < q.log)
    (regs : Registers q i s) (st : Stable q s.mem)
    (pc : s.rip = q.base + BitVec.ofNat 64 (second q.avx+32))
    (res : s.reg q.residue = 0x87) (point : s.reg q.high ++ s.reg 2 = q.current i)
    (bmi : Bool) (u : Choices) :
    ∃ t, Scan.run bmi (if q.avx then 24 else 29) u s = some (t,factorEvents q i) ∧
      t.rip = q.base+BitVec.ofNat 64 (argsAt q.avx) ∧ t.reg 9 ++ t.reg 8 = q.factor i ∧
      t.mem = Factor.savedMemory q.avx s.mem q.sp (s.reg 2) (s.reg q.high) ∧
      ∀ r ∈ [0,3,4,5,6,12,13,14,15,Loc.mxcsr], t.reg r = s.reg r := by
  have hm := st.image h.toSafe
  have stack := h.factorStack
  have table := (st.frame h.toSafe).table h.inverses h.invStack h.invArray lt
  have align := h.inverses.align lt
  have sp := regs.stack
  rw [← sp] at stack
  cases eq : q.avx with
  | true =>
    have addr : s.reg 3 + s.reg 15 = Pcl.ptr q.inv i := by
      rw [regs.table,eq,regs.offset]; rfl
    simp only [novelImage,Config.residue,Config.high,eq,ite_true] at hm pc stack res point
    obtain ⟨t,run,rip,f,mem,kept⟩ := avxFactor hm pc stack (by rw [addr]; exact align) res bmi u
    rw [addr,sp] at run
    rw [addr,table,point] at f
    rw [sp] at mem
    simp only [factorEvents,Config.high,eq]
    exact ⟨t,run,rip,f,mem,kept⟩
  | false =>
    have ptr : s.mem.word (s.reg 4+8) 8 0 = q.inv := by
      rw [sp,st.slot h.toSafe (by decide),h.invPtr eq]
    have addr : s.mem.word (s.reg 4+8) 8 0 + s.reg 15 = Pcl.ptr q.inv i := by
      rw [ptr,regs.offset]; rfl
    simp only [novelImage,Config.residue,Config.high,eq,Bool.false_eq_true,ite_false] at hm pc stack res point
    obtain ⟨t,run,rip,f,mem,kept⟩ := pclFactor hm pc stack (by rw [addr]; exact align) res bmi u
    rw [addr,ptr,sp] at run
    rw [addr,table,point] at f
    rw [sp] at mem
    simp only [factorEvents,Config.high,eq]
    exact ⟨t,run,rip,f,mem,kept⟩

theorem novelPre (h : NovelReady q) (lt : i < q.log) (ctx : Linked.Context q i s)
    (st : Stable q s.mem) (vals : Values q i s.mem) (bmi : Bool) (u : Choices) :
    ∃ v w c d, Scan.run bmi (preCost q) u s = some (w,preEvents q i) ∧
      Registers q i v ∧ Stable q v.mem ∧ Values q i v.mem ∧ Spilled q i v c d ∧ Invoke q i v w (novelOffset q.avx) := by
  have g : Guard (novelImage q) q.avx := by
    unfold novelImage; cases q.avx; exact guardPcl; exact guardAvx
  have a : Args (novelImage q) q.avx (novelOffset q.avx) := by
    unfold novelImage; cases q.avx; exact argsPcl; exact argsAvx
  obtain ⟨t,first,pc,mem,len,double,keep⟩ := guard g h.toSafe ctx st lt bmi u
  have carried : Carried s t := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> exact keep _ (by decide)
  have regs := ctx.toRegisters.move carried
  have point : t.reg q.high ++ t.reg 2 = q.current i := by
    rw [carried _ (by unfold Config.high; split <;> decide),keep 2 (by decide),ctx.point]
  have res : t.reg q.residue = 0x87 := by
    rw [keep _ (by unfold Config.residue; split <;> decide),ctx.residue]
  have stable : Stable q t.mem := mem ▸ st
  obtain ⟨v,middle,rip,f,saved,k⟩ := factor h lt regs stable pc res point bmi (fun j => u (j+12))
  have pass : Carried t v := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with e|e|e|e|e|e|e|e <;> subst r <;> exact k _ (by decide)
  have rv := regs.move pass
  obtain ⟨sv,vv,spilled⟩ := spill h.toSafe stable (mem ▸ vals) point
    (pass _ (by unfold Config.high; split <;> decide)) saved
  obtain ⟨w,last,invoke⟩ := call a h.toSafe rip sv rv.stack ((k 6 (by decide)).trans len)
    ((k 0 (by decide)).trans double) f bmi (fun j => u (j+(12+(if q.avx then 24 else 29))))
  exact ⟨v,w,_,_,Scan.append (Scan.append first middle) last,rv,sv,vv,spilled,invoke⟩

end Artifacts.HinokiSelfCheck.Shifted
