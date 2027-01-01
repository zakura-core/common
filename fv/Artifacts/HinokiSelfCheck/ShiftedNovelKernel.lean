import Artifacts.HinokiSelfCheck.ShiftedNovelTrace
import Callers.Hinoki.NovelBasis.LinkedStage

namespace Artifacts.HinokiSelfCheck.Shifted
open ShiftedImages ShiftedPcl
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

variable {q : Config} {i : Nat} {s t : State}

private theorem callee (h : NovelReady q) (lt : i < q.log)
    (k : Invoke q i s t (novelOffset q.avx)) (st : Stable q t.mem) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (kernelCost q i) u t = some (z,kernelEvents q i) ∧
      (ShiftedAvx.Returned t z ∨ PclReturned t z) := by
  have f := st.frame h.toSafe
  have split := h.layout.split (Nat.two_pow_pos i) (h.fit lt)
  have len : (t.reg 6).toNat = 2^i := by
    rw [k.len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt split.lt]
  have image := h.callee
  unfold kernelCost kernelEvents
  cases eq : q.avx with
  | true =>
    have a := h.avx eq
    rw [eq] at image
    have v : ShiftedAvx.Valid (novelTarget q) t := by
      refine ⟨⟨f.image a.image a.room.fits image a.code,k.pc,?_,k.equal⟩,?_,?_,?_,?_,?_,
        (f.word a.fits (h.constant eq) a.readonly).trans a.constant,a.fits,?_,?_⟩
      all_goals simp only [k.stack,k.src,k.dst,len]
      · exact a.room
      · exact a.lo
      · exact a.hi
      · exact ⟨a.room.fits,split.bound,split.src,split.dst,.inr split.buffers,split.apart a.code⟩
      · exact split.input
      · exact split.output
      · exact a.stable
      · exact split.apart a.readonly
    obtain ⟨z,run,r⟩ := ShiftedAvx.All v bmi u
    rw [k.stack,k.src,k.dst,len] at run
    exact ⟨z,run,.inl r⟩
  | false =>
    have a := h.pcl eq
    rw [eq] at image
    have v : PclValid (novelTarget q) t := by
      refine ⟨⟨f.image a.image a.room.fits image a.code,k.pc,?_,k.equal⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals simp only [k.stack,k.src,k.dst,len]
      · exact a.room
      · exact a.lo
      · exact a.hi
      · exact split.src
      · exact split.dst
      · exact split.input
      · exact split.output
      · exact split.apart a.code
      · exact .inr split.buffers
    obtain ⟨z,run,r⟩ := pclAll v bmi u
    rw [k.stack,k.src,k.dst,len] at run
    exact ⟨z,run,.inr r⟩

theorem novelKernel (h : NovelReady q) (lt : i < q.log)
    (k : Invoke q i s t (novelOffset q.avx)) (st : Stable q s.mem) (regs : Registers q i s)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (kernelCost q i) u t = some (z,kernelEvents q i) ∧
      z.rip = q.ret ∧ Carried s z ∧ X86.Post t z := by
  obtain ⟨z,run,r⟩ := callee h lt k (k.stable h.toSafe st) bmi u
  refine ⟨z,run,?_⟩
  rcases r with r|r
  all_goals
    refine ⟨by rw [r.pc,k.stack,k.mem,pushed],?_,r.result,r.frame⟩
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with e|e|e|e|e|e|e|e <;> subst l
    all_goals try rw [r.sp,k.stack,BitVec.sub_add_cancel,regs.stack]
    all_goals exact (r.kept _ (by decide) (by decide)).trans (k.kept _ (by decide))

end Artifacts.HinokiSelfCheck.Shifted
