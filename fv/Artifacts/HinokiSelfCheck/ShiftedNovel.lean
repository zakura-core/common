import Artifacts.HinokiSelfCheck.ShiftedNovelUpdate
import Artifacts.HinokiSelfCheck.ShiftedNovelKernel

/-! Execute the linked expansion loop, including the arithmetic on the
evaluation point and every nested CALL and RET. The outer prologue's
seed and the fixed stack slots are part of the entry conditions. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

variable {q : Config} {i : Nat} {s t : State}

private theorem stage (h : NovelReady q) (lt : i < q.log) (ctx : Linked.Context q i s)
    (st : Stable q s.mem) (vals : Values q i s.mem) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (stageCost q i) u s = some (z,stageEvents q i) ∧
      Next q (i+1) z ∧ Stable q z.mem ∧ Values q (i+1) z.mem := by
  obtain ⟨v,w,c,d,first,regs,sv,vv,saved,k⟩ := novelPre h lt ctx st vals bmi u
  obtain ⟨x,middle,rip,kept,post⟩ := novelKernel h lt k sv regs bmi (fun j => u (j+preCost q))
  obtain ⟨sx,vx,reload⟩ := returned h.toSafe lt k sv vv saved kept post
  obtain ⟨z,last,m,next⟩ := novelPost h lt (regs.move kept) rip sx reload bmi
    (fun j => u (j+(preCost q + kernelCost q i)))
  exact ⟨z,Scan.append (Scan.append first middle) last,next,m ▸ sx,m ▸ vx⟩

private theorem loop (h : NovelReady q) (k : Nat) (count : i+k = q.log)
    (ctx : Next q i s) (st : Stable q s.mem) (vals : Values q i s.mem)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (loopCost q i k) u s = some (z,loopEvents q i k) ∧ Linked.Post q z := by
  induction k generalizing i s u with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    refine ⟨s,rfl,by simpa only [ite_true] using ctx.pc,ctx.stack,st.frame h.toSafe,ctx.mxcsr,?_⟩
    intro j hj
    have v := vals j hj
    rwa [X86.view,ite_eq_left hj] at v
  | succ k ih =>
    have lt : i < q.log := by omega
    have entry : Linked.Context q i s :=
      ⟨ctx.toRegisters,by rw [ctx.pc,ite_eq_right (Nat.ne_of_lt lt)],ctx.point,ctx.residue⟩
    obtain ⟨t,first,next,stable,values⟩ := stage h lt entry st vals bmi u
    obtain ⟨z,rest,post⟩ := ih (i := i+1) (by omega) next stable values
      (fun j => u (j+stageCost q i))
    exact ⟨z,Scan.append first rest,post⟩

theorem novelLoop (h : NovelReady q) (pc : Linked.Context q 0 s)
    (mem : s.mem = q.initial) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (novelCost q) u s = some (z,novelTrace q) ∧ Linked.Post q z := by
  have seed : Values q 0 s.mem := by
    intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    have pos : 0 < q.cap := Nat.two_pow_pos q.log
    rw [zero,X86.view,ite_eq_left pos,mem,show Pcl.ptr q.p 0 = q.p from BitVec.add_zero _]
    rfl
  have entry : Next q 0 s :=
    ⟨pc.toRegisters,by rw [ite_eq_right (Nat.ne_of_lt h.positive),pc.pc],pc.point,pc.residue⟩
  exact loop h q.log (Nat.zero_add q.log) entry (fun _ _ _ _ => by rw [mem]) seed bmi u

end Artifacts.HinokiSelfCheck.Shifted
