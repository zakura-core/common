import Callers.Hinoki.BinaryWeights.Memory
import Artifacts.HinokiSelfCheck.ShiftedWeightsStackReady

namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.BinaryWeights

variable {q : Config} {s t v : State} {bit len dst : Nat}

theorem endRun (h : Ready q bit len dst s) (p : Stack.Prepared (image q) q bit len s t)
    (l : LoopPost q bit len dst t v) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 8 u v = some (z,Stack.finishEvents q.base q.sp s) ∧ Post q bit len dst s z := by
  have start := h.room.below
  have high := h.room.high
  have frame := l.frame.stable h.fixed h.bounds
  have mapped := frame.image h.code p.image
  have keep (a : W) (inside : Within a (q.sp+40) 56) : v.mem a = Stack.saves s q.sp a := by
    have arr := h.slots
    have ctr := h.dstStack
    unfold Apart at arr ctr
    refine (frame a ?_ ?_ ?_).trans (p.keep a inside)
    all_goals rw [Within,BitVec.toNat_add,show (40 : W).toNat = 40 by rfl] at inside
    all_goals unfold Within; omega
  obtain ⟨z,last,r,mem⟩ := Stack.finish (stackLayout q) h.room mapped l.pc h.stack l.stack
    (l.mx.trans p.mx) keep bmi u
  refine ⟨z,last,r,by rw [mem,l.dstNow],?_,?_⟩
  · intro j hj
    rw [mem,l.result j hj,product h p.frame hj]
  · intro a hs hd hc
    refine (congrFun mem a).trans ((l.frame a ?_ hd hc).trans (p.frame a ?_))
    all_goals unfold Within at hs ⊢; omega

/-- The zero-count path branches before reading any captured field. -/
theorem evaluateZero (r : Stack.Room (image q) q.base q.sp) (hm : (image q).In q.base s.mem)
    (pc : s.rip = q.base) (stack : s.reg 4 = q.sp+88) (zero : s.reg 2 = 0)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 17 u s = some (z,Stack.startEvents q.base q.sp ++
      Stack.finishEvents q.base q.sp s) ∧ Callers.Hinoki.NovelBasis.Stack.Restored s z ∧
      ∀ a, ¬ Within a (q.sp+40) 48 → z.mem a = s.mem a := by
  obtain ⟨t,first,p⟩ := Stack.start (stackLayout q) r hm pc stack bmi u
  have rip := p.pc
  rw [ite_eq_left zero] at rip
  obtain ⟨z,last,restored,mem⟩ := Stack.finish (stackLayout q) r p.image rip stack p.stack
    (p.keep _ (by decide)) (fun a _ => congrFun p.mem a) bmi (fun j => u (j+9))
  refine ⟨z,Scan.append first last,restored,?_⟩
  intro a ha
  rw [mem,p.mem]
  apply Callers.Hinoki.NovelBasis.Stack.saves_outside r.space.fits
  change ¬ Within a (Callers.Hinoki.NovelBasis.Stack.loc (q.sp-32) (32+40)) 48
  rw [Stack.shifted]
  exact ha

/-- No equality on the closure pointer or starting bit is required when
the count is zero. The POP events still expose the six saved registers. -/
theorem zeroPublicAgreement (r : Stack.Room (image q) q.base q.sp)
    (hs : (image q).In q.base s.mem) (ht : (image q).In q.base t.mem)
    (ps : s.rip = q.base) (pt : t.rip = q.base)
    (ss : s.reg 4 = q.sp+88) (st : t.reg 4 = q.sp+88)
    (zs : s.reg 2 = 0) (zt : t.reg 2 = 0)
    (keep : ∀ l ∈ [3,5,12,13,14,15], s.reg l = t.reg l)
    (bmi bmi' : Bool) (u u' : Choices) :
    ∃ z z' events, Scan.run bmi 17 u s = some (z,events) ∧
      Scan.run bmi' 17 u' t = some (z',events) := by
  obtain ⟨z,left,_⟩ := evaluateZero r hs ps ss zs bmi u
  obtain ⟨z',right,_⟩ := evaluateZero r ht pt st zt bmi' u'
  have eq : Stack.finishEvents q.base q.sp s = Stack.finishEvents q.base q.sp t := by
    simp (disch := decide) only [Stack.finishEvents,keep]
  exact ⟨z,z',_,left,by rw [eq,right]⟩

end Artifacts.HinokiSelfCheck.Shifted.Weights
