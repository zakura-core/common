import Artifacts.HinokiSelfCheck.ShiftedCallerStart
import Callers.Hinoki.NovelBasis.LinkedMemory
import Callers.Hinoki.NovelBasis.Evaluate

/-! The contract is stated on the incoming table values, point and
weight. It does not assume the tables were generated correctly. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Kernels.BinaryField.X86 Spec.F128
open Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

variable {q : Config} {s t : State}

def tableAt (m : Mem) (p : W) (j : Nat) := Single.loadElement m (Pcl.ptr p j)

def callerValue (q : Config) (s : State) (j : Nat) :=
  evaluate (s.reg 9 ++ s.reg 8) (s.reg 1 ++ s.reg 2)
    (tableAt s.mem q.norm) (tableAt s.mem q.inv) q.log j

theorem callerValue_eq (h : CallerReady q s) {j : Nat} (hj : j < q.cap) :
    value q.weight q.factor q.log j = callerValue q s j := by
  have it (i : Nat) (hi : i ≤ q.log) :
      q.current i = iterate (s.reg 1 ++ s.reg 2) (tableAt s.mem q.norm) i := by
    induction i with
    | zero => exact h.point.symm
    | succ i ih =>
      rw [Config.current,iterate,ih (by omega),h.normalizer (by omega)]
      rfl
  rw [value_selected _ _ hj,h.weight]
  apply selected_congr _ (fun _ _ => rfl)
  intro i hi
  rw [Config.factor,it i (by omega),h.inverse hi]
  rfl

structure CallerReturned (q : Config) (s z : State) : Prop extends Stack.Restored s z where
  result : ∀ j, j < q.cap → tableAt z.mem q.p j = callerValue q s j
  frame : ∀ a, ¬ Within a (q.sp-32) 152 → ¬ Within a q.p (16*q.cap) → z.mem a = s.mem a

def endTrace (q : Config) (s : State) :=
  End.events q.base q.sp (Start.exitAt q.avx) (Stack.saves s q.sp)

theorem callerEnd (h : CallerReady q s) (p : Linked.Post q t) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 8 u t = some (z,endTrace q s) ∧ CallerReturned q s z := by
  have ready := h.ready
  have image := p.frame.image ready.image ready.code ready.codeStack ready.codeArray
  have pc : t.rip = q.base+BitVec.ofNat 64 (Start.exitAt q.avx) := by
    rw [p.pc,Config.finish,Start.exitAt]
    cases q.avx <;> rfl
  obtain ⟨z,run,e⟩ := End.correct (callerLayout q).exit image pc bmi u
  have keep (a : W) (ha : Within a (q.sp+72) 72) : t.mem a = Stack.saves s q.sp a := by
    have low := h.low
    have high := h.high
    have sep := h.stackArray
    unfold Apart at sep
    rw [BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl] at sep
    change Within _ (Stack.loc q.sp 72) 72 at ha
    rw [Within,Stack.atLoc high (by decide)] at ha
    refine (p.frame a ?_ ?_).trans (h.keep a (by
      change Within _ (Stack.loc q.sp 72) 72
      rw [Within,Stack.atLoc high (by decide)]; exact ha))
    · rw [Within,BitVec.toNat_sub,show (32 : W).toNat = 32 by rfl]; omega
    · unfold Within; omega
  rw [p.stack,Stack.events_eq h.high keep] at run
  refine ⟨z,run,Stack.restore h.high h.stack p.stack (p.mxcsr.trans h.mx.symm) keep e,?_,?_⟩
  · intro j hj
    rw [tableAt,e.mem,p.result j hj,callerValue_eq h hj]
  · intro a hs ho
    rw [e.mem,p.frame a (by unfold Within at hs ⊢; omega) ho,h.frame a hs ho]
end Artifacts.HinokiSelfCheck.Shifted
