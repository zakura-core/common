import Artifacts.HinokiSelfCheck.ShiftedWeightsStackEnd
import Artifacts.HinokiSelfCheck.ShiftedWeightsLoop

/-! One invocation of the optimized forward-projection closure. The
nonempty path sets up the frame, iterates to the end of the requested
range, and restores the original caller's registers and stack. -/
namespace Artifacts.HinokiSelfCheck.Shifted.Weights
open Isa Isa.Core Machine Kernels.BinaryField.X86
open Callers.Hinoki.BinaryWeights

def cost (q : Config) (bit len dst : Nat) := 25 + loopCost q bit len dst + 8

def trace (q : Config) (bit len dst : Nat) (s : State) :=
  (enter q s ++ loopEvents q bit len dst) ++ Stack.finishEvents q.base q.sp s

variable {q : Config} {s t : State} {bit len dst : Nat}

theorem evaluate (h : Ready q bit len dst s) (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (cost q bit len dst) u s = some (z,trace q bit len dst s) ∧
      Post q bit len dst s z := by
  obtain ⟨v,first,p⟩ := beginRun h bmi u
  obtain ⟨inputs,ptr⟩ := data h p.frame
  have loaded := h.loaded.after h.callee p.frame
  obtain ⟨w,middle,l⟩ := loop h.fixed h.bounds loaded p.head p.header inputs ptr h.code
    p.image bmi (fun j => u (j+25))
  obtain ⟨z,last,r⟩ := endRun h p l bmi (fun j => u (j+(25+loopCost q bit len dst)))
  exact ⟨z,Scan.append (Scan.append first middle) last,r⟩

/-- Two valid calls with the same public range, layout, closure pointer
and saved GPRs execute the same modeled trace. The two executions can
use different table values and choices for undefined flags. -/
theorem publicAgreement (a : Ready q bit len dst s) (b : Ready q bit len dst t)
    (obj : s.reg 7 = t.reg 7) (keep : ∀ r ∈ [3,5,12,13,14,15], s.reg r = t.reg r)
    (bmi bmi' : Bool) (u u' : Choices) :
    ∃ z z', Scan.run bmi (cost q bit len dst) u s = some (z,trace q bit len dst s) ∧
      Scan.run bmi' (cost q bit len dst) u' t = some (z',trace q bit len dst s) ∧
      Post q bit len dst s z ∧ Post q bit len dst t z' := by
  have eq : trace q bit len dst s = trace q bit len dst t := by
    simp (disch := decide) only [trace,enter,Stack.finishEvents,obj,keep]
  obtain ⟨z,left,pa⟩ := evaluate a bmi u
  obtain ⟨z',right,pb⟩ := evaluate b bmi' u'
  exact ⟨z,z',left,by rw [eq,right],pa,pb⟩

end Artifacts.HinokiSelfCheck.Shifted.Weights
