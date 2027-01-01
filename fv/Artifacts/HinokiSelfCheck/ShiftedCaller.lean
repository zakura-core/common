import Artifacts.HinokiSelfCheck.ShiftedCallerEnd
import Artifacts.HinokiSelfCheck.ShiftedNovel

/-! The x86-64 scaled_at_into routine, from its first PUSH through RET.
The statement takes the point, weight and basis tables from entry memory
and registers. Neither the factors nor the state at a call are premises. -/
namespace Artifacts.HinokiSelfCheck.Shifted
open Isa Isa.Core Machine Callers.Hinoki.NovelBasis Callers.Hinoki.NovelBasis.Linked

def callerCost (q : Config) := 28 + novelCost q + 8
def callerTrace (q : Config) (s : State) :=
  (beginTrace q (s.reg 7) ++ novelTrace q) ++ endTrace q s

theorem scaledAtInto {q : Config} {s : State} (h : CallerReady q s)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi (callerCost q) u s = some (z,callerTrace q s) ∧ CallerReturned q s z := by
  obtain ⟨v,first,ctx,mem⟩ := callerStart h bmi u
  obtain ⟨t,run,p⟩ := novelLoop h.ready ctx mem bmi (fun i => u (i+28))
  obtain ⟨z,last,r⟩ := callerEnd h p bmi (fun i => u (i+(28+novelCost q)))
  exact ⟨z,Scan.append (Scan.append first run) last,r⟩

/-- For a one-element slice, even an invalid basis pointer is irrelevant.
The trace includes the pushes, seed writes and reloads, with no CALL. -/
theorem scaledAtIntoZero {s : State} {b sp p : W} (avx : Bool)
    (h : Start.BaseCase (if avx then novelAvx else novelPcl) b sp p s)
    (bmi : Bool) (u : Choices) :
    ∃ z, Scan.run bmi 23 u s = some (z,Start.prefixEvents b sp p ++
      End.events b sp (Start.exitAt avx) (Stack.saves s sp)) ∧
      Stack.Restored s z ∧ Kernels.BinaryField.X86.Single.loadElement z.mem p = s.reg 9 ++ s.reg 8 ∧
      ∀ a, ¬ Within a sp 120 → ¬ Within a p 16 → z.mem a = s.mem a := by
  cases avx
  · exact Start.zero callerPcl h bmi u
  · exact Start.zero callerAvx h bmi u

end Artifacts.HinokiSelfCheck.Shifted
