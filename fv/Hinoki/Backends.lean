import Hinoki.ReduceCall
import Hinoki.Pcl.ReduceCall

/-! The release builds have different stack layouts and instruction counts.
Relate them at the caller boundary using only the logical array contents.
Each run has its own base, stack, CPU mode, external return and choices. -/
namespace Hinoki.Backends
open Isa Isa.Core Machine

structure SameInputs (a p : State) : Prop where
  values : view a.mem (Caller.values a) = view p.mem (Pcl.Caller.values p)
  weights : view a.mem (Caller.weights a) = view p.mem (Pcl.Caller.weights p)
  slices : view a.mem (Caller.inputSlices a) = view p.mem (Pcl.Caller.inputSlices p)

/-- For any two valid caller states representing the same three input arrays,
both binaries reach the copy routine. Every allowed pair of libc returns
then reaches the respective caller continuations with identical outputs. -/
theorem agree {ba bp fa fp : W} {na np : Nat} {a p : State}
    (ha : ReduceCall.Valid ba fa na a) (hp : Pcl.ReduceCall.Valid bp fp np p)
    (same : SameInputs a p) (ma mp : Bool) (ua up : Choices) :
    ∃ va vp ca cp,
      Scan.run ma 15 ua a = some (ca, Caller.events ba a ++ Entry.beforeEvents ba fa va) ∧
      Scan.run mp 15 up p = some (cp, Pcl.Caller.events bp p ++ Pcl.Entry.beforeEvents bp fp vp) ∧
      Libc.Args fa na ca ∧ Libc.Args fp np cp ∧
      (∃ wa wp, Libc.Post na ca wa ∧ Libc.Post np cp wp) ∧
      ∀ wa wp, Libc.Post na ca wa → Libc.Post np cp wp → ∀ ua' up' : Choices,
        ∃ ta tp,
          Scan.run ma (5 + (AccumulateShifted.body ba va).length + 7) ua' wa =
            some (ta, AccumulateShifted.afterEvents ba va wa) ∧
          Scan.run mp (5 + (Pcl.AccumulateShifted.body bp vp).length + 7) up' wp =
            some (tp, Pcl.AccumulateShifted.afterEvents bp vp wp) ∧
          ReduceCall.Result ba na a ta ∧ Pcl.ReduceCall.Result bp np p tp ∧
          view ta.mem (Caller.values a) = view tp.mem (Pcl.Caller.values p) := by
  obtain ⟨va, ca, ra, _, _, aa, ⟨wa, xa⟩, finishA⟩ := ReduceCall.correct ma ha ua
  obtain ⟨vp, cp, rp, _, _, ap, ⟨wp, xp⟩, finishP⟩ := Pcl.ReduceCall.correct mp hp up
  refine ⟨va, vp, ca, cp, ra, rp, aa, ap, ⟨wa, wp, xa, xp⟩, ?_⟩
  intro a' p' ha' hp' ua' up'
  obtain ⟨ta, runA, outA⟩ := finishA a' ha' ua'
  obtain ⟨tp, runP, outP⟩ := finishP p' hp' up'
  refine ⟨ta, tp, runA, runP, outA, outP, ?_⟩
  rw [outA.output, outP.output, same.values, same.weights, same.slices]

end Hinoki.Backends
