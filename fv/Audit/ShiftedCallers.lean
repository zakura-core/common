import Lean
import Artifacts.HinokiSelfCheck.ShiftedCallerPublic
import Artifacts.HinokiSelfCheck.ShiftedCallerWitness
import Artifacts.HinokiSelfCheck.ShiftedWeightsStack
import Artifacts.HinokiSelfCheck.ShiftedWeightsStackWitness

open Artifacts.HinokiSelfCheck.Shifted in
def Audit.shiftedCallers : List Lean.Name := [
  ``argsAvx, ``argsPcl, ``novelKernel, ``novelLoop, ``novelPublic,
  ``scaledAtIntoZero, ``scaledAtInto, ``callerPublic, ``callerPossible,
  ``Weights.layoutAvx, ``Weights.layoutPcl, ``Weights.kernel, ``Weights.loop,
  ``Weights.evaluate, ``Weights.evaluateZero, ``Weights.publicAgreement,
  ``Weights.zeroPublicAgreement, ``Weights.possible]

open Lean in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for name in Audit.shiftedCallers do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!approved.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
