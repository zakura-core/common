import Lean
import Artifacts.HinokiSelfCheck.ShiftedPcl
import Audit.ShiftedScalar
import Machine.X86.ShiftedMove

open Artifacts.HinokiSelfCheck.ShiftedPcl in
def Audit.shiftedPcl : List Lean.Name := [
  ``Machine.X86ShiftedMove.decoded, ``Machine.X86ShiftedMove.reject,
  ``pclDispatch, ``pclEmpty, ``pclNonempty, ``pclAll, ``pclPossible]

open Lean in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for name in Audit.shiftedScalar ++ Audit.shiftedPcl do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!approved.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
