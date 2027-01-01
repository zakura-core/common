import Audit.Shifted
import Lean
import Kernels.BinaryField.X86.Pclmul

/- Inspect the full proof dependencies of the public claims. -/
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Spec.F128.degree, ``Kernels.BinaryField.X86.Pclmul.correct] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
