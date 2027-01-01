import Audit.ShiftedCallers
import Audit.ShiftedPcl
import Audit.ShiftedAvx
import Artifacts.HinokiSelfCheck.ShiftedExpansion
import Artifacts.HinokiSelfCheck.ShiftedSiteWitness
import Artifacts.HinokiSelfCheck.ShiftedPrefixWitness
import Artifacts.HinokiSelfCheck.ShiftedBitz

open Artifacts.HinokiSelfCheck.Shifted Artifacts.HinokiSelfCheck.ShiftedSites in
def Audit.shiftedSites : List Lean.Name := [
  ``pclStage, ``avxStage, ``pclExpansion, ``avxExpansion, ``expansionAgreement,
  ``topAvxTarget, ``packingAvxTarget, ``beepAvxTarget, ``splitAvxTarget,
  ``topPclTarget, ``packingPclTarget, ``beepPclTarget, ``splitPclTarget,
  ``topAvxCall, ``packingAvxCall, ``beepAvxCall, ``splitAvxCall, ``splitAvxExpansion,
  ``topPclCall, ``packingPclCall, ``beepPclCall, ``splitPclCall, ``splitPclExpansion,
  ``topAvxPossible, ``packingAvxPossible, ``beepAvxPossible, ``splitAvxPossible,
  ``topPclPossible, ``packingPclPossible, ``beepPclPossible, ``splitPclPossible,
  ``prefixMin, ``prefixInvoke,
  ``prefixMapAvxTarget, ``prefixMapAvxCall, ``prefixMapAvxPossible,
  ``prefixOneAvxTarget, ``prefixOneAvxCall, ``prefixOneAvxPossible,
  ``prefixManyAvxTarget, ``prefixManyAvxCall, ``prefixManyAvxPossible,
  ``prefixInterAvxTarget, ``prefixInterAvxCall, ``prefixInterAvxPossible,
  ``bitzAvxTarget, ``bitzAvxInvoke, ``bitzAvxCall, ``bitzAvxPossible,
  ``prefixMapPclTarget, ``prefixMapPclCall, ``prefixMapPclPossible,
  ``prefixOnePclTarget, ``prefixOnePclCall, ``prefixOnePclPossible,
  ``prefixManyPclTarget, ``prefixManyPclCall, ``prefixManyPclPossible,
  ``prefixInterPclTarget, ``prefixInterPclCall, ``prefixInterPclPossible,
  ``bitzPclTarget, ``bitzPclInvoke, ``bitzPclCall, ``bitzPclPossible]

open Lean in
run_cmd do
  let approved := [``propext, ``Classical.choice, ``Quot.sound]
  for name in Audit.shiftedAvx ++ Audit.shiftedSites do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "expected theorem {name}"
    let deps ← collectAxioms name
    let bad := deps.filter (!approved.contains ·)
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms {bad}"
    logInfo m!"{name} uses {deps}"
