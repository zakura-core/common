import HinokiZK
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad := #[]
  for (c, _) in env.constants.toList do
    if (`HinokiZK.Hybrid).isPrefixOf c || (`HinokiZK.TwoTier).isPrefixOf c || (`HinokiZK.HybridNumbers).isPrefixOf c then
      n := n + 1
      let ax ← liftCoreM (collectAxioms c)
      for a in ax do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad.push (c, a)
  logInfo m!"constants checked: {(n : Nat)}; offending: {bad}"
