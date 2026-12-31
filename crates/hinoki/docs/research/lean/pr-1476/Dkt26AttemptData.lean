import Dkt26Names
import Dkt26Register

/-! Read the committed rows for an attempt before either oracle side is sampled. -/

namespace Dkt26AttemptData

open Dkt26Names Dkt26Register Dkt26Oracle MerkleOracle Lean.Grind

variable {P D A H R K : Type} {width : Nat}

abbrev CommittedRows (K : Type) (width : Nat) :=
  List ((K → Bool) × (K → Fin width → K))

/-- Read a word for each applicable root, keeping the root order in the attempt. -/
noncomputable def readRows [Field K] (leafP : R → D) (nodeP : H → H → D) (idx : K → List Bool)
    (row : R → Fin width → K) (roots : P → List H) (m : Memo P D A H) (p : P) :
    CommittedRows K width :=
  (roots p).map fun root =>
    (definedAt leafP nodeP idx (digestMemo m) root, halfAt leafP nodeP idx row (digestMemo m) root)

theorem readRowsStable [Field K] [DecidableEq H]
    (leafP : R → D) (nodeP : H → H → D) (idx : K → List Bool) (row : R → Fin width → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (mentionsP : P → List H) (mentionsD : D → List H) (roots : P → List H)
    (named : ∀ p root, root ∈ roots p → root ∈ mentionsP p)
    (nodeMentions : ∀ l r, l ∈ mentionsD (nodeP l r) ∧ r ∈ mentionsD (nodeP l r)) :
    HistoryStable (readRows leafP nodeP idx row roots : Memo P D A H → P → CommittedRows K width)
      mentionsP mentionsD := by
  intro post pre p side reply m clean
  dsimp only [readRows]
  apply List.map_congr_left
  intro root readsRoot
  obtain ⟨defined, values⟩ := wordAtProtocolCut mentionsP mentionsD leafP nodeP idx row
    leafInj nodeInj nodeMentions post pre p side reply root (named p root readsRoot) clean
  exact Prod.ext defined.symm values.symm

#print axioms readRowsStable

end Dkt26AttemptData
