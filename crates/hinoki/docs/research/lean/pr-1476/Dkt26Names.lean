import Dkt26Oracle
import MerkleStable

/-! Merkle extraction at a protocol point in the joint oracle history. -/

namespace Dkt26Names

open Dkt26Oracle MerkleOracle

variable {P D A H R : Type}

/-- Project the memo to actual digest inputs and outputs, newest first. -/
def digestMemo (m : Memo P D A H) : List (D × H) :=
  m.filterMap fun q => match q.1.1 with
    | .inl _ => none
    | .inr d => some (d, q.2.2)

private theorem digestMemoAppend (post pre : Memo P D A H) :
    digestMemo (post ++ pre) = digestMemo post ++ digestMemo pre := List.filterMap_append

private theorem digestHistory (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo P D A H) (q : D × H) (hq : q ∈ digestMemo m)
    (r : H) (hr : r ∈ q.2 :: mentionsD q.1) : r ∈ history mentionsP mentionsD m := by
  obtain ⟨entry, hm, eq⟩ := List.mem_filterMap.mp hq
  unfold history
  refine List.mem_flatMap.mpr ⟨entry, hm, ?_⟩
  cases key : entry.1.1 with
  | inl p => simp [key] at eq
  | inr d =>
    simp only [key, Option.some.injEq] at eq
    rw [← eq] at hr
    exact hr

private theorem tailClean {step : List (P × A) → P → A → Bool}
    {q : P × A} {m : List (P × A)} (clean : anyStep step (q :: m) = false) :
    anyStep step m = false :=
  (Bool.or_eq_false_iff.mp clean).2

private theorem suffixClean {step : List (P × A) → P → A → Bool} (post pre : List (P × A))
    (clean : anyStep step (post ++ pre) = false) : anyStep step pre = false := by
  induction post with
  | nil => exact clean
  | cons _ post ih => exact ih (tailClean clean)

/-- Projecting a clean joint history to the Merkle digest memo preserves cleanliness. -/
theorem digestMemoClean [DecidableEq H] (mentionsP : P → List H) (mentionsD : D → List H)
    (m : Memo P D A H) (clean : anyStep (digestStep mentionsP mentionsD) m = false) :
    Clean mentionsD (digestMemo m) := by
  induction m with
  | nil => rfl
  | cons entry m ih =>
    have tail := ih (tailClean clean)
    obtain ⟨⟨point, side⟩, a⟩ := entry
    cases point with
    | inl p => exact tail
    | inr d =>
      change (cleanStep mentionsD (digestMemo m) d a.2 ||
        anyStep (cleanStep mentionsD) (digestMemo m)) = false
      rw [show anyStep (cleanStep mentionsD) (digestMemo m) = false from tail, Bool.or_false]
      apply decide_eq_false
      have no := of_decide_eq_false (Bool.or_eq_false_iff.mp clean).1
      intro target
      rcases List.mem_append.mp target with own | earlier
      · exact no (List.mem_append.mpr (.inl own))
      · obtain ⟨entry, present, named⟩ := List.mem_flatMap.mp earlier
        exact no (List.mem_append.mpr (.inr (digestHistory mentionsP mentionsD m entry present
          a.2 named)))

private theorem digestBefore [DecidableEq H] (mentionsP : P → List H) (mentionsD : D → List H)
    (post pre : Memo P D A H) (r : H) (named : r ∈ history mentionsP mentionsD pre)
    (clean : anyStep (digestStep mentionsP mentionsD) (post ++ pre) = false)
    (q : D) (present : (q, r) ∈ digestMemo (post ++ pre)) : (q, r) ∈ digestMemo pre := by
  induction post with
  | nil => exact present
  | cons entry post ih =>
    have tail := tailClean clean
    obtain ⟨⟨point, side⟩, a⟩ := entry
    cases point with
    | inl p => exact ih tail present
    | inr d =>
      change (q, r) ∈ (d, a.2) :: digestMemo (post ++ pre) at present
      rcases List.mem_cons.mp present with eq | later
      · have state : r = a.2 := (Prod.mk.inj eq).2
        have target : r ∈ history mentionsP mentionsD (post ++ pre) := by
          rw [history, List.flatMap_append]
          exact List.mem_append.mpr (.inr named)
        have no := of_decide_eq_false (Bool.or_eq_false_iff.mp clean).1
        exact (no (List.mem_append.mpr (.inr (state ▸ target)))).elim
      · exact ih tail later

/-- When a work or challenge side names a root, the paths present under
that root at the end were already present before that side was drawn. -/
theorem extAtProtocolCut [DecidableEq H] (mentionsP : P → List H) (mentionsD : D → List H)
    (leafP : R → D) (nodeP : H → H → D)
    (nodeMentions : ∀ l r, l ∈ mentionsD (nodeP l r) ∧ r ∈ mentionsD (nodeP l r))
    (post pre : Memo P D A H) (point : P) (side : Bool) (a : A × H)
    (root : H) (named : root ∈ mentionsP point) (idx : List Bool) (row : R)
    (clean : anyStep (digestStep mentionsP mentionsD) (post ++ ((.inl point, side), a) :: pre) =
      false) :
    Ext leafP nodeP (digestMemo (post ++ ((.inl point, side), a) :: pre)) root idx row ↔
      Ext leafP nodeP (digestMemo pre) root idx row := by
  let cut : Memo P D A H := ((.inl point, side), a) :: pre
  have rootNamed : root ∈ history mentionsP mentionsD cut :=
    List.mem_append.mpr (.inl named)
  have rootOld q (h : (q, root) ∈ digestMemo (post ++ cut)) : (q, root) ∈ digestMemo pre :=
    digestBefore mentionsP mentionsD post cut root rootNamed clean q h
  have split : digestMemo (post ++ cut) = digestMemo post ++ digestMemo pre :=
    digestMemoAppend post cut
  have pure := digestMemoClean mentionsP mentionsD (post ++ cut) clean
  change Ext leafP nodeP (digestMemo (post ++ cut)) root idx row ↔
    Ext leafP nodeP (digestMemo pre) root idx row
  constructor
  · intro ⟨path, turns, down⟩
    refine ⟨path, turns, ?_⟩
    cases path with
    | nil => exact rootOld (leafP row) down
    | cons step path =>
      obtain ⟨right, sibling⟩ := step
      obtain ⟨child, node, rest⟩ := down
      have nodeOld := rootOld _ node
      refine ⟨child, nodeOld, ?_⟩
      rw [split] at pure rest
      refine downOld mentionsD leafP nodeP nodeMentions _ _ pure path child row
        ⟨_, root, nodeOld, ?_⟩ rest
      cases right
      · exact (nodeMentions child sibling).1
      · exact (nodeMentions sibling child).2
  · intro ⟨path, turns, down⟩
    refine ⟨path, turns, downMono leafP nodeP _ _ (fun q h => ?_) path root row down⟩
    rw [split]
    exact List.mem_append.mpr (.inr h)

open Lean.Grind in
/-- The defined rows and their values agree at the query cut and at the end.
This is the data read from a commitment by the DKT point predicates. -/
theorem wordAtProtocolCut {K : Type} [Field K] [DecidableEq H] {width : Nat}
    (mentionsP : P → List H) (mentionsD : D → List H)
    (leafP : R → D) (nodeP : H → H → D) (idx : K → List Bool) (row : R → Fin width → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentionsD (nodeP l r) ∧ r ∈ mentionsD (nodeP l r))
    (post pre : Memo P D A H) (point : P) (side : Bool) (a : A × H)
    (root : H) (named : root ∈ mentionsP point)
    (clean : anyStep (digestStep mentionsP mentionsD) (post ++ ((.inl point, side), a) :: pre) =
      false) :
    let m := digestMemo (post ++ ((.inl point, side), a) :: pre)
    let m₀ := digestMemo pre
    definedAt leafP nodeP idx m root = definedAt leafP nodeP idx m₀ root ∧
      halfAt leafP nodeP idx row m root = halfAt leafP nodeP idx row m₀ root := by
  dsimp only
  have same := fun ix r => extAtProtocolCut mentionsP mentionsD leafP nodeP nodeMentions
    post pre point side a root named ix r clean
  have old := tailClean (suffixClean post _ clean)
  exact ⟨definedCongr leafP nodeP idx _ _ root same,
    halfCongr mentionsD leafP nodeP idx row leafInj nodeInj _ _
      (digestMemoClean mentionsP mentionsD _ clean) (digestMemoClean mentionsP mentionsD _ old)
      root same⟩

/-- A work or challenge name carries its full framed prefix and the references
used by the extraction and transcript chronology arguments. -/
structure Prefix (H : Type) where
  bytes : List UInt8
  firstRoot : Option H
  secondRoot : Option H
  state : Option H
  deriving DecidableEq

def Prefix.mentions (p : Prefix H) : List H :=
  p.firstRoot.toList ++ p.secondRoot.toList ++ p.state.toList

theorem Prefix.mentionsCap (p : Prefix H) : p.mentions.length ≤ 3 := by
  rcases p with ⟨_, first, second, state⟩
  cases first <;> cases second <;> cases state <;> simp [Prefix.mentions]

theorem Prefix.rootsCap (p : Prefix H) (state : p.state = none) : p.mentions.length ≤ 2 := by
  simp only [Prefix.mentions, state, Option.toList, List.append_nil]
  cases p.firstRoot <;> cases p.secondRoot <;> simp

/-- Typed digest inputs keep all bytes. References are attached only to roles
that the ideal model tracks, such as a node's two children. -/
inductive DigestInput (H : Type) where
  | leaf (row : List UInt8)
  | node (left right : H)
  | transcript (bytes : List UInt8)
  | expansion (state : H) (parameters : List UInt8)
  | raw (domain input : List UInt8)
  deriving DecidableEq

def DigestInput.mentions : DigestInput H → List H
  | .node left right => [left, right]
  | .expansion state _ => [state]
  | _ => []

theorem DigestInput.mentionsCap (d : DigestInput H) : d.mentions.length ≤ 2 := by
  cases d <;> simp [DigestInput.mentions]

theorem DigestInput.nodeMentions (l r : H) :
    l ∈ (DigestInput.node l r).mentions ∧ r ∈ (DigestInput.node l r).mentions := by
  simp [DigestInput.mentions]

open OracleRounds in
/-- Instantiate both reference caps in the typed digest oracle model.
The refinement must identify actual inputs with these names. In particular,
raw requests for known keys have to be routed to the same oracle entry. -/
theorem openingWithNamedRoots [DecidableEq H] (ua : List A) (ha : List H) (nd : ha.Nodup)
    (gated : Prefix H → Bool) (pass err : Prefix H → A → Bool)
    (points : ∀ p, Dkt26Fold.PointBudget (ua.filter (pass p)).length
      (ua.filter (err p)).length ua.length (gated p))
    (s : Strategy (Prefix H) (DigestInput H) A H) (n digests work challenges : Nat)
    (digestLimit : ∀ t ∈ seqs (pairs ua ha) n, digestCount (run s.joint [] t) ≤ digests)
    (workLimit : ∀ t ∈ seqs (pairs ua ha) n, workCount (run s.joint [] t) ≤ work)
    (challengeLimit : ∀ t ∈ seqs (pairs ua ha) n, challengeCount (run s.joint [] t) ≤ challenges)
    (accepts : List (A × H) → Bool)
    (refinement : ∀ t, accepts t = true → (protocolError gated pass err (run s.joint [] t) ||
      anyStep (digestStep Prefix.mentions DigestInput.mentions) (run s.joint [] t)) = true) :
    Dkt26Fold.fieldSize * ha.length * ((seqs (pairs ua ha) n).filter accepts).length ≤
      ((work + challenges) * ha.length + Dkt26Fold.fieldSize *
        digestBudget 2 3 digests (work + challenges)) * (seqs (pairs ua ha) n).length :=
  openingWithCounters ua ha nd gated pass err points Prefix.mentions DigestInput.mentions
    2 3 Prefix.mentionsCap DigestInput.mentionsCap s.joint n digests work challenges
    digestLimit workLimit challengeLimit accepts refinement

#print axioms extAtProtocolCut
#print axioms wordAtProtocolCut
#print axioms openingWithNamedRoots

end Dkt26Names
