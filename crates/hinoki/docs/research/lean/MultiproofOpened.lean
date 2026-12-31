/-
MultiproofOpened • Lean 4.24.0 • MerkleExtracts, Multiproof
Run LEAN_PATH=<modules>:. lean -DwarningAsError=true MultiproofOpened.lean

`Multiproof.multiSingle` in the forms the rest of the development uses.

* `multiExt`: with a clean memo `ext ++ m0` whose older part names the
  root, every leaf a multiproof opens is the leaf `m0` already has at the
  place of its position (`MerkleOracle.extraction` on each single path).
* `multiOpened`: every row a multiproof opens is `MerkleOracle.Opened`,
  the predicate `MerkleExtracts.extractsOfClean`, `OpeningHash.openedOf`
  and `FullHash` read the verifier's openings through. So those files'
  statements hold for the verifier that checks multiproofs: wherever they
  ask that a row is `Opened`, a multiproof accepted for a list of rows
  holding it gives that.

The place of a row: `idx r` lists the turns from the root down, so it is
the reverse of `Multiproof.turns h (pos r)`, the turns of the row's
position from the leaf up. That `idx` and `pos` are so related is a
hypothesis (`place`); it is how the Rust numbers leaves.
-/
import MerkleExtracts
import Multiproof

namespace Multiproof
open Lean.Grind OracleRounds MerkleOracle
variable {K A P R : Type} [Field K] [DecidableEq A] [DecidableEq P] {W : Nat}
variable (mentions : P → List A) (leafP : R → P) (nodeP : A → A → P)
variable (ev dl : R → Fin W → K) (idx : K → List Bool)

omit [DecidableEq A] [Field K] in
/-- Every leaf of an accepted multiproof is opened by a single path. -/
theorem multiOpened (m : List (P × A)) (h : Nat) (rt : A) (leaves : List (Nat × R))
    (sib : List A) (sorted : (leaves.map Prod.fst).Pairwise (· < ·))
    (small : ∀ x ∈ leaves, x.1 < 2^h)
    (acc : MultiAccepts leafP nodeP m h rt leaves sib)
    (pos : K → Nat) (place : ∀ r, idx r = (turns h (pos r)).reverse)
    (r : K) (row : R) (hx : (pos r, row) ∈ leaves) :
    Opened leafP nodeP ev dl idx m rt r (ev row) (dl row) := by
  obtain ⟨path,accepts,ht⟩ := multiSingle leafP nodeP m h rt leaves sib sorted small acc
    (pos r, row) hx
  refine ⟨row,path,accepts,?_,rfl,rfl⟩
  rw [List.map_reverse, ht, place]

/-- Every leaf of an accepted multiproof is the leaf the older memo has
at the place of its position. -/
theorem multiExt
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (h : Nat) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p)
    (leaves : List (Nat × R)) (sib : List A)
    (sorted : (leaves.map Prod.fst).Pairwise (· < ·)) (small : ∀ x ∈ leaves, x.1 < 2^h)
    (acc : MultiAccepts leafP nodeP (ext ++ m0) h rt leaves sib) :
    ∀ x ∈ leaves, Ext leafP nodeP m0 rt (turns h x.1).reverse x.2 := by
  intro x hx
  obtain ⟨path,accepts,ht⟩ := multiSingle leafP nodeP (ext ++ m0) h rt leaves sib sorted small
    acc x hx
  have := extraction mentions leafP nodeP nodeMentions ext m0 clean rt rooted x.2 path accepts
  rw [List.map_reverse, ht] at this
  exact this

#print axioms multiOpened
#print axioms multiExt
end Multiproof
