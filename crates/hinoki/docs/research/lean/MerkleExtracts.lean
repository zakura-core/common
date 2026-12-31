/-
MerkleExtracts • Lean 4.24.0 • imports Fold15Erasures and MerkleOracle
Run LEAN_PATH=<dir of the .olean files> lean -DwarningAsError=true MerkleExtracts.lean

`Fold15.Extracts`, the hypothesis that `Fold15Erasures`, `Fold15Masked`
and `Fold15Sound.soundMasked` take about the hash, as a theorem about a
clean memo of the oracle of `MerkleOracle`.

A first-tree row is a leaf of data `R` (its lanes, and its salt where the
tree has one). `ev` and `dl` read the two halves that the fold theorems
call `recv` and `delta`; `idx r` is the place of the row at the point `r`,
as the turns from the root down. With the memo at the end `ext ++ m0`,
clean, and a point of `m0` mentioning the root:

* `definedAt m0 rt r`   the older memo `m0` has a leaf at the row's place;
* `recvAt`, `deltaAt`   that leaf's two halves (zero where there is none);
* `Opened m rt r v dv`  the verifier accepts, in the memo at the end, a
                        leaf at the row's place whose halves are `v`, `dv`.

`extractsOfClean` is `Fold15.Extracts definedAt recvAt deltaAt Opened`.
`extractsRows` is the form `Fold15Sound.soundMasked` takes, with the row
whole and the second half zero.

How `soundMasked` would use it. Its hypothesis `extracts` becomes "the
memo at the end is clean". `MerkleOracle.cleanBound` bounds the tapes on
which it is not by `T * (μ + (μ+1) * T) / H`, to be added to `T / 2^128`.
For that the digest oracle has to be among the oracle points of
`Fold15Sound`, with `T` counting its asks too; that join is not made
here. With `H = 2^256` and `μ = 2` the added term is about
`3 T^2 / 2^256`. It is at most `T / 2^128` only while `3 T ≤ 2^128`, so
the sum can be stated as `2 T / 2^128` for `T` up to about `2^126` and not
beyond: a 256-bit digest gives a birthday bound, and no finer accounting
of which asks are tree nodes removes the square.
-/
import Fold15Erasures
import MerkleOracle

namespace MerkleOracle
open Lean.Grind OracleRounds
variable {K A P R : Type} [Field K] [DecidableEq A] [DecidableEq P] {W : Nat}
variable (mentions : P → List A) (leafP : R → P) (nodeP : A → A → P)
variable (ev dl : R → Fin W → K) (idx : K → List Bool)

/-- The older memo has a leaf at the place of the row at `r`. -/
noncomputable def definedAt (m0 : List (P × A)) (rt : A) (r : K) : Bool :=
  @decide (∃ row, Ext leafP nodeP m0 rt (idx r) row) (Classical.propDecidable _)

/-- A half of the leaf the older memo has at the row's place. -/
noncomputable def halfAt (half : R → Fin W → K) (m0 : List (P × A)) (rt : A) (r : K) :
    Fin W → K :=
  @dite _ (∃ row, Ext leafP nodeP m0 rt (idx r) row) (Classical.propDecidable _)
    (fun h => half (Classical.choose h)) (fun _ _ => 0)

/-- The verifier accepts, in the memo `m`, an opening of the row at `r`
to the halves `v` and `dv`. -/
def Opened (m : List (P × A)) (rt : A) (r : K) (v dv : Fin W → K) : Prop :=
  ∃ row path, Accepts leafP nodeP m rt row path ∧ path.reverse.map Prod.fst = idx r ∧
    ev row = v ∧ dl row = dv

omit [DecidableEq P] in
theorem halfOf (half : R → Fin W → K)
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (m0 : List (P × A)) (clean : Clean mentions m0) (rt : A) (r : K) (row : R)
    (h : Ext leafP nodeP m0 rt (idx r) row) :
    halfAt leafP nodeP idx half m0 rt r = half row := by
  have ex : ∃ row, Ext leafP nodeP m0 rt (idx r) row := ⟨row,h⟩
  have same : Classical.choose ex = row :=
    extUnique mentions leafP nodeP leafInj nodeInj m0 clean rt (idx r) _ _
      (Classical.choose_spec ex) h
  unfold halfAt
  rw [@dif_pos _ (Classical.propDecidable _) ex,same]

/-- `Extracts` from a clean memo. The memo at the end is `ext ++ m0`, and
a point of the older part `m0` mentions the root. Every opening accepted
at the end is of a row that `m0` already has, with the values it has. -/
theorem extractsOfClean
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) :
    Fold15.Extracts (definedAt leafP nodeP idx m0 rt) (halfAt leafP nodeP idx ev m0 rt)
      (halfAt leafP nodeP idx dl m0 rt) (Opened leafP nodeP ev dl idx (ext ++ m0) rt) := by
  intro r v dv op
  obtain ⟨row,path,acc,place,hv,hd⟩ := op
  have x := extraction mentions leafP nodeP nodeMentions ext m0 clean rt rooted row path acc
  rw [place] at x
  have c0 := cleanSuffix mentions ext m0 clean
  refine ⟨?_,?_,?_⟩
  · unfold definedAt
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨row,x⟩
  · rw [halfOf mentions leafP nodeP idx ev leafInj nodeInj m0 c0 rt r row x,hv]
  · rw [halfOf mentions leafP nodeP idx dl leafInj nodeInj m0 c0 rt r row x,hd]

/-- The form `Fold15Sound.soundMasked` takes: the row whole, read by `ev`,
and the second half zero. -/
theorem extractsRows
    (leafInj : ∀ r r', leafP r = leafP r' → r = r')
    (nodeInj : ∀ l r l' r', nodeP l r = nodeP l' r' → l = l' ∧ r = r')
    (nodeMentions : ∀ l r, l ∈ mentions (nodeP l r) ∧ r ∈ mentions (nodeP l r))
    (ext m0 : List (P × A)) (clean : Clean mentions (ext ++ m0)) (rt : A)
    (rooted : ∃ p a, (p,a) ∈ m0 ∧ rt ∈ mentions p) :
    Fold15.Extracts (definedAt leafP nodeP idx m0 rt) (halfAt leafP nodeP idx ev m0 rt)
      (fun _ _ => (0 : K))
      (fun r v dv => Opened leafP nodeP ev (fun _ _ => (0 : K)) idx (ext ++ m0) rt r v dv) := by
  intro r v dv op
  have base := extractsOfClean mentions leafP nodeP ev (fun _ _ => (0 : K)) idx leafInj nodeInj
    nodeMentions ext m0 clean rt rooted r v dv op
  obtain ⟨row,path,acc,place,hv,hd⟩ := op
  exact ⟨base.1,base.2.1,hd⟩

#print axioms extractsOfClean
#print axioms extractsRows
end MerkleOracle
