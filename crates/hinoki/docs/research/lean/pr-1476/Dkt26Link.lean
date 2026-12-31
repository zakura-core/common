import Dkt26Model

/-!
The adjacent-fold link from Fold15Rounds, generalized to any lane degree
and to the row predicate of a partial commitment.
-/

namespace Dkt26Link
open Dkt26Fold Dkt26Model Fold15 Fold15List2 Fold15Rounds Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
theorem mergeLaneD (D M V : Nat) (size : M = D * V)
    (f0 f1 : Fin M → K) (l : Fin (2 * V)) :
    laneVecD D (2 * M) (2 * V) (merge M f0 f1) l =
      if l.val % 2 = 0 then laneVecD D M V f0 ⟨l.val / 2, by omega⟩
      else laneVecD D M V f1 ⟨l.val / 2, by omega⟩ := by
  funext i
  have hi := i.isLt
  have hl := l.isLt
  have b1 : i.val * (2 * V) + l.val < 2 * M := by
    subst M
    have : i.val * (2 * V) + 2 * V ≤ D * (2 * V) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [show 2 * (D * V) = D * (2 * V) by ac_rfl]
    omega
  have b2 : i.val * V + l.val / 2 < M := by
    subst M
    have : i.val * V + V ≤ D * V := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have twice : i.val * (2 * V) = 2 * (i.val * V) := by ac_rfl
  have half : (i.val * (2 * V) + l.val) / 2 = i.val * V + l.val / 2 := by omega
  have parity : (i.val * (2 * V) + l.val) % 2 = l.val % 2 := by omega
  by_cases e : l.val % 2 = 0 <;> simp [e, laneVecD, merge, b1, b2, parity, half]

theorem mergeEncodedD (D M V : Nat) (size : M = D * V) (code : List K)
    (recv delta : K → Fin (2 * V) → K) (x r : K) (lo hi : Fin M → K)
    (left : encodedD D M V code lo r = nextRecv recv delta x r)
    (right : encodedD D M V code hi r =
      lin (nextRecv recv delta x r) (nextDelta recv delta x r) 1) :
    encodedD D (2 * M) (2 * V) code (merge M lo hi) r = lin (recv r) (delta r) x := by
  funext l
  have hl := l.isLt
  change dot (laneVecD D (2 * M) (2 * V) (merge M lo hi) l) _ _ = _
  rw [mergeLaneD D M V size]
  by_cases e : l.val % 2 = 0
  · simp only [e, if_true]
    have same := congrFun left ⟨l.val / 2, by omega⟩
    change dot (laneVecD D M V lo ⟨l.val / 2, _⟩) _ _ = _ at same
    rw [same]
    have index : (⟨2 * (l.val / 2), by omega⟩ : Fin (2 * V)) = l :=
      Fin.ext (by simp; omega)
    simp only [nextRecv, evens, index]
  · simp only [e, if_false]
    have same := congrFun right ⟨l.val / 2, by omega⟩
    change dot (laneVecD D M V hi ⟨l.val / 2, _⟩) _ _ = _ at same
    rw [same]
    have index : (⟨2 * (l.val / 2) + 1, by omega⟩ : Fin (2 * V)) = l :=
      Fin.ext (by simp; omega)
    unfold nextRecv nextDelta evens odds lin
    simp only [index]
    grind

/-- Agreement is measured on the rows fixed under the root. -/
noncomputable def state (D N W : Nat) (code rows : List K) (defined : K → Bool)
    (recv delta : K → Fin W → K) (w d : Fin N → K) (target : K) :
    State K (Fin N) K := by
  classical
  exact {
    indices := List.finRange N
    rows := rows
    inputHit := fun lo hi r => defined r &&
      decide (encodedD D N W code lo r = recv r ∧
        encodedD D N W code hi r = lin (recv r) (delta r) 1)
    outputHit := fun x u r => defined r &&
      decide (encodedD D N W code u r = lin (recv r) (delta r) x)
    weights := w
    weightDiff := d
    target := target
  }

/-- No witness for the merged message implies no witness for its two
    halves at the same threshold. This applies at initialization and
    at the raised threshold between folds. -/
theorem nextDoomed (D M V : Nat) (size : M = D * V) (code rows : List K)
    (defined : K → Bool) (recv delta : K → Fin (2 * V) → K)
    (w d weights : Fin (2 * M) → K) (target claim x : K) (stage : Stage) (fold : Nat)
    (none : ¬ ∃ u, dot u weights (List.finRange (2 * M)) = claim ∧
      stage.agreementAt fold ≤
        (rows.filter ((state D (2 * M) (2 * V) code rows defined recv delta w d target).outputHit
          x u)).length) :
    ¬ State.prior (state D M V code rows defined (nextRecv recv delta x) (nextDelta recv delta x)
      (evens M weights) (fun p => odds M weights p - evens M weights p) claim) stage fold := by
  classical
  intro witness
  obtain ⟨lo, hi, hclaim, hagree⟩ := witness
  have l0 : lin (evens M weights) (fun p => odds M weights p - evens M weights p) 0 =
      evens M weights := by funext p; unfold lin; grind
  have l1 : lin (evens M weights) (fun p => odds M weights p - evens M weights p) 1 =
      odds M weights := by funext p; unfold lin; grind
  change dot lo (lin (evens M weights) (fun p => odds M weights p - evens M weights p) 0)
    (List.finRange M) + dot hi (lin (evens M weights)
      (fun p => odds M weights p - evens M weights p) 1) (List.finRange M) = claim at hclaim
  rw [l0, l1] at hclaim
  apply none
  refine ⟨merge M lo hi, ?_, ?_⟩
  · rw [mergeDot]
    exact hclaim
  · apply Nat.le_trans hagree
    apply filterLe rows
    intro r _ hit
    simp only [state, Bool.and_eq_true, decide_eq_true_eq] at hit ⊢
    exact ⟨hit.1, mergeEncodedD D M V size code recv delta x r lo hi hit.2.1 hit.2.2⟩

#print axioms mergeEncodedD
#print axioms nextDoomed

end Dkt26Link
