import Dkt26Policy

namespace Dkt26Transfers
open Dkt26Fold AgreementLoss Fold15

section Deep
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

noncomputable def equalEvaluation (N lanes : Nat) (basis : List K)
    (u v : Fin N → K) (z : K) : Bool := by
  classical
  exact decide (dot u (scalar N basis lanes z) (List.finRange N) =
    dot v (scalar N basis lanes z) (List.finRange N))

/-- The old scalar DEEP map is a zero evader for any exported sample
    count. Use the interleaved basis at the initial fold and one lane
    thereafter, with the same degree bound in both cases. -/
theorem deepEvader (f : Fold) (N lanes : Nat) (basis : List K)
    (nz : ∀ c ∈ basis, c ≠ 0) (positive : 0 < lanes)
    (fits : ∀ i < N, i / lanes < 2 ^ basis.length)
    (active : N ≤ 2 ^ f.halfLog) (small : 2 ^ f.halfLog < fieldSize)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = fieldSize)
    (u v : Fin N → K) (distinct : u ≠ v) :
    ((tuples dom f.samples).filter
      (fun zs => zs.all (equalEvaluation N lanes basis u v))).length ≤
      (2 ^ f.halfLog)^f.samples := by
  classical
  let bound := 2 ^ f.halfLog
  let p := fun z => dot u (scalar N basis lanes z) (List.finRange N) -
    dot v (scalar N basis lanes z) (List.finRange N)
  have ⟨degree, nonzero⟩ :=
    scalarPoly N lanes bound basis nz positive fits (Nat.le_succ_of_le active)
      small dom nd sz u v distinct
  have roots : (dom.filter (equalEvaluation N lanes basis u v)).length ≤ bound := by
    apply rootCount bound p degree nonzero _ (nd.filter _)
    intro z hz
    have same := (List.mem_filter.mp hz).2
    unfold equalEvaluation at same
    rw [decide_eq_true_eq] at same
    dsimp [p]
    rw [same]
    grind
  rw [tupleFilter, tupleSize]
  exact Nat.pow_le_pow_left roots _

end Deep

section Batch
open Lean.Grind
variable {K I : Type} [Field K] [IsCharP K 2]

/-- The existing arbitrary-arity batch lemma, with the cap of the exported
    stage. The only equations counted are those sent in this fold's batch. -/
theorem batchError (s : Stage) (is : List I) (es : List (Equation I K))
    (cs : List (I → K)) (cap : cs.length ≤ s.listBound)
    (dom : List K) (nd : dom.Nodup) (sz : dom.length = fieldSize) (nonempty : 0 < es.length) :
    fieldSize * ((tuples dom es.length).filter (batchBad is es cs)).length ≤
      s.listBound * (tuples dom es.length).length := by
  have localBound := Fold15Switch.batchBudgetM is es cs dom nd sz
  rw [countFilter] at localBound
  have hlen : es.length - 1 + 1 = es.length := by omega
  have powEq : fieldSize * q^(es.length - 1) = fieldSize^es.length := by
    have eq : q = fieldSize := rfl
    rw [eq, Nat.mul_comm]
    exact (Nat.pow_succ _ _).symm.trans (congrArg (fieldSize^·) hlen)
  rw [tupleSize, sz]
  calc
    fieldSize * ((tuples dom es.length).filter (batchBad is es cs)).length ≤
        fieldSize * (cs.length * q^(es.length - 1)) := Nat.mul_le_mul_left _ localBound
    _ = cs.length * fieldSize^es.length := by rw [Nat.mul_left_comm, powEq]
    _ ≤ _ := Nat.mul_le_mul_right _ cap

end Batch

section Queries
open Fold15Switch
variable {Row C : Type} [DecidableEq Row]

/-- Use the old distinct-draw count at the new final agreement. -/
theorem queryWithinAgreement (s : Stage) (valid : s.queryValid)
    (rows : List Row) (nd : rows.Nodup) (nr : rows.length = s.rows)
    (agree : Row → Bool) (cap : (rows.filter agree).length ≤ s.finalAgreement)
    (accept : List Row → Bool)
    (inside : ∀ t ∈ arr rows s.queries, accept t = true → t.all agree = true) :
    fieldSize * ((arr rows s.queries).filter accept).length ≤
      2 ^ s.queryWork * (arr rows s.queries).length := by
  have h := Fold15Rounds.filterLe (arr rows s.queries) accept (fun t => t.all agree) inside
  have b := arrAll rows nd agree s.queries
  rw [countFilter] at b
  apply queryError s valid
  rw [arrSize rows nd, nr]
  rw [Nat.mul_comm (fall s.finalAgreement s.queries)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.le_trans b (fallMono _ _ cap _)))

/-- The switch can charge agreement against one candidate fixed by the
    pins across every possible query draw. The same row bound applies when
    the terminal polynomial supplies that candidate directly. -/
theorem queryAfterPins (s : Stage) (valid : s.queryValid)
    (rows : List Row) (nd : rows.Nodup) (nr : rows.length = s.rows)
    (pinned : C → Prop) (agree : C → Row → Bool)
    (unique : ∀ c d, pinned c → pinned d → c = d)
    (cap : ∀ c, pinned c → (rows.filter (agree c)).length ≤ s.finalAgreement)
    (accept : List Row → Bool)
    (accepted : ∀ t ∈ arr rows s.queries, accept t = true →
      ∃ c, pinned c ∧ t.all (agree c) = true) :
    fieldSize * ((arr rows s.queries).filter accept).length ≤
      2 ^ s.queryWork * (arr rows s.queries).length := by
  classical
  by_cases some : ∃ t ∈ arr rows s.queries, accept t = true
  · obtain ⟨t, ht, ok⟩ := some
    obtain ⟨candidate, hc, _⟩ := accepted t ht ok
    apply queryWithinAgreement s valid rows nd nr (agree candidate) (cap candidate hc) accept
    intro t ht ok
    obtain ⟨other, ho, agrees⟩ := accepted t ht ok
    simpa [unique other candidate ho hc] using agrees
  · have empty : (arr rows s.queries).filter accept = [] :=
      List.filter_eq_nil_iff.mpr (fun t ht hok => some ⟨t, ht, hok⟩)
    simp [empty]

end Queries

#print axioms batchError
#print axioms deepEvader
#print axioms queryAfterPins

end Dkt26Transfers
