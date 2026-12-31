import Dkt26Link
import Fold15Init

/-!
The two-level opening invariant for the four-fold stages in the
exported payment profile. The round inputs share the same partial
word across a level. The switch uses the complete list of the second
root and pins fixed before the first level's distinct row queries.
-/

namespace Dkt26Trace
open Dkt26Fold Dkt26Model Fold15 Fold15Rounds Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

structure Input (K : Type) (N W : Nat) where
  code : List K
  rows : List K
  defined : K → Bool
  recv : K → Fin W → K
  delta : K → Fin W → K
  weights : Fin N → K
  diff : Fin N → K
  target : K

noncomputable def Input.state (a : Input K N W) (D : Nat) : State K (Fin N) K :=
  Dkt26Link.state D N W a.code a.rows a.defined a.recv a.delta a.weights a.diff a.target

def Input.next (a : Input K (2 * N) (2 * W)) (x : K) (w : Fin (2 * N) → K)
    (target : K) : Input K N W where
  code := a.code
  rows := a.rows
  defined := a.defined
  recv := nextRecv a.recv a.delta x
  delta := nextDelta a.recv a.delta x
  weights := evens N w
  diff := fun p => odds N w p - evens N w p
  target := target

structure Round (K : Type) (N W : Nat) where
  input : Input K N W
  samples : Nat
  deep : Fin samples → Fin N → K
  reply : Reply K samples
  x : K
  batch : List K

noncomputable def Round.claim (r : Round K N W) (D : Nat) : (Fin N → K) × K :=
  combine ((r.input.state D).equations r.deep r.reply r.x) r.batch

noncomputable def Round.next (r : Round K (2 * N) (2 * W)) (D : Nat) : Input K N W :=
  r.input.next r.x (r.claim D).1 (r.claim D).2

def Round.Witness (r : Round K N W) (D : Nat) (s : Stage) (j : Nat) : Prop :=
  ∃ u, dot u (r.claim D).1 (List.finRange N) = (r.claim D).2 ∧
    s.agreementAt (j + 1) ≤ (r.input.rows.filter ((r.input.state D).outputHit r.x u)).length

def Round.Good (r : Round K N W) (D : Nat) (s : Stage) (j : Nat) : Prop :=
  ¬ (r.input.state D).pretender s j r.deep r.reply r.x ∧
  ∃ cs : List (Fin N → K),
    (∀ u, s.agreementAt (j + 1) ≤
      (r.input.rows.filter ((r.input.state D).outputHit r.x u)).length → u ∈ cs) ∧
    batchBad (List.finRange N) ((r.input.state D).equations r.deep r.reply r.x)
      cs r.batch = false

omit [IsCharP K 2] in
/-- A failed round predicate is charged to a fold or batch point when
    the commitment supplies its complete candidate list. -/
theorem Round.localEvent (r : Round K N W) (D : Nat) (s : Stage) (j : Nat)
    (cs : List (Fin N → K)) (complete : ∀ u, s.agreementAt (j + 1) ≤
      (r.input.rows.filter ((r.input.state D).outputHit r.x u)).length → u ∈ cs)
    (bad : ¬ r.Good D s j) :
    (r.input.state D).pretender s j r.deep r.reply r.x ∨
    batchBad (List.finRange N) ((r.input.state D).equations r.deep r.reply r.x)
      cs r.batch = true := by
  classical
  by_cases pretender : (r.input.state D).pretender s j r.deep r.reply r.x
  · exact .inl pretender
  · refine .inr ?_
    cases h : batchBad (List.finRange N) ((r.input.state D).equations r.deep r.reply r.x)
      cs r.batch
    · exact (bad ⟨pretender, cs, complete, h⟩).elim
    · rfl

theorem Round.noWitness (r : Round K N W) (D : Nat) (s : Stage) (j : Nat)
    (prior : ¬ (r.input.state D).prior s j) (good : r.Good D s j) :
    ¬ r.Witness D s j := by
  obtain ⟨foldGood, cs, complete, batchGood⟩ := good
  exact batchPreservesDoomed (r.input.state D) s j r.deep r.reply r.x prior foldGood
    cs complete r.batch batchGood

theorem Round.noNext (r : Round K (2 * N) (2 * W)) (D : Nat) (s : Stage) (j : Nat)
    (size : N = D * W) (no : ¬ r.Witness D s j) :
    ¬ ((r.next D).state D).prior s (j + 1) :=
  Dkt26Link.nextDoomed D N W size r.input.code r.input.rows r.input.defined r.input.recv
    r.input.delta r.input.weights r.input.diff (r.claim D).1 r.input.target (r.claim D).2
    r.x s (j + 1) no

structure Level (K : Type) (D : Nat) where
  first : Round K (2 * (2 * (2 * D))) (2 * (2 * (2 * 1)))
  second : Round K (2 * (2 * D)) (2 * (2 * 1))
  third : Round K (2 * D) (2 * 1)
  last : Round K D 1

def Level.Linked (l : Level K D) : Prop :=
  l.second.input = l.first.next D ∧ l.third.input = l.second.next D ∧
    l.last.input = l.third.next D

def Level.Good (l : Level K D) (s : Stage) : Prop :=
  l.first.Good D s 0 ∧ l.second.Good D s 1 ∧ l.third.Good D s 2 ∧ l.last.Good D s 3

/-- Four folds raise agreement by exactly four increments. -/
theorem Level.noWitness (l : Level K D) (s : Stage) (linked : l.Linked)
    (prior : ¬ (l.first.input.state D).prior s 0) (good : l.Good s) :
    ¬ l.last.Witness D s 3 := by
  obtain ⟨link1, link2, link3⟩ := linked
  obtain ⟨g0, g1, g2, g3⟩ := good
  have h0 := l.first.noWitness D s 0 prior g0
  have p1 := l.first.noNext D s 0 (by omega) h0
  rw [← link1] at p1
  have h1 := l.second.noWitness D s 1 p1 g1
  have p2 := l.second.noNext D s 1 (by omega) h1
  rw [← link2] at p2
  have h2 := l.third.noWitness D s 2 p2 g2
  have p3 := l.third.noNext D s 2 (by omega) h2
  rw [← link3] at p3
  exact l.last.noWitness D s 3 p3 g3

omit [IsCharP K 2] in
theorem Round.far (r : Round K N W) (D : Nat) (s : Stage) (j : Nat)
    (last : j + 1 = s.folds) (no : ¬ r.Witness D s j) (u : Fin N → K)
    (claim : dot u (r.claim D).1 (List.finRange N) = (r.claim D).2) :
    (r.input.rows.filter ((r.input.state D).outputHit r.x u)).length ≤ s.finalAgreement := by
  apply Nat.le_of_lt
  rw [Stage.finalAgreement, ← last]
  exact Nat.lt_of_not_ge (fun near => no ⟨u, claim, near⟩)

section Initial

open Fold15Init in
/-- The initial binding values name at most one near message. Unbatching
    the statement and those values yields a witness of a true claim. -/
theorem initialBatch (n lanes : Nat) (code dom values : List K) (lengths : dom.length = values.length)
    (cs : List (Fin n → K)) (w : Fin n → K) (claim : K)
    (bindGood : bindBad n lanes code cs dom = false)
    (falseClaim : FalseClaim n lanes code cs w claim dom values)
    (gs : List K) (batchGood : batchBad (List.finRange n)
      (bindEqs n lanes code w claim dom values) cs gs = false) :
    ¬ ∃ u ∈ cs, dot u (combine (bindEqs n lanes code w claim dom values) gs).1
        (List.finRange n) = (combine (bindEqs n lanes code w claim dom values) gs).2 := by
  intro witness
  obtain ⟨u, mem, equation⟩ := witness
  have eqs := unbatch (List.finRange n) (bindEqs n lanes code w claim dom values)
    cs gs batchGood u mem equation
  have consistent : Consistent n lanes code dom values u := by
    intro p hp
    exact eqs (bindRow n lanes code p.1, p.2)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  have h := eqs (w, claim) (by simp [bindEqs])
  rcases falseClaim with ⟨v, hv, cv, wrong⟩ | none
  · rw [committedUnique n lanes code cs dom values lengths bindGood u v mem hv consistent cv] at h
    exact wrong h
  · exact none u mem consistent

/-- The first fold reads the even and odd lanes of the committed word.
    A batch on that word sets its initial weights and claim. -/
theorem inputDoomed (a : Input K (2 * N) (2 * W)) (D : Nat) (s : Stage)
    (size : N = D * W) (w : Fin (2 * N) → K) (claim : K) (cs : List (Fin (2 * N) → K))
    (complete : ∀ u, s.agreement ≤
      (a.rows.filter ((a.state D).outputHit 0 u)).length → u ∈ cs)
    (no : ¬ ∃ u ∈ cs, dot u w (List.finRange (2 * N)) = claim) :
    ¬ ((a.next 0 w claim).state D).prior s 0 := by
  apply Dkt26Link.nextDoomed D N W size a.code a.rows a.defined a.recv a.delta a.weights
    a.diff w a.target claim 0 s 0
  intro witness
  obtain ⟨u, eq, near⟩ := witness
  exact no ⟨u, complete u (by simpa [Stage.agreementAt] using near), eq⟩

end Initial

section Query

open Fold15Switch
variable [DecidableEq K]

/-- Fix the switch candidate by its pins before the query draw. Unbatching
    connects every accepted query to that candidate and to the last claim. -/
theorem switchQuery (r : Round K N 1) (D : Nat) (s : Stage) (j : Nat)
    (last : j + 1 = s.folds) (valid : s.queryValid) (no : ¬ r.Witness D s j)
    (distinct : r.input.rows.Nodup) (size : r.input.rows.length = s.rows)
    (cs : List (Fin N → K)) (pins : List K) (pinsLen : pins.length = b)
    (pinGood : pinBad N r.input.code cs pins = false) (values : Fin b → K)
    (fv : K → K) (opens : K → Bool)
    (link : ∀ u row, opens row = true → ev N r.input.code u row = fv row →
      (r.input.state D).outputHit r.x u row = true) :
    fieldSize * ((arr r.input.rows s.queries).filter
        (luckyB N r.input.code cs (r.claim D).1 (r.claim D).2 b fv opens pins values)).length ≤
      2 ^ s.queryWork * (arr r.input.rows s.queries).length := by
  let pinned := fun u => u ∈ cs ∧ dot u (r.claim D).1 (List.finRange N) = (r.claim D).2 ∧
    ∀ i : Fin b, ev N r.input.code u (pins.getD i.val 0) = values i
  apply Dkt26Transfers.queryAfterPins s valid r.input.rows distinct size pinned
    ((r.input.state D).outputHit r.x)
  · intro u v hu hv
    apply pinUnique N r.input.code cs pins pinGood u v hu.1 hv.1
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    let k : Fin b := ⟨i.val, pinsLen ▸ i.isLt⟩
    have eq : pins.getD k.val 0 = pins.get i := by simp [k, List.getD]
    rw [← eq, hu.2.2 k, hv.2.2 k]
  · exact fun u hu => r.far D s j last no u hu.2.1
  · intro t _ ht
    obtain ⟨opened, u, mem, equations⟩ := (luckyIff N r.input.code cs (r.claim D).1
      (r.claim D).2 b fv opens pins values t).mp ht
    refine ⟨u, ⟨mem, equations _ (by simp [switchEqs]), ?_⟩, List.all_eq_true.mpr ?_⟩
    · intro i
      apply equations (scalar N r.input.code 1 (pins.getD i.val 0), values i)
      apply List.mem_cons.mpr
      refine .inr (List.mem_append_left _ (List.mem_map.mpr ⟨i, ?_, rfl⟩))
      apply List.mem_iff_get.mpr
      refine ⟨⟨i.val, by rw [List.length_finRange]; exact i.isLt⟩, ?_⟩
      apply Fin.ext
      simp
    · intro row memRow
      apply link u row (opened row memRow)
      apply equations (scalar N r.input.code 1 row, fv row)
      apply List.mem_cons.mpr
      exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨row, memRow, rfl⟩))

omit [DecidableEq K] in
/-- If the switch rows are open and no member of the second root's
    list can pass all the equations, a good batch leaves no witness. -/
theorem switchBatch (code : List K) (cs : List (Fin N → K)) (w : Fin N → K) (claim : K)
    (pins : List K) (values : Fin b → K) (fv : K → K) (opens : K → Bool)
    (t gs : List K) (opened : ∀ row ∈ t, opens row = true)
    (cold : luckyB N code cs w claim b fv opens pins values t = false)
    (good : batchBad (List.finRange N) (switchEqs N code w claim b fv pins values t) cs gs = false) :
    ¬ ∃ u ∈ cs, dot u (combine (switchEqs N code w claim b fv pins values t) gs).1
      (List.finRange N) = (combine (switchEqs N code w claim b fv pins values t) gs).2 := by
  rintro ⟨u, hu, eq⟩
  have hit := (luckyIff N code cs w claim b fv opens pins values t).mpr
    ⟨opened, u, hu, unbatch (List.finRange N) (switchEqs N code w claim b fv pins values t)
      cs gs good u hu eq⟩
  simp [cold] at hit

omit [IsCharP K 2] in
/-- For a fixed terminal polynomial, the extracted openings give a
    distinct query draw in its agreement set. -/
theorem terminalQuery (r : Round K N 1) (D : Nat) (s : Stage) (j : Nat)
    (last : j + 1 = s.folds) (valid : s.queryValid) (no : ¬ r.Witness D s j)
    (distinct : r.input.rows.Nodup) (size : r.input.rows.length = s.rows)
    (u : Fin N → K) (claim : dot u (r.claim D).1 (List.finRange N) = (r.claim D).2)
    (accept : List K → Bool)
    (link : ∀ t ∈ arr r.input.rows s.queries, accept t = true →
      t.all ((r.input.state D).outputHit r.x u) = true) :
    fieldSize * ((arr r.input.rows s.queries).filter accept).length ≤
      2 ^ s.queryWork * (arr r.input.rows s.queries).length :=
  Dkt26Transfers.queryWithinAgreement s valid r.input.rows distinct size
    ((r.input.state D).outputHit r.x u) (r.far D s j last no u claim) accept link

structure Switch (K : Type) (N : Nat) where
  code : List K
  candidates : List (Fin N → K)
  pins : List K
  values : Fin 2 → K
  foldedValue : K → K
  opens : K → Bool
  rows : List K
  batch : List K

def Switch.equations (cut : Switch K N) (claim : (Fin N → K) × K) :=
  switchEqs N cut.code claim.1 claim.2 2 cut.foldedValue cut.pins cut.values cut.rows

omit [DecidableEq K] in
/-- A linked, accepting trace must enter one of the model's error
    events. The final row event can be charged only after the second
    level reaches the last query with no eligible witness. -/
theorem openingEvents (first : Level K (2 * (2 * (2 * (2 * D))))) (second : Level K D)
    (s1 s2 : Stage) (cut : Switch K (2 * (2 * (2 * (2 * D)))))
    (firstLink : first.Linked) (secondLink : second.Linked)
    (prior : ¬ (first.first.input.state (2 * (2 * (2 * (2 * D))))).prior s1 0)
    (word : Input K (2 * (2 * (2 * (2 * D)))) (2 * (2 * (2 * (2 * 1)))))
    (complete : ∀ u, s2.agreement ≤ (word.rows.filter ((word.state D).outputHit 0 u)).length →
      u ∈ cut.candidates)
    (switchLink :
      let eq := combine (cut.equations (first.last.claim (2 * (2 * (2 * (2 * D)))))) cut.batch
      second.first.input = word.next 0 eq.1 eq.2)
    (opened : ∀ row ∈ cut.rows, cut.opens row = true)
    (terminal : Fin D → K)
    (terminalClaim : dot terminal (second.last.claim D).1 (List.finRange D) = (second.last.claim D).2)
    (terminalRows : List K)
    (terminalChecked : terminalRows.all ((second.last.input.state D).outputHit second.last.x terminal)
      = true) :
    let c1 := first.last.claim (2 * (2 * (2 * (2 * D))))
    ¬ first.Good s1 ∨
    (¬ first.last.Witness (2 * (2 * (2 * (2 * D)))) s1 3 ∧
      luckyB _ cut.code cut.candidates c1.1 c1.2 2 cut.foldedValue cut.opens cut.pins cut.values
        cut.rows = true) ∨
    batchBad (List.finRange _) (cut.equations c1) cut.candidates cut.batch = true ∨
    ¬ second.Good s2 ∨
    (¬ second.last.Witness D s2 3 ∧
      dot terminal (second.last.claim D).1 (List.finRange D) = (second.last.claim D).2 ∧
      terminalRows.all ((second.last.input.state D).outputHit second.last.x terminal) = true) := by
  classical
  dsimp only at switchLink ⊢
  by_cases live1 : first.Good s1
  · refine .inr ?_
    let c1 := first.last.claim (2 * (2 * (2 * (2 * D))))
    cases lucky : luckyB _ cut.code cut.candidates c1.1 c1.2 2 cut.foldedValue cut.opens
      cut.pins cut.values cut.rows with
    | true => exact .inl ⟨first.noWitness s1 firstLink prior live1, rfl⟩
    | false =>
      refine .inr ?_
      cases batch : batchBad (List.finRange _) (cut.equations c1) cut.candidates cut.batch with
      | true => exact .inl rfl
      | false =>
        refine .inr ?_
        by_cases live2 : second.Good s2
        · refine .inr ⟨?_, terminalClaim, terminalChecked⟩
          apply second.noWitness s2 secondLink _ live2
          rw [switchLink]
          exact inputDoomed word D s2 (by omega) _ _ cut.candidates complete
            (switchBatch cut.code cut.candidates c1.1 c1.2 cut.pins cut.values cut.foldedValue
              cut.opens cut.rows cut.batch opened lucky batch)
        · exact .inl live2
  · exact .inl live1

end Query

#print axioms Level.noWitness
#print axioms Round.localEvent
#print axioms initialBatch
#print axioms inputDoomed
#print axioms switchQuery
#print axioms switchBatch
#print axioms terminalQuery
#print axioms openingEvents

end Dkt26Trace
