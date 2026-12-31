import Fold15List2
import OracleSides

/-!
Fold and query budgets for the policy in Common PR #1476.

The paper's DEEP bound and the correspondence between a Rust transcript and
the opening's error events are explicit premises. The counting argument for
work and challenge queries reuses the existing split-oracle proof.
-/

namespace Dkt26Fold
open AgreementLoss (fall)

def fieldSize : Nat := 2 ^ 128

structure Stage where
  rows : Nat
  degree : Nat
  agreement : Nat
  raise : Nat
  folds : Nat
  listBound : Nat
  multiplicity : Nat
  mcaBound : Nat
  foldWork : Nat
  batchWork : Nat
  queries : Nat
  queryWork : Nat
  deriving Repr

def Stage.agreementAt (s : Stage) (fold : Nat) : Nat := s.agreement + fold * s.raise

def lineCapAt (rows agreement raise : Nat) : Nat :=
  max 2 (1 + (rows - agreement + raise) / (raise + 1))

def Stage.lineCap (s : Stage) : Nat := lineCapAt s.rows s.agreement s.raise

def Stage.tripleCutoff (s : Stage) : Nat := 2 ^ s.foldWork - 2 * s.listBound + 1

def Stage.foldBudget (s : Stage) : Nat := s.tripleCutoff - 1 + 2 * s.listBound

def Stage.tripleDenominator (s : Stage) : Nat :=
  s.tripleCutoff * (s.tripleCutoff - 1) * (s.tripleCutoff - s.lineCap)

def Stage.dktPremises (s : Stage) : Prop :=
  1 ≤ s.degree ∧ s.degree + 2 ≤ s.agreement ∧
  s.agreementAt s.folds < s.rows ∧ 3 ≤ s.multiplicity ∧
  (2 * s.multiplicity * s.agreement)^2 ≥ (2 * s.multiplicity + 1)^2 * s.degree * s.rows ∧
  s.rows^2 * (2 * s.multiplicity + 1)^3 ≤ 3 * s.degree * (s.mcaBound - 1)

instance (s : Stage) : Decidable s.dktPremises := by
  unfold Stage.dktPremises
  infer_instance

/-- The first and last thresholds bound every threshold in the stage. -/
theorem agreementRange (s : Stage) {i : Nat} (hi : i ≤ s.folds) :
    s.agreement ≤ s.agreementAt i ∧ s.agreementAt i ≤ s.agreementAt s.folds := by
  unfold Stage.agreementAt
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right s.raise hi) _⟩

/-- Agreement with a pair after allowing the fold's loss still reaches the
    stage's initial threshold. The pair-list premise is at that threshold. -/
theorem inputAgreement (s : Stage) (i : Nat) :
    s.agreementAt (i + 1) - s.raise = s.agreementAt i := by
  simp only [Stage.agreementAt, Nat.add_mul]
  omega

theorem lineCapOfFold (s : Stage) (i present : Nat) (h : present ≤ s.rows) :
    lineCapAt present (s.agreementAt i) s.raise ≤ s.lineCap := by
  have ha : s.agreement ≤ s.agreementAt i := Nat.le_add_right _ _
  have hbad : present - s.agreementAt i ≤ s.rows - s.agreement := by omega
  unfold Stage.lineCap lineCapAt
  apply Nat.max_le.mpr
  exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left
    (Nat.div_le_div_right (Nat.add_le_add_right hbad _)) 1) (Nat.le_max_right _ _)⟩

/-- Every masked table with enough defined rows has no worse DKT geometry
    when the Reed–Solomon code is restricted to its defined positions. -/
theorem restrictDktGeometry (s : Stage) (present : Nat) (h : s.dktPremises)
    (i : Nat) (hlo : s.agreementAt i ≤ present) (hhi : present ≤ s.rows) :
    1 ≤ s.degree ∧ s.degree + 2 ≤ present ∧
    (2 * s.multiplicity * s.agreementAt i)^2 ≥
      (2 * s.multiplicity + 1)^2 * s.degree * present ∧
    present^2 * (2 * s.multiplicity + 1)^3 ≤ 3 * s.degree * (s.mcaBound - 1) := by
  obtain ⟨hd, hag, _, _, hgap, hcount⟩ := h
  have ha : s.agreement ≤ s.agreementAt i := Nat.le_add_right _ _
  exact ⟨hd, Nat.le_trans hag (Nat.le_trans ha hlo),
    Nat.le_trans (Nat.mul_le_mul_left _ hhi)
      (Nat.le_trans hgap (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) 2)),
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hhi 2)) hcount⟩

/-- In rows, the relaxed input radius is below the minimum-distance bound.
    This is the distance premise of BEEP Theorem 3.4(2). -/
theorem relaxedRadiusBelowDistance (s : Stage) (h : s.dktPremises) (i present : Nat)
    (enough : s.agreementAt (i + 1) ≤ present) :
    present - s.agreementAt (i + 1) + s.raise < present - s.degree := by
  have ha : s.agreement ≤ s.agreementAt i := Nat.le_add_right _ _
  have shift : s.agreementAt (i + 1) = s.agreementAt i + s.raise := by
    simp only [Stage.agreementAt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hd := h.2.1
  omega

def Stage.johnsonSecant (s : Stage) : Nat := ((s.listBound + 1) * s.agreement) / s.rows

def Stage.listValid (s : Stage) : Prop :=
  let k := s.johnsonSecant
  s.rows * (k * (k + 1)) + Fold15.twicePairs (s.listBound + 1) * s.degree <
    (2 * k) * ((s.listBound + 1) * s.agreement)

instance (s : Stage) : Decidable s.listValid := by
  unfold Stage.listValid
  infer_instance

/-- The existing finite Johnson argument applies to scalar or paired
    codewords, with hits on the defined rows of a partial commitment.
    For a pair of distinct candidates the overlap bound comes from any
    lane in which the candidates differ. -/
theorem listCap {C Row : Type} (s : Stage) (valid : s.listValid)
    (candidates : List C) (rows : List Row) (size : rows.length = s.rows)
    (hit : C → Row → Bool) (distinct : candidates.Nodup)
    (near : ∀ c ∈ candidates,
      s.agreement ≤ Adaptive.sumN rows (fun r => Adaptive.bit (hit c r)))
    (overlap : ∀ c ∈ candidates, ∀ d ∈ candidates, c ≠ d →
      Adaptive.sumN rows (fun r => Adaptive.bit (hit c r && hit d r)) ≤ s.degree) :
    candidates.length ≤ s.listBound :=
  Fold15List2.johnsonP s.rows s.agreement s.degree s.listBound (2 * s.johnsonSecant)
    (s.johnsonSecant * (s.johnsonSecant + 1)) (Fold15List2.secantAt s.johnsonSecant)
    valid candidates rows size hit distinct near overlap

structure Fold where
  stage : Stage
  halfLog : Nat
  samples : Nat
  deriving Repr

/-- The numerator of BEEP Theorem 3.4(2), with the zero-evader bound
    represented by a ratio of counts. -/
def Fold.deepNumerator (f : Fold) : Nat :=
  (f.stage.mcaBound * f.stage.listBound)^3 * (2 ^ f.halfLog)^f.samples

def Fold.deepDenominator (f : Fold) : Nat := f.stage.tripleDenominator * fieldSize^f.samples

def Fold.valid (f : Fold) : Prop :=
  f.stage.dktPremises ∧ f.stage.lineCap < f.stage.tripleCutoff ∧
  f.stage.foldBudget ≤ 2 ^ f.stage.foldWork ∧
  0 < f.deepDenominator ∧ fieldSize * f.deepNumerator ≤ f.deepDenominator

instance (f : Fold) : Decidable f.valid := by
  unfold Fold.valid
  infer_instance

theorem scaleBound {num den bad total budget : Nat} (hden : 0 < den)
    (h : den * bad ≤ num * total) (hbudget : fieldSize * num ≤ budget * den) :
    fieldSize * bad ≤ budget * total := by
  apply Nat.le_of_mul_le_mul_left _ hden
  calc
    den * (fieldSize * bad) = fieldSize * (den * bad) := by ac_rfl
    _ ≤ fieldSize * (num * total) := Nat.mul_le_mul_left _ h
    _ = (fieldSize * num) * total := by ac_rfl
    _ ≤ (budget * den) * total := Nat.mul_le_mul_right _ hbudget
    _ = den * (budget * total) := by ac_rfl

/-- Apply BEEP Theorem 3.4(2) to the DEEP error for a fixed transcript
    prefix. Its count must cover the maximum over the prover's responses. -/
theorem deepError (f : Fold) (h : f.valid) {bad total : Nat}
    (paper : f.deepDenominator * bad ≤ f.deepNumerator * total) :
    fieldSize * bad ≤ total := by
  have hbudget : fieldSize * f.deepNumerator ≤ 1 * f.deepDenominator := by
    simpa using h.2.2.2.2
  simpa using scaleBound h.2.2.2.1 paper hbudget

/-- A DEEP draw is exceptional if some eligible response reaches the
    pretender cutoff. `count` counts distinct challenges for that response. -/
def exceptional {Seed Reply : Type} (f : Fold) (replies : List Reply)
    (count : Seed → Reply → Nat) (seed : Seed) : Bool :=
  let threshold := f.stage.tripleCutoff + 2 * f.stage.listBound
  replies.any fun reply => decide (threshold ≤ count seed reply)

theorem countAfterGoodDraw {Seed Reply : Type} (f : Fold) (h : f.valid)
    (replies : List Reply) (count : Seed → Reply → Nat) {seed : Seed} {reply : Reply}
    (good : exceptional f replies count seed = false) (eligible : reply ∈ replies) :
    count seed reply ≤ f.stage.foldBudget := by
  have lt : count seed reply < f.stage.tripleCutoff + 2 * f.stage.listBound := by
    apply Nat.lt_of_not_ge
    intro ge
    exact List.any_eq_false.mp good reply eligible (decide_eq_true ge)
  have cut := h.2.1
  unfold Stage.foldBudget
  omega

/-- From a good DEEP draw, the fold reduction may use at most
    `tripleCutoff - 1 + 2 * listBound` exceptional challenges. -/
theorem foldError (f : Fold) (h : f.valid) {bad total : Nat}
    (afterDeep : fieldSize * bad ≤ f.stage.foldBudget * total) :
    fieldSize * bad ≤ 2 ^ f.stage.foldWork * total :=
  Nat.le_trans afterDeep (Nat.mul_le_mul_right _ h.2.2.1)

theorem fallingPositive {n k : Nat} (h : k ≤ n) : 0 < fall n k := by
  induction k with
  | zero => simp [fall]
  | succ k ih => exact Nat.mul_pos (ih (by omega)) (by omega)

def Stage.finalAgreement (s : Stage) : Nat := s.agreementAt s.folds

def Stage.queryValid (s : Stage) : Prop :=
  0 < s.queries ∧ s.queries ≤ s.rows ∧
  fieldSize * 2 * fall s.finalAgreement s.queries ≤
    2 ^ s.queryWork * fall s.rows s.queries ∧
  2 ^ s.queryWork * fall s.rows (s.queries - 1) <
    fieldSize * 2 * fall s.agreement (s.queries - 1)

instance (s : Stage) : Decidable s.queryValid := by
  unfold Stage.queryValid
  infer_instance

/-- Distinct-row sampling is certified at the last fold's raised threshold. -/
theorem queryError (s : Stage) (h : s.queryValid) {bad total : Nat}
    (rows : fall s.rows s.queries * bad ≤ fall s.finalAgreement s.queries * total) :
    fieldSize * bad ≤ 2 ^ s.queryWork * total :=
  scaleBound (fallingPositive h.2.1) rows (Nat.le_trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))
    h.2.2.1)

theorem workError {bits passes bad total : Nat}
    (hwork : 2 ^ bits * passes ≤ total) (hbad : fieldSize * bad ≤ 2 ^ bits * total) :
    fieldSize * (passes * bad) ≤ total * total := by
  calc
    fieldSize * (passes * bad) = passes * (fieldSize * bad) := by ac_rfl
    _ ≤ passes * (2 ^ bits * total) := Nat.mul_le_mul_left _ hbad
    _ = (2 ^ bits * passes) * total := by ac_rfl
    _ ≤ total * total := Nat.mul_le_mul_right _ hwork

inductive PointBudget (passes bad total : Nat) : Bool → Prop where
  | deep (f : Fold) (valid : f.valid)
      (paper : f.deepDenominator * bad ≤ f.deepNumerator * total) :
      PointBudget passes bad total false
  | fold (f : Fold) (valid : f.valid) (work : 2 ^ f.stage.foldWork * passes ≤ total)
      (afterDeep : fieldSize * bad ≤ f.stage.foldBudget * total) :
      PointBudget passes bad total true
  | batch (s : Stage) (listFits : s.listBound ≤ 2 ^ s.batchWork)
      (work : 2 ^ s.batchWork * passes ≤ total)
      (listError : fieldSize * bad ≤ s.listBound * total) :
      PointBudget passes bad total true
  | query (s : Stage) (valid : s.queryValid)
      (work : 2 ^ s.queryWork * passes ≤ total)
      (rows : fall s.rows s.queries * bad ≤ fall s.finalAgreement s.queries * total) :
      PointBudget passes bad total true
  | inheritedPlain (h : fieldSize * bad ≤ total) : PointBudget passes bad total false
  | inheritedGated (h : fieldSize * (passes * bad) ≤ total * total) :
      PointBudget passes bad total true

theorem PointBudget.bound {passes bad total : Nat} {gated : Bool}
    (h : PointBudget passes bad total gated) :
    if gated then fieldSize * (passes * bad) ≤ total * total else fieldSize * bad ≤ total := by
  cases h with
  | deep f valid paper => exact deepError f valid paper
  | fold f valid work afterDeep => exact workError work (foldError f valid afterDeep)
  | batch s listFits work listError =>
    exact workError work (Nat.le_trans listError (Nat.mul_le_mul_right _ listFits))
  | query s valid work rows => exact workError work (queryError s valid rows)
  | inheritedPlain h => exact h
  | inheritedGated h => exact h

open OracleRounds OracleSides in
/-- Compose the revised round budgets with the existing split-oracle model.
    The opening refinement must establish that an accepting false claim
    has an error at some queried point. -/
theorem openingOracleBound {P A : Type} [DecidableEq P] (ans : List A) (gated : P → Bool)
    (pass err : P → A → Bool)
    (points : ∀ p, PointBudget (ans.filter (pass p)).length (ans.filter (err p)).length
      ans.length (gated p))
    (strategy : Strat (P × Bool) A) (T : Nat) (within : Within strategy T) (n : Nat) :
    fieldSize * ((seqs ans n).filter
      (fun tape => errL gated pass err (run strategy [] tape))).length ≤
      T * (seqs ans n).length := by
  simpa using sidesMax ans gated pass err fieldSize (fun _ => 1) 1
    (fun _ => Nat.le_refl _)
    (fun p h => by simpa [h] using (points p).bound)
    (fun p h => by simpa [h] using (points p).bound)
    strategy T within n

#print axioms deepError
#print axioms listCap
#print axioms openingOracleBound

end Dkt26Fold
