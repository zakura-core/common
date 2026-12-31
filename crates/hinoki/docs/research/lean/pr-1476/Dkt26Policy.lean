import Dkt26Fold

namespace Dkt26Policy
open Dkt26Fold

structure Export where
  profile : String
  level : Nat
  occupiedWords : Nat
  finalAgreement : Nat
  stage : Stage
  deep : List (Nat × Nat)

/-- Captured at PR #1476 head b69dd495c, folds in transcript order. -/
def schedules : List Export := [
  { profile := "authorization", level := 0, occupiedWords := 3700,
    finalAgreement := 1866,
    stage := ⟨8192, 423, 1866, 0, 4, 706,
      208, 3834656175040, 13, 10, 54, 13⟩,
    deep := [(12, 3), (11, 3), (10, 3), (9, 3)] },
  { profile := "authorization", level := 1, occupiedWords := 3700,
    finalAgreement := 676,
    stage := ⟨8192, 52, 667, 3, 3, 266,
      23, 44663099919, 12, 9, 32, 13⟩,
    deep := [(8, 2), (7, 2), (6, 2)] },
  { profile := "recovery_fixture", level := 0, occupiedWords := 29076,
    finalAgreement := 16396,
    stage := ⟨131072, 2015, 16264, 33, 4, 4581,
      649, 6229468593018210, 14, 13, 37, 18⟩,
    deep := [(14, 3), (13, 3), (12, 3), (11, 3)] },
  { profile := "recovery_fixture", level := 1, occupiedWords := 29076,
    finalAgreement := 4209,
    stage := ⟨65536, 251, 4128, 27, 3, 430,
      29, 1171442348322, 13, 9, 28, 18⟩,
    deep := [(10, 3), (9, 2), (8, 2)] },
  { profile := "payment_2x2", level := 0, occupiedWords := 60599,
    finalAgreement := 32781,
    stage := ⟨262144, 3983, 32333, 112, 4, 5702,
      802, 23777894346343738, 14, 13, 37, 18⟩,
    deep := [(15, 3), (14, 3), (13, 3), (12, 3)] },
  { profile := "payment_2x2", level := 1, occupiedWords := 60599,
    finalAgreement := 4208,
    stage := ⟨65536, 248, 4104, 26, 4, 428,
      28, 1069083169959, 13, 9, 28, 18⟩,
    deep := [(11, 3), (10, 3), (9, 2), (8, 2)] },
  { profile := "payment_5x5", level := 0, occupiedWords := 97792,
    finalAgreement := 58207,
    stage := ⟨524288, 6303, 57523, 171, 4, 6233,
      768, 52782854827416203, 14, 13, 35, 18⟩,
    deep := [(16, 3), (15, 3), (14, 3), (13, 3)] },
  { profile := "payment_5x5", level := 1, occupiedWords := 97792,
    finalAgreement := 7595,
    stage := ⟨131072, 393, 7315, 70, 4, 454,
      27, 2424343287099, 12, 9, 27, 18⟩,
    deep := [(12, 3), (11, 3), (10, 3), (9, 3)] },
  { profile := "payment_5x5_fixture", level := 0, occupiedWords := 98975,
    finalAgreement := 58206,
    stage := ⟨524288, 6383, 57886, 80, 4, 6340,
      787, 56083538955711109, 15, 13, 35, 18⟩,
    deep := [(16, 3), (15, 3), (14, 3), (13, 3)] },
  { profile := "payment_5x5_fixture", level := 1, occupiedWords := 98975,
    finalAgreement := 7596,
    stage := ⟨131072, 398, 7360, 59, 4, 455,
      27, 2393886713141, 12, 9, 27, 18⟩,
    deep := [(12, 3), (11, 3), (10, 3), (9, 3)] }
]

def Export.valid (e : Export) : Bool :=
  decide (e.finalAgreement = e.stage.finalAgreement ∧ e.stage.listValid ∧ e.stage.queryValid ∧
    e.stage.listBound ≤ 2 ^ e.stage.batchWork ∧ e.deep.length = e.stage.folds) &&
  e.deep.all (fun r => decide (Fold.valid ⟨e.stage, r.1, r.2⟩))

theorem checked : schedules.all Export.valid = true := by decide

theorem policyCertificates (e : Export) (mem : e ∈ schedules) :
    e.finalAgreement = e.stage.finalAgreement ∧ e.stage.listValid ∧ e.stage.queryValid ∧
    e.stage.listBound ≤ 2 ^ e.stage.batchWork ∧ e.deep.length = e.stage.folds ∧
    ∀ r ∈ e.deep, Fold.valid ⟨e.stage, r.1, r.2⟩ := by
  have h := List.all_eq_true.mp checked e mem
  simpa [Export.valid, Bool.and_eq_true, List.all_eq_true, and_assoc] using h

def Export.pairwiseJohnson (e : Export) : Bool :=
  let s := e.stage
  let denominator := s.agreement * s.agreement - s.rows * s.degree
  decide (s.rows * s.degree < s.agreement * s.agreement ∧
    s.rows * (s.agreement - s.degree) / denominator ≤ s.listBound)

theorem pairwiseChecked : schedules.all Export.pairwiseJohnson = true := by decide

#print axioms checked
#print axioms policyCertificates
#print axioms pairwiseChecked

end Dkt26Policy
