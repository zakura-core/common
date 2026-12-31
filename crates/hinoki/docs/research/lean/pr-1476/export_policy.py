#!/usr/bin/env python3
"""Generate Lean policy constants from the PR's Rust test output."""

import sys
from pathlib import Path


def multiplicity(rows, degree, agreement):
    if agreement * agreement <= degree * rows:
        raise ValueError("the DKT multiplicity requires agreement above Johnson")
    candidate = 3
    while (2 * candidate * agreement) ** 2 < (2 * candidate + 1) ** 2 * degree * rows:
        candidate += 1
    return candidate


def generate(log):
    by_stage = {}
    for line in log.splitlines():
        if not line.startswith("FV "):
            continue
        _, profile, *data = line.split()
        (level, fold, words, n, degree, agreement, end, folds, list_bound, mca,
         fold_work, batch_work, queries, half_log, samples, query_work) = map(int, data)
        raise_per_fold, remainder = divmod(end - agreement, folds)
        if remainder:
            raise ValueError(f"{profile} level {level}: agreement is not a uniform raise")
        key = (profile, level)
        fields = (
            words, n, degree, agreement, end, folds, list_bound, mca,
            fold_work, batch_work, queries, query_work, raise_per_fold,
        )
        prior, rounds = by_stage.setdefault(key, (fields, {}))
        if prior != fields or fold in rounds:
            raise ValueError(f"{profile} level {level}: inconsistent or repeated fold")
        rounds[fold] = half_log, samples

    if not by_stage:
        raise ValueError("the Rust log contains no FV rows")

    for (profile, level), (fields, rounds) in by_stage.items():
        (words, n, degree, agreement, end, folds, list_bound, mca, fold_work,
         batch_work, queries, query_work, raise_per_fold) = fields
        if sorted(rounds) != list(range(folds)):
            raise ValueError(f"{profile} level {level}: missing fold")
        m = multiplicity(n, degree, agreement)
        sample_schedule = ", ".join(f"({rounds[i][0]}, {rounds[i][1]})" for i in range(folds))
        yield f"""  {{ profile := "{profile}", level := {level}, occupiedWords := {words},
    finalAgreement := {end},
    stage := ⟨{n}, {degree}, {agreement}, {raise_per_fold}, {folds}, {list_bound},
      {m}, {mca}, {fold_work}, {batch_work}, {queries}, {query_work}⟩,
    deep := [{sample_schedule}] }}"""


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 export_policy.py RUST-TEST-LOG")
    log = Path(sys.argv[1]).read_text()
    print("import Dkt26Fold\n")
    print("namespace Dkt26Policy")
    print("open Dkt26Fold\n")
    print("structure Export where")
    print("  profile : String")
    print("  level : Nat")
    print("  occupiedWords : Nat")
    print("  finalAgreement : Nat")
    print("  stage : Stage")
    print("  deep : List (Nat × Nat)\n")
    print("/-- Captured at PR #1476 head b69dd495c, folds in transcript order. -/")
    print("def schedules : List Export := [")
    print(",\n".join(generate(log)))
    print("]\n")
    print("""def Export.valid (e : Export) : Bool :=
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

end Dkt26Policy""")


if __name__ == "__main__":
    main()
