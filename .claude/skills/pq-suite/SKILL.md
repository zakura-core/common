---
name: pq-suite
description: >-
  Run, extend and triage the test suite of the PQ shielded transactions: the
  Sapling withdrawal, the Orchard and Ironwood key switch, and the 2x2 and 5x5
  payments. Use when changing that code, when asked to fuzz it or to look for
  edge cases, when the "PQ shielded nightly" workflow fails, or when a mutant
  survives.
---

# PQ shielded suite

The suite compares production with an independent model, `tests/pq-model`. When
they differ, one of them is wrong. The model is trusted only because it notices
mistakes that are made on purpose, so its strength is what must not drop. Line
coverage is not a goal: inputs can raise it without checking anything.

| Layer | Where | What it checks |
| --- | --- | --- |
| Transactions | `tests/pq-model/tests/transactions.rs` | rules, encoding, digests, fees, every combination of bundles |
| Mistakes | `tests/pq-model/tests/mutations.rs` and `histories.rs` | the comparison notices each deliberate mistake in the model |
| Histories | `tests/pq-model/tests/histories.rs` | many transactions, reorganizations and attacks on one chain |
| Statements | `whole.rs` and `tests.rs` under `crates/orchard/src/circuit/halo2/pq_shielded` | each proof accepts exactly the true claims |
| Mutants | `.cargo/mutants.toml` | a change to production is noticed by the model |
| Verifier mutants | `.cargo/mutants-verifiers.toml` | a change to the code that verifies proofs is noticed by real proofs |

## Commands

```bash
python3 scripts/pq_suite.py check                  # before every push
python3 scripts/pq_suite.py campaign --minutes 30  # new random cases
python3 scripts/pq_suite.py replay NAME=HEX        # one failure again, as it printed it
python3 scripts/pq_suite.py score --save old.json  # before a change to the generators
python3 scripts/pq_suite.py score --against old.json
python3 scripts/pq_suite.py guard                  # before every commit
```

They need Python 3.11 or later. The commands ignore inherited single-case replay
settings. Use `replay NAME=HEX` to reproduce one input. For a stacked PR, pass
`guard --base <parent-branch>` to check only the changes above its parent.

The Rust tests write JSON reports for `score` after checking every requirement.
The saved score records each comparison and event, including the fields that
distinguish two payments or switches. Regenerate old count-only baselines before
changing a generator.

`.github/workflows/pq-nightly.yml` has the long
runs, the fuzzer and the mutants. Start it with "Run workflow", and give it a seed
to repeat a night. A failure of the statements prints its own `PQ_STATEMENT_SEED`.

## Roles

Take one role for one change. `guard` refuses a change that plays two.

### Generator

Under `tests/pq-model/src/`, edit only `cases/mod.rs`, `cases/input_changes.rs`
and `history/generators/` without human review. Keep the starting state,
transaction classification, execution and coverage checks separate from
generator changes.

1. Save the score. Pick a target: a surviving mutant, or a combination that few
   cases reach.
2. Change what the generators make, then run `score --against`.
3. If anything was lost, revert the change. A gain elsewhere does not pay for it.

### Auditor

Compare `reference/` and `history/ledger.rs` with the ZIPs and the documentation of the
code. Never copy a rule from production: the model would then share its mistake.

1. For a rule that is missing, write the rule, a mistake in `mutations/` or
   `history/mutations.rs` that breaks it, and the requirement in `coverage.rs` that
   reaches it.
2. Show that the mistake is caught, and that the tests pass without it.
3. Ask a person to approve it. A missing rule is a blind spot of every layer.

Never delete or loosen a rule, a mistake or a required comparison to make a
test pass.

### Triage

1. Replay the failure from what it printed. If it does not repeat, that is the bug
   to fix first.
2. Decide who is wrong: production, the model or a generator. Cite the ZIP or the
   documentation, not the other implementation.
3. If production is wrong, write a unit test that fails beside the code at fault,
   then the smallest fix. Leave the model alone.
4. Search for the same violated rule in open pull requests before opening another.
5. Open a draft pull request with the test and the fix. This repository is public,
   so opening it discloses the bug. If someone could make or steal money with it on
   a live network, stop and ask the person you work for before you push anything.

## Surviving mutants

`scripts/pq_suite.py mutants mutants/*/outcomes.json` lists changes to production
that nobody noticed. For this and `score --mutants`, keep the downloaded
artifact directories under their original names. `scripts/pq_suite.py shards`
lists every expected report. Resolve timeouts and missing reports before
comparing scores. For each survivor, in this order:

1. If a transaction can show the difference, make the model compare it.
2. If none can, add it to `tests/pq-model/mutants-accepted.toml` with the reason.
   "Hard to test" is not a reason.
3. If the code belongs to another kind of transaction, exclude it in
   `.cargo/mutants.toml`.

The model's proofs are stand-ins, so it cannot judge code that verifies real ones.
Exclude such code in `.cargo/mutants.toml` only if `.cargo/mutants-verifiers.toml`
lists it.
