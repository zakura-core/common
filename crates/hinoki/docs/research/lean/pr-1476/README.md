# Formal verification of the BEEP payment profile in PR #1476

This branch targets [PR head b69dd495c](https://github.com/zakura-core/common/commit/b69dd495c62764f3344cbe6b618f2a4d816f6c60)
and builds on the 5×5 proof from #1465. The 5×5 payment profile uses
three DEEP samples in each of eight folds and charges 14 / 12 fold
work bits. The description of #1476 gives 14 / 11. The table comes from
the Rust policy exporter at the pinned PR head.

| Rust geometry | Fold work by level | DEEP samples by level | Queries by level |
| --- | --- | --- | --- |
| 2×2 payment | 14 / 13 | 3, 3, 3, 3 / 3, 3, 2, 2 | 37 / 28 |
| 5×5 payment | 14 / 12 | 3, 3, 3, 3 / 3, 3, 3, 3 | 35 / 27 |
| 5×5 proof fixture | 15 / 12 | 3, 3, 3, 3 / 3, 3, 3, 3 | 35 / 27 |

## Checked theorems

- `Dkt26Policy.lean` checks the exported work, DEEP, list and query
  budgets for 38 folds over ten stages. It checks both payment keys,
  the 5×5 fixture and the tested authorization and recovery geometries.
  `Dkt26Fold.lean` proves the distance and DKT inequalities remain valid
  when the code is restricted to the rows fixed under a root.
- `DKT26.lean` instantiates ArkLib's exact correlated-agreement theorem
  using the PR's two integer inequalities. It transfers the scalar
  exceptional-set bound to interleaved rows by packing lanes into an
  extension field. The set covers every candidate at the same prefix.
- `BEEP34.lean` applies the published BEEP Theorem 3.4(2) and derives
  the integer DEEP bound. It counts the maximum over eligible replies
  for one DEEP draw. `BEEPCode.lean` supplies the exact correlated
  agreement, distance and single and paired Johnson list bounds for the
  punctured code. It gives the independent-probe zero-evader count for a
  nonzero evaluation polynomial of bounded degree.
- `Dkt26Trace.lean` proves the four-fold invariant at each level. It
  covers initial binding and batching, the switch using two pins and
  distinct rows, and the final polynomial and row checks. A false
  opening that satisfies this model reaches one of the modeled error
  events. `Dkt26Sound.lean` composes pointwise counts in the split
  work/challenge oracle model and includes the digest-oracle error term.

## Model and implementation boundary

The protocol-level conclusion is conditional. The paper-side setup
requires a correspondence between its message basis and the code seen
in the model, between its zero evader and the sampled DEEP map, and
between the modeled exceptions and its all-replies event. The opening
bound also requires that every accepting Rust trace refines the modeled
opening and oracle points, with the digest bound on the same tapes.
The kernel checks the lemmas on either side of these interfaces. The
Rust tests exercise correspondence on both payment geometries and the
low-memory path. Universal Rust-to-model and cross-toolchain refinement
remain open. The policy's fallback path is outside the checked profile.

## Reproduce the checks

Run `sh check.sh` in this directory with elan and Python 3. The script
builds the original 44-module 5×5 suite on Lean 4.24 when needed. It
regenerates the policy constants from `policy-rows.txt` and checks the
adaptation. For the paper-side checks, clone the World Foundation's
[BEEP repository](https://github.com/worldfnd/BEEP), check out the pinned
revision and download its Mathlib cache.

```sh
git clone https://github.com/worldfnd/BEEP.git /tmp/hinoki-beep-paper
git -C /tmp/hinoki-beep-paper checkout dc27243db6f5f8cb98005a5f33d8821751b20467
(cd /tmp/hinoki-beep-paper/lean && lake exe cache get Mathlib)
sh check-paper.sh /tmp/hinoki-beep-paper
```

The paper build uses Lean 4.36 and the Mathlib and ArkLib revisions
recorded in BEEP's lockfile. Both scripts check that the printed axioms
are among `propext`, `Classical.choice` and `Quot.sound`.

To reproduce the Rust correspondence tests, apply the [test-only
patch](rust-model.patch) to PR head `b69dd495c62764f3344cbe6b618f2a4d816f6c60`
in a separate checkout and run the following command. The run passed all
34 tests. The `FV ` lines are the input to `export_policy.py`.

```sh
cargo test --locked --release -p zakura-hinoki --all-features --lib pcs::beep -- --nocapture --test-threads=2
```

The branch contains research files only. The optional patch adds the
test-only `pub(crate) LowMemory::enter_for_test` and the `pub(super)`
model interface copied from #1465. That interface includes `State`,
`Fold`, `Queries`, `Initial`, `Switch` and their trace fields, `Event`
and `Step` and their variants, `SWITCH_ROWS`, and `tracing`, `record`,
`step`, `tamper`, `fail` and `sample`.
