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

## Adaptive oracle accounting

The original `openingWithHash` conclusion is conditional on a digest
bound and an acceptance refinement on the protocol's tapes. With total
ask budget `T` and uniform mention cap `μ`, it gives

```text
T / 2^128 + T*(μ + (μ+1)*T) / 2^256
```

`Dkt26Memo.cleanBoundTriangular` charges a fresh draw against its preceding
history. Its numerator for the ideal digest oracle is
`T*μ + (μ+1)*binom(T,2)`. The generic composition theorem
`Dkt26Sound.openingWithHashBudget` can use this or any other certified
digest numerator on the same tapes.

`Dkt26Oracle.openingWithCounters` directly composes the digest and
protocol events on one tape of independent pairs. Its digest, work, and
challenge limits `D`, `W`, and `C` count fresh keys, including verifier
requests. Set `P = W+C`. Each digest key names at most `μ` references and
each protocol key at most `ν`. The bound is

```text
P / 2^128 + ((μ + ν*P)*D + (μ+1)*binom(D,2)) / 2^256
```

Protocol keys still add their references to the digest history. The
separate lemmas `digestBoundByTargets` and `protocolBoundByWeights` take
certified path bounds for distinct eligible targets or point-specific
side costs. The typed strategy exposes only the requested coordinate.

`Dkt26Names.extAtProtocolCut` and `wordAtProtocolCut` prove that a root
named at either protocol side has the same Merkle paths, defined rows,
and row values before that draw and at the end of a clean run.
`openingWithNamedRoots` checks `μ = 2` and `ν = 3` for the typed
interface. The digest cap covers both children of a Merkle node.
The protocol cap covers two roots and an optional transcript state.
The full prefix bytes, including sibling values, are part of the name.

`Dkt26Frames.replay` checks the byte input of the streaming transcript
under the backend's update laws. It covers the single length header
for a chunked vector and the nonce frame after successful work.
`sampleUpdate` shows where the sampling header and returned bytes enter
the state. `workInputUpdate` checks the separate work hasher's byte input.
`domainAndFramesInjective` proves that the complete input determines its
domain label, frame markers, and payloads for lengths that fit in a u64.
`digestNamesPrefix` transfers that result to the transcript digest used
to seed work when the transcript entries are in a clean joint history.
These correspond to the operations in the pinned Rust revision's
[transcript module](https://github.com/zakura-core/common/blob/e479f5f13e38dba432f45d5d596646e6bb794e4e/crates/hinoki/src/transcript/mod.rs)
and [BLAKE2Xs suite](https://github.com/zakura-core/common/blob/e479f5f13e38dba432f45d5d596646e6bb794e4e/crates/hinoki/src/suite.rs).

Applying the split bound to Rust requires a correspondence between
the typed keys and the personalized BLAKE2s inputs. This includes
finalization, XOF root and output blocks, work inputs, and raw calls
that encode an existing key. It also requires showing that the DKT
predicates and cut data are fixed for the same attempt across both
sides, and that accepted Rust openings imply the theorem's error
event on those tapes. The query limits apply to all admitted traces.

### Work and challenge attempt data

`Dkt26Attempts` models the Rust fold from the pre-work transcript
finalization through the single field draw immediately after the work
nonce. It checks the byte layout of the work input, the sampling header,
the BLAKE2Xs root parameters, and output block zero. In a clean
functional digest memo, `foldPairIdentity` proves that the two keys
identify the same attempt when difficulty is read from the policy at
the framed prefix. `typedRunFunctional` supplies the memo functionality
for typed oracle runs.
[Fold call site](https://github.com/zakura-core/common/blob/e479f5f13e38dba432f45d5d596646e6bb794e4e/crates/hinoki/src/pcs/beep/mod.rs#L1468-L1469)
· [Sampling and work inputs](https://github.com/zakura-core/common/blob/e479f5f13e38dba432f45d5d596646e6bb794e4e/crates/hinoki/src/transcript/mod.rs#L73-L100)
· [XOF parameters](https://github.com/zakura-core/common/blob/e479f5f13e38dba432f45d5d596646e6bb794e4e/crates/hinoki/src/suite.rs#L32-L102)

`Dkt26Work` checks the predicate on the decoded 64-bit work word.
Exactly `2^(64-bits)` words pass for difficulty `bits ≤ 64`, and
the fraction stays `2^(-bits)` in the product with the unused suffix.

`Dkt26Register` fixes attempt data from the memo before the first
queried side. `runRegisteredEmpty` proves equality with the original
execution after erasing labels, including cached replies and fresh
query counts. `Dkt26AttemptData.readRowsStable` proves the committed
rows are stable from that cut in a clean run. The opening theorem
`openingWithStableData` can therefore test error events on the original
memo using the committed rows as read at the end.

The fold identity uses recorded finalizations and XOF roots, and a
policy-derived difficulty. The Rust refinement still needs to route
all raw requests to the canonical inputs, decode policy and root
metadata at each fold, and handle the sequence of individual field
draws in batching and the distinct-position loop. The count of
distinct positions is a stopping condition for the loop. The oracle
budget counts every fresh draw used before that condition is reached.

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
