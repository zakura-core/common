# Lean proofs for the raised-agreement BEEP fold

These files back the 15-bit first-level fold work of
[issue #1433](https://github.com/zakura-core/common/issues/1433). Each is
standalone Lean 4.24.0 with `Std` only, checked with warnings as errors, and
uses no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.

```sh
./check.sh          # everything: the fixture, the 5×5 key, both levels, the joins, the 2×2 folds (about 7 minutes)
./check.sh 6304     # one size
```

A third lane degree needs a certificate for its second level's list
(`Fold15List2.fixture2` and `key2` are the two there are) before the files
from `Fold15Sound` on will check; the first-level files up to
`Fold15Opening` regenerate for any lane degree the generator accepts.

| File | What it proves |
| --- | --- |
| `Fold15.lean` | One first-level fold at the issue's fixture (lane degree 6,384, agreement 57,886, list 6,340): at most 7,175 challenges succeed against an agreement raised by 64 rows when the input has no witness, six DEEP samples separate the lists outside a set of mass 2^-250, the seven-weight batch, and one fresh work check. |
| `Fold15Key.lean` | The same development at the 5×5 payment key's size (lane degree 6,304, agreement 57,523, list 6,233, at most 7,181 challenges). Generated; do not edit. |
| `gen_fold15.py` | Emits `Fold15.lean` for a geometry, deriving each constant as `Policy::security` does. At the fixture's parameters its output is `Fold15.lean` byte for byte, and it refuses a size whose statements would need a different proof. |
| `Fold15Erasures.lean` | The fold bound when the commitment fixes only some rows: agreement is counted on defined rows, and the candidate lists and the exceptional DEEP set are functions of the partial word alone, so they are fixed before the DEEP points for every challenge at once. |
| `Fold15Rounds.lean` | One fold as three verifier messages (DEEP points, work-gated challenge, work-gated batch weights), with a state after each, a bound for each transition, their sum as one inequality (`foldRoundsSum`: at most `2^-250 + 1/q + 1/q` of the tapes), and the link from the state after a fold's weights to the state before the next fold (`nextDoomed`). |
| `Fold15Chain.lean` | The first level as one statement: the batch of the statement with its two binding claims before the first fold, then the four folds, with a prover whose messages depend on everything before them. A doomed opening survives on at most `1/q + 4 (2^-250 + 2/q)` of the tapes (`openingLevel`). Also `foldGate13`: in this model 13 bits cover a fold, because the `2 L` allowance is not needed. |
| `Fold15Switch.lean` | The switch to the second tree after the last fold: two pin points make the second level's candidate unique, 35 distinct query rows catch a candidate below the raised agreement, and the batch weights catch one that fails an equation. The second level starts doomed except on `2^-206 + 2^-129 + 1/q` of the tapes (`switchAfterLastFold`). No union over the second level's list is paid on the query term. |
| `OracleRounds.lean` | Independent of the rest (`Std` only). An adversary that asks a lazily sampled oracle adaptively, as a decision tree: the tapes on which some asked point gets an error are bounded by the sum of the error fractions of the points first asked (`oracleCost`), by `T` times the largest (`oracleMax`), and for work-gated attempts whose work word and challenge may be asked in either order (`sidedMax`). |
| `Fold15Oracle.lean` | `OracleRounds` applied to a first-level fold: each of its three messages is an oracle point with the fraction `Fold15Rounds` proves, so an adversary with `T` asks wins a doomed fold on at most `T / q` of the tapes (`foldOracleSound`), and the same for any histories of the four folds under one `T` (`levelOracleMax`). |
| `Fold15List2.lean` | Johnson's bound with its constants as variables, by a tangent or a secant (`johnsonP`; the first level's bound is an instance). The second level's list has at most 455 members at the fixture and 454 at the key, also with agreement counted on defined rows, so the switch needs no hypothesis on the list (`switchWithList`). |
| `Fold15Init.lean` | The two binding evaluations of a commitment fix one message: two near messages with the same values are equal outside `2^-196` of the point pairs. A false claim about that message gives the doomed state the level starts from, so from a commitment and a false claim through the first level's folds the error is `2^-196 + 1/q + 4 (2^-250 + 2/q)` (`openingFromClaim`). |
| `Fold15Masked.lean` | `Fold15Rounds`, `Fold15Chain` and the switch again for a commitment that fixes only some rows: the same bounds with agreement counted on defined rows, the set of defined rows one parameter of the level, and `Extracts` used only where rows are opened (`mOpeningLevel`, `mSwitchAfterLastFold`). |
| `Fold15Opening.lean` | Every verifier message from the initial batch to the switch's batch as an oracle point. An adversary with `T` asks reaches a second level that does not start doomed on at most `T / 2^128` of the tapes (`openingSound128`), and each first-asked point is charged its own fraction (`openingCost`). |
| `Fold15MaskedOracle.lean`, `Fold15MaskedOpening.lean` | `Fold15Oracle` and `Fold15Opening` with the states of `Fold15Masked`. Generated by `gen_masked.py` from those two files; do not edit. |
| `Fold15Sound.lean` | The joined statements. `sound`: for a valid commitment and an adversary with `T` asks, the tapes on which its memo holds the commitment's binding points, a claim that is false for the message they bind, and a complete accepting chain to a second level that does not start doomed, are at most `T / 2^128` of all tapes; the second level's list is the one `Fold15List2` bounds. `soundMasked`: the same for a commitment that fixes only some rows, under `Extracts`. |
| `OracleSides.lean`, `Fold15Sided.lean` | A work word and its challenge as two oracles, each sampled when first asked, in either order or only one. `soundSided` and `soundMaskedSided`: the statements of `Fold15Sound` for such an adversary, still `T / 2^128` with `T` counting each side asked. |
| `MerkleOracle.lean`, `MerkleExtracts.lean` | The hash in the oracle model: two asked points share a digest on at most `T^2 / H` of the tapes; every opening accepted at the end is a path of the tree as the memo held it when the root was fixed, except on about `3 T^2 / H`; in a memo without such a coincidence a transcript state determines what was absorbed to reach it. `extractsOfClean` derives `Fold15Erasures.Extracts` from that. |
| `second-level/` | Generated by `gen_l2.py` from the files above and its `.in` inputs: the second level's folds (one threshold, five DEEP samples, 17 bits), its final check, the bridge from the switch, and `L2Sound.fullSound`: from a false claim to the verifier's last check, at most `T / 2^128`, thirty points a verification. See its README. |
| `second-level-masked/` | Generated by `gen_j1.py`: the second level's rounds, level and final check for a commitment that fixes only some rows, and `L2MaskedSound.fullSoundMasked`: the inequality of `fullSound` for roots that fix only some rows at both levels, under `Extracts` for each tree. |
| `joins/L2Sided.lean` | `fullSided`: `fullSound` for a work word and challenge asked apart; fifty side asks a verification. |
| `joins/OpeningHash.lean` | Challenge points and digest points in one model with one budget. `openingHash`: `Fold15Sound.soundMasked` with no `Extracts` hypothesis, the committed word read off the memo when the root was fixed; the bound is `T / 2^128` plus the hash term `T (μ + (μ+1) T) / H`, kept apart. |
| `joins/FullHash.lean`, `joins/FullSided.lean`, `joins/BeepSound.lean` | Everything at once. `beepOpeningSound`: for roots that fix only some rows at both levels and an adversary that asks work words, challenges and tree hashes as separate oracle points, `T` in all, a claim that is false for the bound message is accepted on at most `T / 2^128 + T (μ + (μ+1) T) / H` of the tapes, with no `Extracts` hypothesis: each tree's word is read off the memo at the cut where its root was fixed. `beepOpeningSound256`: at most `T / 2^127` for 256-bit digests and `T ≤ 2^126`. |
| `MerkleStable.lean`, `joins/RootPoints.lean`, `joins/RootInstances.lean` | Points named by what the transcript absorbed, not by a word. In a memo without a coincidence the tree under a named root is the same at every later moment (`extStable`), and a transcript state determines the items absorbed to reach it. `rootSound` and `chainSound`: the bound of `fullHash` when a point's word is read off the memo before it; `chainSound256` for 256-bit digests. One answer a work-gated point. |
| `Multiproof.lean`, `MultiproofOpened.lean` | The Rust's multiproof check, a level at a time with siblings in its order: an accepted multiproof gives every queried position a single path `MerkleOracle` accepts (`multiSingle`), consumes exactly `sibling_count` siblings (`acceptsCount`), and so its leaves are `Opened` (`multiOpened`). |
| `payment-2x2/` | The 2×2 payment key's first level (2^18 rows, lane degree 3,984, 14 bits with a raise of 64; six DEEP samples at three folds and five at the last): `opening2x2`, `1/q + 3 (2^-250 + 2/q) + (2^-138 + 2/q)`, and its switch at 37 queries, `switch2x2`. Level and switch are not joined, and nothing further is done at this size. |

The files that import `Fold15` name two of its constants as literals: 7175, the
bound on the successful challenges, and 6384, the lane degree. `check.sh`
checks them against both sizes, with the two literals replaced for the key.

## What is assumed, not proved

- **The hash.** `Fold15Erasures.Extracts` is a `def`, not an axiom: every
  opening the verifier accepts is of a row that was defined when the root
  was fixed, and carries its values. It fails only on a collision or a
  preimage, whose probability these files do not bound. Two transcripts
  with one digest share an oracle point; that is outside too.
- **The oracle.** Answers are uniform and each point is answered once. The
  work word and the challenge of an attempt are modeled as two independent
  oracles (the code separates them by a domain tag), and in `sidedMax` the
  two are drawn together when the attempt is first touched, which is the
  usual equivalent of sampling each lazily and is not formalized.
- **The history of a point.** That the transcript determines a fold's
  received rows, weights and target is `Extracts` and the next item.
- **The Rust.** That the field, normalizers, zero padding, row order and
  encoders implement the modeled maps. The tests in
  `crates/hinoki/src/pcs/beep/model.rs` (on the branch of PR 1465) compare
  the prover with a reference of this model, including the pairing of
  adjacent coefficients and lanes that `nextDoomed` uses. That is testing,
  not proof.
- **The binding rows and the second code.** That the Rust's binding rows
  are the sixteen-lane interleaved map of `Fold15Init`, and its second
  code the map of `Fold15List2`, is read from the code. The model tests
  cover the first level's maps, not these two.

## What is outside

- One statement with every refinement. `beepOpeningSound` has partial
  rows, split asks and the digest oracle, with points that name a word;
  `chainSound` has points named by the transcript state, with one answer a
  work-gated point. `multiOpened` is not yet used in either.
- The reading of an opening's point out of the absorbed data (`interp` in
  `RootInstances`) is a parameter: that the Rust verifier is one such
  reading is the Rust-to-model correspondence.
- A 256-bit digest gives a birthday bound: the hash term is about
  `3 T^2 / 2^256`, below `T / 2^128` only while `T` is below about 2^126.
- That BLAKE2s with its personalization tags is the oracle, independent of
  the challenge and work oracles; that a transcript step is injective and
  names its start state and any root it absorbs; that a row's place in the
  tree is its position's bits.
- The outer protocol's reductions before the opening, and the contexts
  that chain their transcripts.
- Sizes: the fixture and the 5×5 key throughout; the 2×2 key's first level
  and switch only.

`SUBSTITUTIONS.md` lists, for each file, the literals `check.sh` replaces
for a key's size and the ones it must leave.

The policy's fold work covers the successful challenges plus `2 L`, two
roots of the round polynomial for each list member. In this model those
members are already among the successful challenges, so the `2 L` is not
needed (`Fold15Chain.foldGate13`). The level theorems keep the policy's 15
bits.
