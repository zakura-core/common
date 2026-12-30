# Lean proofs for the raised-agreement BEEP fold

These files back the 15-bit first-level fold work of
[issue #1433](https://github.com/zakura-core/common/issues/1433). Each is
standalone Lean 4.24.0 with `Std` only, checked with warnings as errors, and
uses no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.

```sh
./check.sh          # the fixture and the 5×5 payment key (lane degree 6304)
./check.sh 6288     # another lane degree of the same geometry
```

| File | What it proves |
| --- | --- |
| `Fold15.lean` | One first-level fold at the issue's fixture (lane degree 6,384, agreement 57,886, list 6,340): at most 7,175 challenges succeed against an agreement raised by 64 rows when the input has no witness, six DEEP samples separate the lists outside a set of mass 2^-250, the seven-weight batch, and one fresh work check. |
| `Fold15Key.lean` | The same development at the 5×5 payment key's size (lane degree 6,304, agreement 57,523, list 6,233, at most 7,181 challenges). Generated; do not edit. |
| `gen_fold15.py` | Emits `Fold15.lean` for a geometry, deriving each constant as `Policy::security` does. At the fixture's parameters its output is `Fold15.lean` byte for byte, and it refuses a size whose statements would need a different proof. |
| `Fold15Erasures.lean` | The fold bound when the commitment fixes only some rows: agreement is counted on defined rows, and the candidate lists and the exceptional DEEP set are functions of the partial word alone, so they are fixed before the DEEP points for every challenge at once. |
| `Fold15Rounds.lean` | One fold as three verifier messages (DEEP points, work-gated challenge, work-gated batch weights), with a state after each, a bound for each transition, their sum as one inequality (`foldRoundsSum`: at most `2^-250 + 1/q + 1/q` of the tapes), and the link from the state after a fold's weights to the state before the next fold (`nextDoomed`). |

`Fold15Erasures.lean` and `Fold15Rounds.lean` import `Fold15` and name its
bound on the successful challenges as the literal 7175. `check.sh` checks
them against both sizes, with that literal replaced for the key.

## What is assumed, not proved

- **The hash.** `Fold15Erasures.Extracts` is a `def`, not an axiom: every
  opening the verifier accepts is of a row that was defined when the root
  was fixed, and carries its values. It fails only on a collision or a
  preimage, whose probability these files do not bound.
- **Fresh tapes.** A work word and its challenge are independent uniform
  coordinates of one tape, and the prover's messages within a fold depend on
  the DEEP block only. That the transcript hash gives such tapes under
  adaptive queries is not shown.
- **The Rust.** That the field, normalizers, zero padding, row order and
  encoders implement the modeled maps. `nextDoomed` pairs coefficient `2p`
  with `2p + 1` and lane `2l` with `2l + 1`, which is how `bind_low` halves
  a table of adjacent words; that correspondence is read, not proved.

## What is outside

- Chaining the four folds over adaptive histories (`trials` and `chain`
  exist and are not instantiated).
- The switch to the second tree and the first-tree query check at the
  agreement after the last fold.
- Any size but the two above. The 2×2 payment key (2^18 rows, lane degree
  3,984) is refused by the generator: its last fold draws five DEEP samples
  where these files argue six, and its list bound needs a secant where
  `tangent` uses a tangent at an integer.
- The second level.

In `Fold15Rounds.lean` the fold gate uses only the count of successful
challenges; the `2 L` allowance that the work bits also cover is not needed
by that argument.
