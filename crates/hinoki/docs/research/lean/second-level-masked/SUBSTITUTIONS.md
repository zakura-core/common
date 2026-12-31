# Sizes of the masked second level's files

Nothing here is edited by `sed`. `gen_j1.py --lane-degree D2 --out DIR`
writes every file for a second-level lane degree `D2` (399 for the
fixture, 394 for the 5×5 payment key; the first level's is `16 * D2`).
It imports `port()` and `params()` from `../second-level/gen_l2.py` and reads the
first level's sources from `..`, so it must sit beside `l2/` under the
directory that holds `Fold15Erasures.lean`, `Fold15Masked.lean`,
`Fold15MaskedOracle.lean` and `Fold15Switch.lean`.

| File | Source | What the generator changes |
| --- | --- | --- |
| `L2Fold15Erasures.lean` | `Fold15Erasures.lean` | `q^6` → `q^5` (the mass of the DEEP exception), then `port()` of `gen_l2.py`: namespaces with a `2`, five samples and six equations, `2^250` → `2^149`, 7175 → `n − a + 1`, 6384 → `D2`, `*64` → `*0`, the gates and depths. |
| `L2Fold15Masked.lean` | `Fold15Masked.lean` | Its `import Fold15Switch` and its `section MaskedSwitch` (the first level's switch) are removed; then as above. The sections on the first level's initial batch are carried along unused. |
| `L2Fold15MaskedOracle.lean` | `Fold15MaskedOracle.lean` | As above. |
| `L2MaskedFinal.lean` | `erasedLink` of `Fold15Switch.lean`, `mFarOfDoomed3` and `mLink` of `Fold15Masked.lean`, and `L2MaskedFinal.tail` | `port()`, with `Fold15Switch.ev` and `Fold15Switch.erasedLink` read from `L2Final` and this file. |
| `L2MaskedOpening.lean`, `L2MaskedBridge.lean`, `L2MaskedSound.lean` | the `.in` files | the literal 399 → `D2` and 6384 → `16 D2`. `L2MaskedSound.in` also names the first level's depths (13, 15, 14, 13) and the gates of both levels, which do not change with the size. |

`L2MaskedBridge` and `L2MaskedSound` import the first level's
`Fold15Sound`, `L2Bridge` and `L2Sound`, so they must be checked against
modules of the matching size. `../check.sh` builds everything for a size in `build/<degree>/`.

`L2MaskedOpening.in` was derived once from `../second-level/L2Opening.in` (the error
predicate, its bound, the fold step, the chain and the last point, with
the states of `L2Fold15Masked` and the hypothesis `extracts`) and is
maintained by hand from there.
