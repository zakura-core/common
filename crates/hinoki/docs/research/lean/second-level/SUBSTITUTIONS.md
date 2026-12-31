# Sizes of the second level's files

Nothing here is edited by `sed`. `gen_l2.py --lane-degree D2` writes every
file for a second-level lane degree `D2` (399 for the fixture, 394 for the
5×5 payment key; the first level's lane degree is `16 * D2`).

| File | Source | What the generator changes |
| --- | --- | --- |
| `L2Fold15.lean` | `Fold15.lean` | The first level's generator rules with the second level's constants (n = 2^17, a, L, 27 queries, raise 0, k = n − a + 1, 17 and 9 bits of work), then: five DEEP samples and six equations (`Fin 6`, `tuples dom 6`, `q^6`, `(2^16)^6`, `length = 6` become five; `tuples dom 7`, `q^7`, `length = 7` become six), DEEP mass `2^250`/`2^249` to `2^149`/`2^148`, `tangent` replaced by the secant through 25 and 26 (1399 → 50, 490000 → 650), `geometry5` with `lanes = 1` and depths 12, 11, 10, 9, code depth 13 → 9, one unused hypothesis renamed, and the namespaces `AgreementLoss`, `Adaptive`, `Fold15` renamed with a `2`. |
| `L2Fold15Rounds.lean`, `L2Fold15Chain.lean`, `L2Fold15Oracle.lean` | `Fold15Rounds`, `Fold15Chain`, `Fold15Oracle` | `port()`: imports and namespaces renamed; `Fin 6` → `Fin 5`, `tuples dom 6/7` → `5/6`, `q^7` → `q^6`, `2^250` → `2^149`, 7175 → k, 6384 → D2, `*64` → `*0`, gates `2^49` → `2^47` and `2^51` → `2^55`, `2^13` → `2^9`, `2^15` → `2^17`, code depth 13 → 9, the four DEEP depths, the first fold's lane count 8 → 1. `Fold15Chain`'s `section Work` (the 13-bit remark) is dropped. |
| `L2Final.lean` | `Fold15Switch` (its `Arrangements` section, `ev`, `encodedOne`, `totalLink`, `farOfDoomed3`) and `L2Final.tail` | `port()` and 35 → 27. |
| `L2Reject.lean`, `L2Opening.lean`, `L2Bridge.lean`, `L2Sound.lean` | the `.in` files | the literal 399 → D2 and 6384 → 16 D2. `L2Sound.in` also names the first level's depths (13, 15, 14, 13) and gates, which do not change with the size. |

`L2Bridge` and `L2Sound` import the first level's `Fold15Sound`, so they
must be checked against first-level modules of the matching size
(`chk.sh` builds them as `check.sh` of the research branch does: the
generated base, the dependents with 7175 and 6384 replaced).
