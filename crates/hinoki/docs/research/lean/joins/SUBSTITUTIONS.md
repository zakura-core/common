# Literals to replace for a key's size

`../check.sh` checks both files against the modules of each size, built in
`build/<degree>/`.

| File | Imports | Replace | Leave |
| --- | --- | --- | --- |
| `L2Sided.lean` | `L2Sound`, `Fold15Sided` | `6384` → the first level's lane degree (message types `Fin (2*…*6384)`), and `399` → a sixteenth of it, the second level's lane degree (message types `Fin (2*…*399)`); the two together | the gate sizes `2^49`, `2^51`, `2^46`, `2^55`, `2^47`, the depths 13, 15, 14, 13 and 12, 11, 10, 9, and `2^250`, `2^128` |
| `OpeningHash.lean` | `Fold15Sound`, `MerkleExtracts` | `6384` → the first level's lane degree (message types) | `131072` (the second tree's rows), `2^250`, `2^126`, `2^128`; the file has no `7175` and no `399` |

`399` occurs in `L2Sided.lean` only in the four second-level message
types and in the header's note. `7175` occurs in neither file.

Order: after `L2Sound`, `Fold15Sided` (which needs `OracleSides`) and
`MerkleExtracts` (which needs `MerkleOracle`) for the same size. The two
files do not import each other.
