# Scripts, models and logs for the two-tier target

Exact GF(2^128) models, exhaustive checks and probability scripts behind the notes on the two-tier
target (bad event at most 2^-100; every unopened row that is not class S keeps `d_x >= 2`) for the
Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))` and for pad regions of 2,048, 2,560,
3,072 and 4,096 words. All of it is written from the Rust source; none of it runs the crate's code, and
no model here was compared with the executing prover. Notes:
[`../../../notes/target100.md`](../../../notes/target100.md) (consolidated statement, verdict and gaps;
the corrected version where the notes differ) and `t100-mask.md`, `t100-gp.md`, `t100-dead.md`,
`t100-lvl0.md`, `t100-indep.md`, `t100-review.md` in the same directory.

Result in one line: the target is not met. The bad event has probability at least 2^-65.70 at every pad
size and is proved to be at most 2^-51.04 (reviewed) or 2^-59.88 (second reader only).

| directory | note | content |
| --- | --- | --- |
| `mask/` | `t100-mask.md` | larger pad regions: `policy_m.py` (layouts), `mbm.py`, `mbexact.py`, `mbsplit.py` (matching union bound with the pad count as a parameter, exact leading terms, the unmixed-reserve variant), `mcm.c`, `mc.sh`, `mccheck.py` (Monte Carlo of the mixer), `rkm.c`, `rkb.c` (full rank model with the pad count as a parameter) and their batch scripts and logs, `bounds.py` (compositions) |
| `gp/` | `t100-gp.md` | `exh_g3.py`: the checker of EXH-G3 that was written and never run. The statement it was meant to check is false (see `review/exh_w_g3.log`, `consolidate/g3full.log`); kept for the record |
| `dead/` | `t100-dead.md` | adaptive reserve: `rsx.c` (ranks for the exchange lemma), `exh_shell.py` (EXH-M), `lemY.py` (Lemma Y cases), `mbx.py` (matching tail of the adaptive reserve), `compose.py`, `gf.py` |
| `lvl0/` | `t100-lvl0.md` | level-0 tree: `lemmaP.py` (exhaustive check of the corank lemma over small fields), `rkx.c`, `rk_orig.c` and `bat*.sh` (model runs of the level-0 objects), `mbp.py` (matching tails for four pad sizes), `lvl0numbers.py` |
| `indep/` | `t100-indep.md` | `transcript_model.py` (the transcript schedule, checked against the crate's two pinned vectors), `indep_numbers.py` (exact numbers of the two-tier theorem), `e2_lower.py` (lower bound for the bad event), `Scratch.lean` and `lean_scratch.log` (five `d = 2` numerals compiled against the Lean library; the file is not part of the Lean development) |
| `review/` | `t100-review.md` | the reviewer's recomputations with separate field and basis code: `rgf.py`, `rv.c` (Theta expansions, minors, X2), `exh_low.py` (low-region structure), `exh_w_g3.py` (EXH-W and the corrected EXH-G3), `mymatch.py` (matching tails), `rvnumbers.py` (position laws in exact rationals, Theorems GP7 and GP6', compositions) |
| `consolidate/` | `target100.md` | `g3full.c`, `g3full.log`: the corrected EXH-G3 by direct determinants over all 346,258,550 triples of class vectors, with a further field implementation (exactly 4 dependent triples); `target100.py`, `target100.log`: every positional probability in exact integers, the bounds of Theorems GP7 (2^-51.044) and GP6' (2^-59.921), the composed totals for the four pad sizes for `d >= 2` and for class B, the averaged coefficient of Corollary G |

Source and logs only; binaries, `__pycache__` and empty output files are not kept, and no file exceeds
1 MB. Build lines are at the head of each C file (`gcc -O3 -march=native`, some with `-fopenmp`; PCLMUL is
needed). `mask/driver.done` and `review/rvnumbers.log.tail` are run artefacts kept as they were.

Nothing was re-run from this directory: the logs are those of the session runs. The notes name files by
their original scratch paths (`/tmp/claude-0/s/819529963963/scratchpad/t100/...`); the layout below that
path is the layout here. Some scripts contain those absolute paths, or expect a compiled model next to
them, and need editing before a re-run. The matching tails (`mbm.py`, `mbp.py`, `mymatch.py`, `mbx.py`) are
sums in log-domain floating point, not exact certificates. Not re-run by the reviewer or in consolidation:
the rank models (`rkm.c`, `rkb.c`, `rkx.c`), `dead/lemY.py`, the Monte Carlo files, the Lean scratch build.
