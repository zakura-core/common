# Models and logs for the level-1 rows

Exact GF(2^128) models and exact-rational probability scripts behind the level-1 class-B bound for the
Recovery stand-in `Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, written from the Rust source. They do
not run the crate's code. Notes: [`../../../notes/level1.md`](../../../notes/level1.md) (consolidated
statement and proof), `l1-rank.md`, `l1-alt.md`, `l1-match.md`, `l1-lab.md`, `l1-review.md` in the same
directory.

| directory | note | content |
| --- | --- | --- |
| `rank/` | `l1-rank.md` | `pos.c`: positional model (F_2 kernel, shell structure of Theta, MDS minors, class triples, 2x2 minors, k_pos against n(x), measured relation counts); `krx.c`: full model on U; `prob.py`: exact probabilities |
| `alt/` | `l1-alt.md` | `pos.c`, `rk2.c`, `rk2d.c`: positional and full models; `dp.py`, `dp2.py`, `prob.py`, `matchbound.py`, `mb_fixed.py`: probabilities |
| `match/` | `l1-match.md` | `mb2.py`, `mbcheck.py`: matching union bound for the old (992 pads) and new (662 pads) reserve; `mc.c`: Monte Carlo of the mixer; `rs.c`: ranks for (a') and Theorem F'; `joint.py` |
| `lab/` | `l1-lab.md` | `l1lab.c` and earlier versions, job lists, `summ.py`, summaries; `gc/`: exhaustive general-position checks; `logs/`: one concatenated log per experiment |
| `review/` | `l1-review.md` | the reviewer's recomputations with separate field and basis code: `gf.h`, `exh.c`, `lab.c`, `kp.c`, `krv.c`, `mbr.py`, `prob_r.py` |
| `consolidate/` | `level1.md` | `l1numbers.py`: exact-rational recomputation of the final bound (2^-58.12); `basics.py`: row facts with its own field code; re-runs `mb_new_rerun.log` (`match/mb2.py`), `kp_rerun.log` (`review/kp.c`), `krv_rerun.log` (`review/krv.c`) |
| `audit/` | `level1.md` section 15 | final audit: `own.py` (own exact-rational recomputation of the bound), `third.py` (third field and basis implementation: tensor form of the rows, EXH-K, Theta_1..5, 2x2 minors of Theta_5, EXH-N); re-runs of `review/exh.c`, `review/kp.c` (seed 424242), `review/krv.c` (4 new position sets), `review/mbr.py`, `match/mb2.py`, `consolidate/l1numbers.py`; `lake_build.log` |

Source and logs only; binaries, `__pycache__` and empty output files are not kept, and no file exceeds
1 MB. Build lines are at the head of each source file (`gcc -O3 -march=native`, some with `-fopenmp`; the lab
models need AVX-512 and VPCLMULQDQ). Shared code: `rank/krx.c` and `review/krv.c` use the row builder of
`../k0/review/kr.c`, and the field and basis routines of `rank/pos.c` follow that file too; `match/rs.c`,
`alt/rk2.c` and `alt/rk2d.c` follow `../consolidate/rk2.c`; `lab/l1lab.c` takes its row builder from
`../exceptional/exc.c`. `review/gf.h` (C, written from the Rust source) and `consolidate/basics.py` (Python)
are implementations of the field and the novel basis that share no code with the others.

`lab/logs/` holds one concatenated log per experiment (`E1_random.log`, ...). The per-run files
`logs/<experiment>/<tag>.log` named in `l1-lab.md` are the same bytes split by run and were not copied.
The notes `l1-*.md` name files by their original scratch paths
(`/tmp/claude-0/s/819529963963/scratchpad/l1/...`); the layout below that path is the layout here.
The re-runs in `consolidate/` were made with the reviewer's binaries and are repetitions, not
independent checks.
