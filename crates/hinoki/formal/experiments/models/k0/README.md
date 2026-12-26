# Models and logs for (K0)

Exact GF(2^128) rank models of the gamma_0 = 0 view of the BEEP opening for the Recovery stand-in
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))`, written from the Rust source. They do not run the
crate's code. Notes: [`../../../notes/k0.md`](../../../notes/k0.md) (consolidated statement and proof),
`k0-alt.md`, `k0-tri.md`, `k0-lab.md`, `k0-review.md` in the same directory.

| directory | note | content |
| --- | --- | --- |
| `alt/` | `k0-alt.md` | `k0alt.c`: identities, tensor forms, conditions (A), (B), ranks of the odd-half functionals |
| `tri/` | `k0-tri.md` | `tri.c`: per-fold ranks on W_f; `ident.py`, `coef65.py`, `degree.py` |
| `lab/` | `k0-lab.md` | `k0lab.c`, `k0lab_b.c`: 695 runs; job lists, summaries, conditions C1..C5 |
| `review/` | `k0-review.md` | `kr.c`: the reviewer's independent model; `policy.py`, `coef65r.py`, `d3.py` |
| `consolidate/` | `k0.md` | six re-runs of `kr.c` on all of U; `k0numbers.py`: arithmetic of the bounds |
| `audit/` | `k0.md` section 11 | final audit: seven further re-runs of `kr.c` (built from `consolidate/kr.c`) on all of U; `chk.py`: scalar identities, (D3), degree counts and bounds with separate field arithmetic |

Source and logs only; binaries are not kept. Build lines are at the head of each source file or in the
directory's README (`gcc -O3 -march=native`, some with `-fopenmp`; the lab models need AVX-512 and
VPCLMULQDQ). `tri.c` reuses the row builder of `../consolidate/rk.c`, the lab models follow `../consolidate/rk2.c`
(a copy of `rk.c` with two more flags), and `k0alt.c` takes its field arithmetic and helper routines from `rk.c`;
only `kr.c` shares no code with the others.

`lab/logs/` holds one concatenated log per experiment (`E1_random.log`, ...). The per-run files
`logs/<experiment>/<tag>.log` named in `k0-lab.md` and `lab/README.txt` are the same lines split by run and
were not copied. The notes name files by their original scratch paths; the layout below those paths is the
layout here.
