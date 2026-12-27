# Scripts, models and logs for the hybrid (level-0 leaf salts removed, level-1 salts kept)

Behind [`../../../notes/hybrid.md`](../../../notes/hybrid.md) (consolidated statement, verdict, repairs
and gaps; the corrected version where the notes differ) and `hyb-thm.md`, `hyb-pair.md`,
`hyb-inherit.md`, `hyb-lean.md`, `hyb-scope.md`, `hyb-review.md` in the same directory.

Result in one line: the two-tier criterion is met on paper for the unit-test stand-in profile
`Policy::new(15,[6,8],18,3,30100,Some([14,10]))` only (first tier 2^-114.13, second tier at the level of
32-byte salts, absolute form conditional on A4); for the pinned Recovery circuits (N = 2^16, 2^17, 38
level-0 queries) at 2,048 pads the first tier has no proof.

Sources and logs only: no binaries, no build directories, no file above 1 MB. The logs are those of the
session runs and cite session paths (`/tmp/claude-0/.../scratchpad/hyb/<dir>/`); read them as this
directory. Left out: compiled programs, cargo target directories, the three real-proof dumps
`inherit/dump{1,2,3}.bin` (about 2.4 MB each; regenerate with `inherit/rsdump`), the table
`inherit/match/l2tab.bin` (regenerate with `gen_tables.py`), the harness dumps `scope/dump/`, the
verbatim and patched source copies `thm/a`, `thm/b` (regenerate with `thm/mkpatch.py`), and the
`git archive` copy of the workspace used for the Orchard data sizes.

| directory | note | content |
| --- | --- | --- |
| `thm/` | `hyb-thm.md` | `mkpatch.py` (builds the patched copy by exact string replacement), `hybrid.diff`, `hybrid.clean.diff` (the code change; **not applied**; `git apply --check` passes at the repository root), `harness/` (cargo project compiling the copied sources; prove, verify, sizes, corruption checks), `run_a.log` (salted), `run_b.log`, `run_b_lowmem.log` (hybrid), `test_b.log` (39 passed, 1 ignored), `hybnum.py`, `hybnum.log` (arithmetic of the theorem) |
| `pair/` | `hyb-pair.md` | `basischeck.py` (own GF(2^128): X_0 = 1, X_1(alpha_x) = from_bits(x) for all 2^17 points), `pairnumbers.py` (Lemma KP table, delta_0, Theorem PR totals), `rkp.c` (pair-rank model; build `gcc -O3 -march=native -fopenmp -o rkp rkp.c`), `bat_*.sh`, `bat_*.log`, `summ.py`, `summary.log` (42 transcripts, 247,634 pairs) |
| `inherit/` | `hyb-inherit.md` | `rsdump/` (dumps real proofs from the crate's own prover), `c/gf.h`, `c/model.c`, `c/model_t.c`, `c/battery.sh` (own row model; `validate.log`: 1,164 of 1,164 disclosed elements on 3 real proofs; `tensor.log`, `battery.log`, `ranks_real1.log`), `py/lemmas.py` (Lemma P, Lemma T, Theorem R+ over small fields), `match/gen_tables.py`, `match/cert.c`, `cert_2048.log`, `cert_2560.log` (outward-rounded certificate of the matching tails), `match/l0numbers.py` (Theorem L0+ in exact rationals for d >= 1..8) |
| `lean/` | `hyb-lean.md` | `audit.lean`, `audit.log` (axiom audit of the three new Lean files), `nums.py`, `nums_check.py`, `nums.log` (numerals), `build.log` (build before repair R1) |
| `scope/` | `hyb-scope.md` | `batch.sh`, `batch2.sh`, `summ.sh`; `logs/SUMMARY.txt`; `logs/*.rust.log` (harness on the real prover, all rows), `logs/*.mx.log` (independent model `../../rank/model/mx.c` against the harness), `logs/replay_full_p15_seed7.log` (replay of the real prover, 1,164 x 2,048 entries), `logs/orchard_attrib.log`, `logs/orchard_tests_partial.log` (data sizes of the pinned circuits), `logs/l0plus*.log`, `logs/mbp_real16_p2048_variants.log` (Theorem L0+ per profile; the divergence at N = 2^16 with 2,048 pads), `orchard_build.log`, `orchard_tests.log` |
| `review/` | `hyb-review.md` | `nums.py`, `kp.py` (own field code for Lemma KP), `mbp_copy.py`, `mbp_rerun.log` (matching tail re-run, stand-in and real parameters), `Repair.lean`, `Repair.log` (repair R1, since applied to `HinokiZK/HybridNumbers.lean`), `lake.log` |
| `consolidate/` | `hybrid.md` | `nums.py`, `nums.log` (every number of `hybrid.md` in exact rationals, stand-in and the N = 2^16, 2^17 geometries), `lake.log` (`lake build` after repair R1: 6703 jobs, 97 `#print axioms` lines, all standard) |
| `audit/` | final audit (no note; results in §9 item 10 of `docs/zk-unsalted.md`) | `audit_nums.py` (matching tails, separately written; `match.log`, `real.log`, `real2.log`: stand-in tails, and the bound above 1 at N = 2^16 with both block counts), `audit_eps.py`, `eps.log` (Theorem L0+ and every epsilon of the theorem in exact rationals), `replay_seed4242.log`, `mx_seed4242.log` (one new stand-in transcript: harness on the real prover, full replay, C model), `lake_summary.log` |

The harness additions of this round (real prover, all profiles, transcript replay) are in
[`../../rank/`](../../rank) (`src/experiment4.rs`, `src/transcript_replay.rs`, `model/mx.c`,
`model/l0plus.py`; "Round 4" in its README).

Re-run in the consolidation: `consolidate/nums.py`, `git apply --check thm/hybrid.clean.diff`,
`lake build`. Nothing else was re-run from this directory.
