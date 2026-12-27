# Scripts, models and logs for clear-view zero knowledge (A4) of the salted protocol at 3,072 pads

Behind [`../../../notes/clearview.md`](../../../notes/clearview.md) (consolidated statement, verdict per
circuit, repairs and gaps; the corrected version where the notes differ) and `cv-reduce.md`,
`cv-layers.md`, `cv-rank.md`, `cv-geoms.md`, `cv-redteam.md`, `cv-review.md` in the same directory.

Result in one line: (A4) is reduced to eps_pre + eps_CV (one honest proof, honest verifier); the layers
before the opening are simulatable on paper (eps_pre <= n_P * 2^-260.99); for the opening the only
unconditional bound is eps_CV <= 2^-15.57 at 30,916 data words (N = 2^16) and nothing at the other seven
pinned circuits; no leak was found for an honest verifier; the interactive protocol leaks to a malicious
verifier (all seven fold challenges 1 and level-0 row 0), which is outside the model. `PAD_WORDS` in the
crate is still 2,048; every run here used a scratch build with 3,072.

Sources and logs only: no binaries, no build directories, no copies of the crate beyond diffs, no file
above 1 MB. The logs are those of the session runs and cite session paths
(`/tmp/claude-0/.../scratchpad/cv/<dir>/`); read them as this directory. Left out: compiled programs
(`rank/cv`, `cv2` .. `cv6`, `match3`; `review/rv`, `dpos`, `dpos2`), cargo target directories
(`geoms/tgt`, `geoms/tgt2`, `layers/tgt`), the scratch copies of the workspace (`layers/ws`,
`redteam/ws`) and of the crate sources (`geoms/crates`), the copy of the rank harness (`geoms/rank`; its
changes are `geoms/harness_changes.diff` plus the two files in `geoms/harness/`), the draft fragments
`geoms/notes_parts/`, and the prover-extracted pad-map dumps read by `rank/cv.c` and `review/rv.c`
(they are in the earlier round's scratch directory `r3k/rederive/dump/`, not in the repository;
regenerate with the replay mode of the harness).

| directory | note | content |
| --- | --- | --- |
| `reduce/` | `cv-reduce.md` | `cv_exhaustive.py`, `cv_exhaustive.log` (the four forms of (CV) and the simulator step on 11,000 small instances over GF(2), GF(4)); `harness_js2_3072*.log` (random-direction test and margin on the real BEEP prover, 30,916 data words); `lean/ClearView.lean` (scratch copy of `HinokiZK/ClearView.lean`), `lean/Ax.lean` (axiom check) |
| `layers/` | `cv-layers.md` | `instrumentation_hinoki.diff`, `instrumentation_orchard_tests.diff` (hooks at every emit site, force / record / pin modes, the three tests; relative to the 3,072-pad workspace copy), `scripts/patch.py`, `scripts/algebra_checks*.py`; `logs/ks_auth_run{1,2,3}.log`, `js2_run1.log`, `ks_validity_run1.log` (byte accounting and forced-target runs), `algebra_checks.log`, `build*.log` |
| `rank/` | `cv-rank.md` | `gf.h`, `cv.c` (own row model, rank chain of Theorem CV-rank, positional-distance certificate), `match.py`, `match3.c`, `match*.log` (matching tails), queue scripts `q_*.sh`, `logs/` (`gen_*`, `adv_*`, `full_*`, `attack17_*`, `poscert_*`, `w7_*`, `w16`, `match3_*`) |
| `geoms/` | `cv-geoms.md` | `pad3072.diff` (the one-line change; identical to `../r3k/run/pad3072.diff`), `harness_changes.diff` (changes to `../../rank` relative to the repository: `build.rs`, `model/mx.c`, `experiment.rs`, `experiment2.rs`, `transcript_replay.rs`), `harness/experiment5.rs`, `harness/experiment6.rs` (mode `x6-run`: exact kernel, structural identities, fast certificate, margin, two-witness), `geo.sh`, `queue*.sh`, `summarize.py`, `num/degree.py`, `num/degree.log` (Schwartz-Zippel degree), `logs/` (`main_*`, `fast_*`, `margin_*`, `q{eq,unit,zero}_*`, `summary.txt`, `old/`) |
| `redteam/` | `cv-redteam.md` | `tests.diff` (two test-only additions to the 3,072-pad workspace copy: `proof/tests/cv.rs`, `cv_mixer_structure`), `battery{1..6}.sh`, `logs/` (`battery*.log`, `e_mal_pay16_a.log`, `a_mixer_structure.log`, `i_two_witness_n1000.log`, `i_two_witness_n700_rerun.log`, `summ.py`, `mktables.py`, the generated tables) |
| `review/` | `cv-review.md` | `gfr.h`, `rv.c`, `logs_rv.txt` (independent GF(2^128) arithmetic on three prover-extracted pad maps), `dpos.c`, `logs/dpos_*.log` (independent positional-distance code), `nums.py`, `logs/nums.log` (matching tails, degree, probabilities), `mixer_bool.py`, `advq.py`, `qz.sh`, `qz2.sh`, `logs/qz_*.log`, `logs/qz2_*.log` (q = 0 certificates on 209 fresh honest transcripts; `qz2_ks13`, `qz2_ksv17` were stopped early and have no EXIT line), `logs/rt_bool_*.log`, `rt_gen_*.log`, `rt_low_*.log` (lab: Boolean folds, controls, low positions) |
| `final/` | `clearview.md` section 14 | `run.sh`, `logs/fa_*.log` (26 fresh q = 0 exact kernel tests on the real prover, seven circuits), `l1.sh`, `logs/l1_*.log` (malicious-verifier leak on 4 fresh lab instances and a control), `pt.py`, `logs/pt.log` (own recomputation of the matching tails, the Theorem CV-rank bound and the Schwartz-Zippel bounds), `logs/lake_tail.log` |
| `consolidate/` | `clearview.md` | `check.py`, `check.log` (exact-rational recomputation of the numbers quoted in `clearview.md`), `Ax.lean` (axioms of the three theorems of `ClearView.lean`) |

To reproduce a 3,072-pad harness run: `git archive HEAD` into a scratch directory, apply
`geoms/pad3072.diff` there, copy `../../rank` next to it, apply `geoms/harness_changes.diff`, add
`geoms/harness/experiment5.rs` and `experiment6.rs` under `src/`, and build with
`HINOKI_SRC=<scratch>/crates/hinoki/src HINOKI_X4_REPLAY=1 cargo build --release` (add `fast=1` on the
command line of a run for the fast certificate). Example arguments are in `geoms/geo.sh` and the queue
scripts. Never apply the diff to the repository's `src`.

Re-run in the consolidation: `consolidate/check.py`; the count of certificate lines in
`review/logs/qz*.log` (209 `STAT` lines, all `LEAK=0`); `lake build` (6,707 jobs, no `sorry`; axioms
propext, Classical.choice, Quot.sound). The final audit re-ran what `final/` holds, with the binaries of the session, and `lake build`. Nothing else was re-run from this directory, and the two diffs
`geoms/harness_changes.diff` and `redteam/tests.diff` were generated in the consolidation and not applied
back to a fresh copy.
