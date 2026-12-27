# Scripts, models and logs for the hybrid at 3,072 pads (pinned circuits)

Behind [`../../../notes/real3072.md`](../../../notes/real3072.md) (consolidated statement, verdict per
circuit, repairs and gaps; the corrected version where the notes differ) and `r3k-rederive.md`,
`r3k-circuits.md`, `r3k-cert.md`, `r3k-run.md`, `r3k-tier2.md`, `r3k-review.md` in the same directory.

Result in one line: with `PAD_WORDS` raised from 2,048 to 3,072 the first tier of the hybrid (some
unopened level-0 row has pad-rank excess at most 1) is bounded on paper, modulo Proposition IND, by
2^-112.65 to 2^-114.95 for the eight pinned circuits; outside that event the hybrid is as hiding as the
salted protocol up to 2^-171 at 2^64 hash queries. `PAD_WORDS` in the crate is still 2,048 and the
hybrid is not implemented; every 3,072-pad run here used a scratch build.

Sources and logs only: no binaries, no build directories, no copies of the crate beyond diffs, no file
above 1 MB. The logs are those of the session runs and cite session paths
(`/tmp/claude-0/.../scratchpad/r3k/<dir>/`); read them as this directory. Left out: compiled programs
(`cert_match`, `mc`, `mc2`, `ksa`, `model`, `rk`, `mx`), cargo target directories, the scratch copies of
the workspace (`ws`, `ws-fix`, `rederive/hinoki`), every transcript dump (`dump*/`, 150 MB each), the
certificate tables and histograms of `cert/` (`tables.bin`, `out/`, `out_scan/`,
`out_standin_loose.bin.gz`; regenerate with `gen_tables.py` and `cert_match`), the five regenerated
proof fixtures, the full `lake build` log of the review (`review/lake_summary.log` has its axiom lines
and last lines), and the copy of the rank harness (its changes are `run/harness_changes.diff` plus the
new file `run/harness/experiment5.rs`).

| directory | note | content |
| --- | --- | --- |
| `rederive/` | `r3k-rederive.md` | `policy.log` (the crate's `Policy::new` at 3,072 pads); `c/gf.h`, `c/model.c`, `run_models.sh`, `logs/model_*.log` (own row model against 4 real 3,072-pad transcripts of the pinned Recovery geometry and 5 forced-collision variants), `logs/dump_*.log`; `num/match.py`, `num/match_3072_B{242,270,406,487}.log` (matching tails, N = 2^16), `num/totals.py`, `num/totals.log` (every number of the theorem in exact rationals), `num/small.py` (small exact checks, (D3) at sample points) |
| `circuits/` | `r3k-circuits.md` | `logs/policy.log`, `logs/datawords_rerun.log` (layout and data words of all eight circuits); `mb.py`, `scan.py`, `logs/scan_*.log` (profile form of Theorem L0+ per circuit and pad count); `ksa_match.py`, `logs/ksa_match_3072.log`, `ksbound.py`, `logs/ksbound.log` (Theorem KS: exact rational tails and bound per pad count); `ksa.c`, `battery.sh`, `logs/ksa_*.log` (exact rank checker for the chain of Theorem KS: 6 transcripts, 8 adversarial variants) |
| `cert/` | `r3k-cert.md` | `gen_tables.py`, `cert_match.c`, `sum_hist.py` (outward-rounded certificate of the matching tails; counts loose / exact / fixed block set), `prof.py`, `grid.py`, `grid.log`, `grid.json`, `scan.py`, `scan.log`, `extreme.log`, `final.py`, `final.log`; `mc.c`, `mc2.c`, `mc_out/` (Monte Carlo of the mixer; `real_*.log` on the crate's `Layout::visit`) |
| `run/` | `r3k-run.md` | `pad3072.diff` (the one-line change), `instrumentation.diff`, `fix/tests_p3072.diff` (test constants that change with the pad count), `harness_changes.diff`, `harness/experiment5.rs` (rank harness: `HINOKI_SRC`, mode `x5*`); `logs/hinoki_tests_p3072.log`, `hinoki_fix_pass*.log`, `orchard_recovery_p3072.log` (test suites at 3,072 pads); `logs/<tag>.rust.log`, `<tag>.mx.log` (harness on the real prover and the C model, tags `ks13`, `js2`, `pay16`, `ksv17` at both pad counts); `logs/replay*.log` (replay of the executing prover); `logs/timing.log`; `matchdef.py`, `summarize5.py`, the queue scripts |
| `tier2/` | `r3k-tier2.md` | `policy.py`, `policy_py.log`, `policy3072.log` (Policy port against the real code), `nums.py`, `nums.log`, `nums_stated.log`, `table.log` (tier-2 arithmetic in exact rationals), `meas1.log`, `meas2.log`, `meas.json` (finalisations, grinds and seeds per proof on the real circuits), `genlean.py`, `lean/part3_generated.txt` (generator of the numeric part of `HinokiZK/HybridReal.lean`) |
| `review/` | `r3k-review.md` | `match.py`, `match16.log`, `match17a.log`, `match17b.log` (reviewer's matching union bound, own code), `ksmatch.py` (exact tail of Theorem KS), `totals.py` (totals of all eight circuits in exact rationals), `rk.c`, `rk*.log` (exact rank checker with own GF(2^128) code, 12 dumps), `h_ksv17.log`, `h_pay16.log` (reviewer's runs of the real prover on forced position sets), `lake_summary.log` |
| `consolidate/` | `real3072.md` | `totals.py`, `totals.log` (re-run, identical); `totals_dx2.py`, `totals_dx2.log` (the event d_x <= 2: thresholds 10 and 8); `scan_simple.sh`, `scan_simple.log` (simple form of Theorem G at 2,048 to 2,944 pads; one script, not reviewed); `ksmatch_2816.log`, `ksmatch_2688.log` (tail of Theorem KS at those pad counts, exact) |

To reproduce a 3,072-pad run: `git archive HEAD` into a scratch directory, apply `run/pad3072.diff`
there, copy `../../rank` next to it, apply `run/harness_changes.diff`, add `run/harness/experiment5.rs`
as `src/experiment5.rs`, and build with `HINOKI_SRC=<scratch>/crates/hinoki/src cargo build --release`.
Never apply the diff to the repository's `src`.

Re-run in the consolidation: `review/totals.py` (as `consolidate/totals.py`), the scripts of
`consolidate/`, `lake build` (6,705 jobs, no `sorry`). Nothing else was re-run from this directory.
