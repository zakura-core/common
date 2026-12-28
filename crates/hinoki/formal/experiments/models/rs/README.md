# Scripts, models and logs for the rank statement (CV) of the opening at 3,072 pads

Behind [`../../../notes/rankstmt.md`](../../../notes/rankstmt.md) (consolidated statement, theorem and
verdict per circuit, repairs and gaps; the corrected version where the notes differ) and `rs-geoms.md`,
`rs-mixer.md`, `rs-cross.md`, `rs-special.md`, `rs-force.md`, `rs-review.md` in the same directory.

Result in one line: the target eps_CV <= 2^-100 is not reached for any pinned circuit; proved under the
current rules, for every position set: eps_CV <= 2^-17.12 at the four circuits of N = 2^16 and 2^-16.87 at
the three of N = 2^17 (the latter by a transfer of inherited lemmas), nothing at N = 2^13; with a change
of the public mixer rule (not implemented) 2^-112.58 or better at the seven large circuits and still
nothing unconditional at N = 2^13; the cheapest (CV) failures found have honest probability 2^-405
(N = 2^13), 2^-476 (2^16), 2^-479 (2^17). `PAD_WORDS` in the crate is 2,048; every model here uses 3,072.

Sources and logs only: no binaries, no build directories, no copies of the crate beyond one diff, no file
above 1 MB. The logs are those of the session runs and cite session paths
(`/tmp/claude-0/.../scratchpad/rs/<dir>/`); read them as this directory. Left out: the compiled programs
(`geoms/geo`, `geo_new`, `tails`; `mixer/mx`, `mx2`, `negcheck`; `cross/core`, `coin`; `special/km`,
`km2`; `force/force`, `force2`, `force3`, `forceH`; `review/rforce`, `tails`, `tails2`), the two
prover-extracted pad matrices `geoms/dump/x4_p13_d3692_pads3072_s8801_t0.bin` and
`x4_p17_d69332_pads3072_s8802_t0.bin` (158 MB and 194 MB; regenerate with `mode=x4-dump` of the replay
harness, see `../cv/README.md`), the duplicate `force/force3.c` (identical to `force/force.c`), and the
draft fragments `force/notes_part*.md`.

| directory | note | content |
| --- | --- | --- |
| `geoms/` | `rs-geoms.md` | `gf.h`, `geo.c` (own row model for N = 2^13, 2^16, 2^17: tensor rows, coefficient rows, block slices, column basis, matching, exact ranks; options `poscert`, `wcert`, `uexact`), `tails.c` (matching sums p_fix, p_nul, p_big, p_IH, p_def, p_rule), `nums.py` (layouts, degrees, bounds), launchers `q.sh` (aborted), `q2.sh`, `q3.sh`, `logs/` (`*_gen`, `*_rule`, `*_dead`, `*_pos`, `*_pos_uexact`, `ks13_uex`, `poscert16`, `poscert17`, `poscert_fam`, `ks13_wcert*`, `tails`, `tails_uniform_rule`, `nums`, `dump_*`; `aborted/` is not counted) |
| `mixer/` | `rs-mixer.md` | `gfm.h`, `mx.c` (nc-row model with forced mixers), `negcheck.c` (exhaustive field facts of Proposition NEG), `cert.py`, `cert_priv.py`, `cert_var.py` (stock tails, Theorem P, rule P_g), `private_reserve_rule.diff` (the rule "mixed positions never select the first 16 rw pads" as a patch to `compact_mask.rs`; **not applied, not compiled**; a later round found that it does not apply, its second hunk header is malformed, and replaced it by `../rp/impl/rule_p80.diff`, see `../rp/README.md`), `runA.sh`, `runB.sh`, `logs/` |
| `cross/` | `rs-cross.md` | `gf.h`, `core.c` ((XF) rank test; positional core with dead words), `coin.c` (tail coincidences of the two towers, exhaustive), `logs/` (`xf_*`, `dead_*`, `ctl_*`, `coin`) |
| `special/` | `rs-special.md` | `gfs.h`, `km.c`, `km2.c` (invariants (r1, rx), full model, coincidence enumeration), `probs.py`, `mkjobs.py`, `jobs.txt`, `jobs2.txt`, `runjob.sh`, `invq.sh`, `logs/` (`inv_ks13_honest_*`, `invc_*`, `invc_summary.txt`, `full_*`, `full_all.txt`, `coinc`, `probs`) |
| `force/` | `rs-force.md` | `gf.h`, `force.c` (row model with data side, forced pad selections, positions and fold challenges; exact and fast paths), `prob.py` (CAP / BOOL probabilities), `run{A,D,G,S,M,P,T}.sh`, `queueH*.sh`, `stream.sh`, `summ.sh`, `compact.awk`, `logs/` (`harness_dumps`, `validate17`, `validate_forced13`, `force{A,D,G,S,M,P,T}_*`, `prob`, `h/` the honest run; `old/`, `old2/` are aborted runs, not counted) |
| `review/` | `rs-review.md` | `tails.c`, `tails2.c` (matching tails, long-double check), `exact.py` (exact rational constants, layouts, degrees), `capprob.py`, `shellprob.py` (failure-family probabilities), `gfchk.py` (own GF(2^128) and novel-basis checks), `rforce.c`, `gf_force.h` (scratch copy of `force/force.c` with two position families and `wordblock=`), `logs/` |
| `audit/` | `rankstmt.md` section 11 | final audit: `num.py`, `num2.py`, `num3.py` (own recomputation of every headline bound, leading terms exact), `prover.sh` (5 fresh q = 0 exact kernel tests on the real prover, N = 2^16 and 2^17), `forced.sh` (19 forced instances with `review/rforce.c`), `rforce_capoff.diff` (option to capture the live lanes of the Boolean patterns with a challenge equal to 1), `Ax.lean`, `logs/` (`pa_*`, `forced_*`, `validate16`, `validate17`: the model against 2 fresh prover dumps, 0 mismatches; `num*`, `lake_tail`) |

Build: `gcc -O3 -march=native -o <name> <name>.c` (`-lm` for `km`, `tails`); the C models need PCLMUL
(AVX-512 for `force.c`). Examples: `force n=13 data=3692 exact=1 seed=77 pos=30 posarg=2 posarg2=32
wordcap=2 wordblock=60 wordlq=3` with `review/rforce.c` (family SH(2): leak 1);
`force n=16 data=30916 exact=1 seed=1 pos=20 posarg=2 capb=2 capn=128` (CAP(2): leak 1).

Nothing was re-run in the consolidation. The reviewer recomputed the tails and constants with its own
code (`review/`), reproduced the failure families on a scratch copy of `force.c`, and did not repeat the
validation of that model against the prover. The final audit (`audit/`) re-ran what
that directory holds, with binaries built from `review/rforce.c` and the session's 3,072-pad harness, and
repeated the validation of that model against the prover on two fresh dumps. Nothing here is machine-checked.
