# Scripts, models, diffs and logs for the prover-side rank check

Behind [`../../../notes/rankcheck.md`](../../../notes/rankcheck.md) (consolidated statement: the checked
prover, the theorem per pinned circuit with every hypothesis, the split machine-checked / paper /
inherited / conditional / measured, the exact and the cheap check with costs and retry rates, the device,
the red-team findings, what is open, the recommendation) and the line notes `rc-theorem.md`,
`rc-exact.md`, `rc-cheap.md`, `rc-lean.md`, `rc-redteam.md` and the review `rc-review.md` in the same
directory. Lean: `../../../HinokiZK/RankCheck.lean`.

**Nothing here is in the crate.** The crate has `PAD_WORDS` = 2,048, the stock mixer, no check and no
retry loop. Every run recorded here used scratch copies; nothing was run on a device or an emulator.

Result in one line: in the ideal-transcript game, on paper, a prover that checks its finished proof and
restarts with all randomness fresh (at most 16 attempts, then abort) is within 16 eps_pre < 2^-244 of a
simulator for the seven large circuits with the exact check (2,048 or 3,072 pads), and within 2^-111.77
for key-switch authorization with the cheap check at 3,072 pads (conditional on inherited lemmas);
**at 2,048 pads key-switch authorization has no affordable check**; the cost of the cheap check on the
hardware wallet is not measured; the passage to the Fiat-Shamir proof string is a sketch.

Sources, diffs and logs only: no binaries, no build or target directories, no copies of the crate beyond
diffs, no file above 1 MB. The logs and some scripts cite session paths
(`/tmp/claude-0/.../scratchpad/rc/<dir>/`, and `.../scratchpad/rp/impl/` for the harness builds of the
round on the changed rule); read them as this directory and as `../rp/impl/`. Left out: every compiled
program; the cargo target directories (`exact/t2048`, `t3072`, `tp80`, `tdp80*`, `review/t*`,
`theorem/tgt2048`, `redteam/tgt-nonce`); the scratch workspace `redteam/ws-nonce` (the repository plus
`second_nonce.diff`); the copies of the rank harness (`exact/h`, `review/h`: the harness is
`../../rank/`, kept here as `exact/rc.rs` + `exact/harness.diff`, and `review/rc_dump.diff` on top;
`theorem/rank2048`: identical to `../cv/geoms/harness`); the prover dumps (`*/dump/`); files identical
to files kept elsewhere (`redteam/gf.h`, `gf_force.h`, `force.c`, `rforce.c`, `rforceP.c`: see
`../rs/force/`, `../rs/review/`, `../rp/impl/model/`; `review/hunt/gf.h` and `their_rc13.c`: see
`cheap/`); the copy of the Lean file; the `lake build` logs except their last lines.

| directory | note | content |
| --- | --- | --- |
| `exact/` | `rc-exact.md` | **`rc.rs`**: Algorithm E (exact check), the rank forms R and R', Algorithm S and the column-subset form under rule P_80, the tensor row model and its validation against the harness functionals; a module of the replay harness. `harness.diff`: the three small changes to `../../rank/` that wire it in (`mode=rc-real`, `mode=rc-synth`; env `HINOKI_X4_PAD_WORDS`, `HINOKI_RC_RULEP`; the first hunk replaces the source path by an absolute one and must be reverted when applied here). `battery.sh`, `forced_b.sh`, `more.sh`; `logs/` (24 `real_<build>_<data>.log`, the reserve runs, forced configurations, single-thread costs) |
| `cheap/` | `rc-cheap.md` | `rc13.c` (RC13, the direct word-level test, exact ranks on U, dump reader; `mode=pos`, `cost`, `dump`), `rc13_var.c` (the 2,048-pad layout), `match.c` (M13, M16), `gf.h` (own GF(2^128), novel basis, echelon), `probs.py` (every probability of the note), `known_failing.txt`, run scripts; `logs/` (uniform pairs, structured families, the 25 known failing pairs, the new failing family, prover dumps, matchings, costs) |
| `theorem/` | `rc-theorem.md` | `toy.py` (exhaustive exact toy protocol for Theorem REJ, Lemma GEO, Proposition PART), `nums.py`, `run2048.sh`; `logs/` (toy, numbers, 19 exact kernel tests on the 2,048-pad prover) |
| `redteam/` | `rc-redteam.md` | `rf.c` (row model with the pad count as a compile-time parameter), `rfP.c` (the same under rule P_80), `rfq.c` (adversarial claim vector, option `advq`); `batchA*.sh` (honest-law runs), `batchT*.sh` (small and near-capacity policies on the 2,048-pad prover), `batchD.sh` (prover dumps against the model), `kat.sh` (known-answer instances); `second_nonce.diff` (scratch prover that takes the second valid nonce; not to be applied); `logs/` |
| `review/` | `rc-review.md` | `k/kchk.c` (independent kernel checker: own field code, dense elimination of [V G \| I], leak dimension); `rc_dump.diff` (dump mode added to `exact/rc.rs` to feed it); `hunt/hunt.c` (own RC13), `hunt/m13.c` (own M13 Monte Carlo), job lists and drivers; `num/loop_check.py` (Lemma LOOP, exact rationals), `num/nums.py`; `battery.sh`, `jobs1.txt`; `logs/` (53-instance comparison, 20,980 position pairs, 84 end-to-end pairs, costs, toy rerun, tail of `lake build`) |
| `lean/` | `rc-lean.md` | `check.py`, `check.log` (brute-force check of the Lean statements on small instances, exact rationals), `axioms.log`, tail of the build log of the line (53 axiom lines; the file now has 56) |
| `consolidate/` | `rankcheck.md` section 9 | `check.py`, `check.log` (every number of `rankcheck.md`; Lemma LOOP on 15,000 cases), `rerun.log` (RC13 and M13 recompiled from `cheap/` and run on fresh seeds), `lake_build_rankcheck.log` (the 56 axiom lines and the last line of the final `lake build`) |

Build of the C programs: `gcc -O3 -march=native -o <name> <name>.c` (PCLMUL); `rf.c`, `rfP.c`, `rfq.c`
with `-DPADS_=2048` or `-DPADS_=3072` and the headers of `../rp/impl/model/`; `hunt.c` includes
`their_rc13.c`, which is `cheap/rc13.c` under that name (copy it next to `hunt.c`, with `cheap/gf.h`). Harness: copy `exact/rc.rs` to `../../rank/src/`, apply `exact/harness.diff` without its
first hunk, build with `HINOKI_X4_PAD_WORDS=3072` and / or `HINOKI_RC_RULEP=1` for the scratch variants.
The consolidation re-ran `lake build`, `consolidate/check.py` and the runs of `rerun.log`, nothing else.
