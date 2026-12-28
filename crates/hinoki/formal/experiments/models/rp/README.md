# Scripts, models, diffs and logs for the mixer rule change P_80 ("private reserve")

Behind [`../../../notes/rulep.md`](../../../notes/rulep.md) (consolidated statement: the rule, the
theorem per pinned circuit with every hypothesis, the split machine-checked / paper / inherited /
conditional / measured, the implementation, the impact on the rest of the system, what is open) and the
line notes `rp-leanhall.md`, `rp-leanrank.md`, `rp-impl.md`, `rp-hybrid.md`, `rp-system.md`, `rp-ks13.md`
and the review `rp-review.md` in the same directory. Lean: `../../../HinokiZK/PrivateReserve.lean`,
`../../../HinokiZK/RuleP.lean`.

Rule P_80: `PAD_WORDS` = 3,072 and in `Layout::visit` the candidate list of final lane lam is
{pad in [1280, 3072) : pad mod final_lanes != lam}. **The rule is not in the crate** (`PAD_WORDS` is
2,048 there); `impl/rule_p80.diff` is not applied. Every run recorded here used scratch copies.

Result in one line: Theorem P (the matching property of the rule, failure at most 2^-310) is
machine-checked for an abstract model under the ideal law, and so is the skeleton matching -> rank ->
(CV); on paper, with inherited lemmas, eps_CV <= 2^-113.11 .. 2^-114.07 for the four circuits of
N = 2^16 and 2^-112.58 .. 2^-113.54 for the three of N = 2^17 (by transfer); **no bound for key-switch
authorization (N = 2^13)**, where the missing lemma is false on explicit position sets; the hybrid's
numbers are unchanged; proofs change and key digests do not.

**The guard of the diff is necessary, not sufficient.** `Policy::new` in `impl/rule_p80.diff` refuses a
layout with more mixed blocks than a lane has selectable pads (1,778). The analysis also needs: 16 nu <=
1,280 with nu = level-0 queries + 2 + s_0 + s_1 + s_2 + s_3 (63 / 64 / 80 for the three pinned profiles;
zero slack at 4-7~12-11); number of groups <= 1,792 (112 + 8 kappa + (B - kappa), or 112 + 8 B for the
all-words system); at the 6-8~14-10 profile at least 84 mixed blocks. The rule is analysed for the eight
pinned Policies only. Against the repository's 2,048 pads the largest data size per N drops by 1,024
words; payment first key keeps 184 words of room.

Sources, diffs and logs only: no binaries, no build or target directories, no copies of the crate beyond
diffs, no file above 1 MB. The logs cite session paths (`/tmp/claude-0/.../scratchpad/rp/<dir>/`); read
them as this directory. Left out: every compiled program and `target` / `tgt-*` directory; the scratch
workspaces (`impl/ws-*`, `impl/ti-*`, `review/ws`, `hybrid/src-p80`, `hybrid/ws2`, `system/src-*`); the
copies of the rank harness (`*/rank/`; the harness is `../cv/geoms/harness` and `../r3k/run`; kept: the one
new file `system/rank/src/experiment_rp.rs`); the prover dumps (`*/dump*/`, `review/visits/`); the
regenerated binary fixtures (`impl/fixtures-*`, `impl/rule_p80_with_fixtures.patch`); the pieces of the
Lean development (`leanhall/lean/*.lean` other than `Ax.lean`; the file is `HinokiZK/PrivateReserve.lean`);
the `.out` queue logs with terminal control bytes; duplicates of files that are kept elsewhere in this
directory. Three `lake build` logs are cut to their last 40 lines without the module-system warnings.
`ks13/logs/word_rand_a.log` is split into three parts (6,000 instances and the summary line).

| directory | note | content |
| --- | --- | --- |
| `impl/` | `rp-impl.md` | **`rule_p80.diff`** (3,072 pads + the rule + tests, against the repository at 449d3e2; apply with `git apply` from the repository root, then regenerate 5 hinoki and 3 orchard fixture files); `model/rforceP.c`, `rforceP.diff`, `gf.h`, `gf_force.h` (row model with `res=`, `capbase=`); `scripts/` (`layout.py`, `forced.sh`, `kernel*.sh`, `dumps.sh`, `mixcheck.py`, `timing.sh`, `cross.sh`, instrumentation and summaries); `logs/` (test suites of the three builds, cross-rule verification, 32 kernel tests, 11 dump validations, 47 forced instances, timings, memory, bare-metal builds) |
| `leanhall/` | `rp-leanhall.md` | `chk_dom.py` (the domination inequalities of the Lean certificates in Python integers), `rows.py` (leading terms, exact), `cmp_formula.py` (Lean's `pPriv` against the paper's index set), logs; `lean/Ax.lean` and build logs |
| `leanrank/` | `rp-leanrank.md` | `nums.py` (the eight headline numbers, exact), `NonVacuous.lean` (a trivial instance of every hypothesis of `eps_cv_le`; not part of the project), logs |
| `hybrid/` | `rp-hybrid.md` | `num/match_p.py`, `cert_int.py`, `tier.py`, `tier2.py`, `toy.py` (matching tails, integer certificate, tier-1 and tier-2 totals, toy Monte Carlo); `c/rk.c` (own exact rank checker for harness dumps), `c/mc.c` (Monte Carlo of the matching graphs); `scripts/apply_rule.py` (the rule as three exact replacements); `hybh/` (harness sources for the hybrid diff on top of the rule); `logs/` (65 honest and 29 forced transcripts, checker logs, summary) |
| `system/` | `rp-system.md` | `rank/src/experiment_rp.rs` (modes rp-cap, rp-compl, rp-stat, rp-l1pred, rp-prove, rp-verify); `scripts/` (`num_stats.py`, `num_misc.py`, `cert_p.py`, `cert_run*.py`); `logs/` (completeness, capacity scans, reuse statistics, cross-verification, malicious-verifier variants, margins, the (2048, 1280) runs) |
| `ks13/` | `rp-ks13.md` | `ks13.c` (own model of N = 2^13: modes `word`, `full`, `vfull`, `dump`), `fam.sh`, `struct_search.py`, `probs.py`, `logs/` (6,000 uniform position pairs, structured families, the failing pair at 7 challenge points, full model, prover validation) |
| `review/` | `rp-review.md` | `mixmodel.py` (own implementation of the rule: BLAKE2s, BLAKE2Xs stream, per-lane Fisher-Yates) and `mixmodel.log` (27 cases, 0 mismatches against the patched `visit`); `ppriv.py`, `nums.py` (own recomputation of every number); `Ax.lean`, re-elaboration logs; `cargo_*.log`; `ks/grid.sh`, `grid.log`, `vfull_*.log` (adversarial grid of 1,222 position sets); `forced/rf3.c`, `shapes*.log`, `honest.log` (pad collapses and 42 honest instances under the rule) |
| `consolidate/` | `rulep.md` section 10 | `check.py`, `check.log` (leading terms, totals, constants, group counts, capacity, sampler factor, position probabilities, exact rationals), tail of the final `lake build` |
| `audit/` | `rulep.md` section 12 | final audit: `Ax.lean`, `ax.log` (axioms of 46 theorems); `audit_nums.py` (own recomputation of candidates, layouts, the matching sum, totals, constants, probabilities); `collapse.py` (probability of pad collapses at N = 2^13: union bound 2^-6672.7, which replaces the figure 2^-7262 of one sub-family); `logs/` (re-elaboration of the two Lean files, test-suite summaries on a tree rebuilt from `impl/rule_p80.diff`, 4 fresh q = 0 kernel tests, one dump validation, forced configurations under both rules, 13 forced pad collapses); `shape/rf3a.diff` (the 2-line change of `review/forced/rf3.c` used for them) |

Build of the C models: `gcc -O3 -march=native -o <name> <name>.c` (PCLMUL; `rforceP.c` and `rf3.c` as
`../rs/force/force.c`). Nothing was re-run in the consolidation except `lake build` and `consolidate/check.py`.
