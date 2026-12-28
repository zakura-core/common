# Scripts, harnesses, diffs and logs for "soundness of the level-0 salt removal"

Behind [`../../../notes/unsalt-sound.md`](../../../notes/unsalt-sound.md) (consolidated statement: the
relative soundness theorem with its model and hypotheses, the split machine-checked / paper / inherited /
assumed / measured, the implementation requirements, the negative tests, what is open) and the line notes
`us-code.md`, `us-proof.md`, `us-lean.md`, `us-impl.md`, `us-model.md` with the review `us-review.md` in
the same directory. Lean: `../../../HinokiZK/UnsaltSound.lean`.

Protocol P_h: the level-0 Merkle leaf is BLAKE2s under personalisation `HinokiB1` of a 32-byte position
tag followed by the row, with no salt; level 1 is salted as today. **P_h is not in the crate.** The diff
is `../hyb/thm/hybrid.clean.diff` (unapplied); `impl/hybrid_final.diff` is the same three source files
plus the 8 pinned key digests in 4 test files. Every run recorded here used scratch copies.

Result in one line: in the random-oracle model, for every pinned geometry (level-0 and level-1 leaf
inputs of 288 and 160 bytes), every prover against P_h converts into a prover against the salted protocol
P with the same acceptance probability and no additive loss. That is a paper proof, not machine-checked;
the Lean file proves only the hash-level surroundings (Merkle binding, counting for a random function).
**The repository has no soundness proof of P, so nothing absolute follows.**

| directory | line note | content |
|---|---|---|
| `code/` | `us-code.md` | `hashcheck.py` (two repository hash vectors reproduced with hashlib; parameter blocks pairwise distinct; label prefixes; frame flags), `multiproof.py` (free-hash model of the multiproof check, 79,008 position sets), `params.py` (Python port of `Policy::security`) |
| `model/` | `us-model.md` | `params.py` (port of `Policy::security`, `johnson`, `distinct_queries`: per-round parameter targets of the three geometries; targets, not proved errors; not reviewed) |
| `proof/` | `us-proof.md` | executed check of the relabelling on honest proofs: `mkc.py` builds the tree whose hybrid oracles are the reduction's, `h/` is the harness (`src/exp.rs`: `phi`, `formula_a`, the conversion), `run1.log` to `run3.log` (80 of 80 converted proofs accepted by the unmodified salted verifier; controls 0 of 16; `run2.log` ends with truncated control output from a closed pipe, `run3.log` is the clean control run), `ctl_*.txt`; `nums.py`, `nums.log` (the loss delta_R and the Merkle hash terms, exact rationals) |
| `impl/` | `us-impl.md` | `hybrid_final.diff`; `hybrid3072.diff` (hybrid + `PAD_WORDS = 3072`); `harness_hinoki.diff` (test-only instrumentation and tests); `tests/` (the attack sources); `scripts/`; `logs/` (suites, attacks, cross-protocol runs, sizes; the five `INVALID_*` logs belong to a mistaken run described in `us-impl.md` section 1 and support no number) |
| `lean/` | `us-lean.md` | `ax.lean` (`#print axioms` on the headline theorems) |
| `review/` | `us-review.md` | `final_src.diff` (the reviewer's patched tree against the repository sources: the hybrid diff plus test-only hooks), `rv.rs` (forged-commitment and wire attacks), `rv.log`, `build_h.log`, `test_h.log` (suite 209 / 0 / 1), `ax_all.lean` (`#print axioms` on all 50 theorems) |
| `audit/` | `unsalt-sound.md` sections 1.5, 5.4, 11a | final audit: `audit_beep_tests.diff` (test module appended to `pcs/beep/mod.rs` of the patched tree), `audit_full_proof_test.rs`, `audit_tests.log` (result lines: parameters, 148,773 mutants with 0 accepted, suite 201 / 8 / 1 for the diff alone and 209 / 0 / 1 with regenerated fixtures), `relabel_k0.log` (the `proof/` harness re-run with K = 0: 24 of 24 accepted, controls 0 of 12), `ax_all_audit.lean`, `ax_all_audit.log` |
| `consolidate/` | `unsalt-sound.md` section 11 | `repair.py` (the reviewer's corrections applied to the five line notes, exact replacements; it needs the uncorrected notes, which are not kept), `ax_all.log` (`review/ax_all.lean` re-run after the comment-only edit of the Lean file header) |

Sources, diffs and logs only: no binaries, no build or target directories, no copies of the crate beyond
diffs, no file above 1 MB. The logs and scripts cite session paths
(`/tmp/claude-0/.../scratchpad/us/<dir>/`); read them as this directory. Left out: every compiled program
and `target` / `tgt-*` / `ta` / `tc` directory; the scratch workspaces (`impl/ws-*`, `review/ws-*`,
`proof/a`, `proof/b`, `proof/c`); the regenerated binary fixtures and the patches that contain them
(`impl/fixtures-*`, `impl/hybrid_final_with_fixtures.patch`, `impl/hybrid_final_all.patch`: regenerate
with `impl/scripts/regen_helpers.py` and `fixdigests.py` as `us-impl.md` section 2 describes); the proofs
and statements exchanged between builds (`impl/exchange*/`, `proof/*.bin`); `impl/hybrid.clean.orig.diff`
(byte-identical to `../hyb/thm/hybrid.clean.diff`); the queue log `impl/logs/master.out` (terminal
control bytes) and the `.done` markers; the uncorrected line notes.

Not re-run by anyone but its author: the 918,724 mutants, the stock suite, orchard, halo2_gadgets and
the bare-metal builds (`impl/`), and the 80-proof run of `proof/` at that size (the final audit re-ran
the harness with K = 0 on 24 proofs, `audit/relabel_k0.log`; `proof/mkc.py` carries a one-word fix made
then, without which it does not rebuild the tree that was run). Re-run by the reviewer on an own
copy: the diff applies and the hinoki suite passes after regeneration.
