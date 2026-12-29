# Common repository instructions

## Frozen consensus vectors (Zakura and Common)

- Before editing, deleting or regenerating any frozen input or expected result, post **WARNING: Frozen consensus vector change** in chat and repeat it in the PR description.
- For each case and upgrade, compare old and proposed values (binary lengths and hashes), explain transaction and wallet compatibility, and cite independent verification or state it’s missing.
- Never update expectations just to pass tests. Investigate the first mismatch, preserve originals for replay and cross-check both repos. For new cases, report whether existing expectations changed.

## Payment circuit costs

- For PRs that change payment circuits, include a table in the PR description comparing `main` with the PR for standard BEEP 2×2 and 5×5 payments. Report occupied packed data words, query counts at each level, opening domain size and serialized payment proof size in bytes. Flag any query threshold crossed, keep local row counts separate and mark missing measurements unavailable instead of inferring payment costs from a recovery proof.
