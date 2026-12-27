# Frozen consensus vectors (Zakura and Common)

- Before editing, deleting or regenerating any frozen input or expected result, post **WARNING: Frozen consensus vector change** in chat and repeat it in the PR description.
- For each case and upgrade, compare old and proposed values (binary lengths and hashes), explain transaction and wallet compatibility, and cite independent verification or state it’s missing.
- Never update expectations just to pass tests. Investigate the first mismatch, preserve originals for replay and cross-check both repos. For new cases, report whether existing expectations changed.
