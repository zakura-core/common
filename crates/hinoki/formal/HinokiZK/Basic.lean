/-
# HinokiZK — overview of the library

Question: does the Hinoki proof system stay zero knowledge if the per-row Merkle leaf salts are
removed (leaf = H(row))?

This library does NOT answer that question.  It machine-checks the abstract lemmas of the written
conditional argument (`synthesis.md`) and their composition in a finite linear model.  The two open
hypotheses of the written theorem, A4 (clear-view zero knowledge) and A5 (the row condition; the
probability `beta` of a class-B row), are not proved anywhere and nothing here is about Hinoki's
concrete matrices.  See `README.md` for the exact inventory.

Modules (each file's header states precisely what it does and does not prove):

* `HinokiZK.Coset`         — L1-L4: conditional law of a linear row given a linear view; row classes
                             H / S / B; robustness; the "queries + 1" criterion.
* `HinokiZK.LeafHiding`    — L5: position-free unsalted leaf hiding in the random-oracle model.
* `HinokiZK.PositionBound` — L5, position-bound variant (Zook Lemma B.2 shape).
* `HinokiZK.RandomPoly`    — L10, single lane: `t` / `t + 1` dedicated random coefficients.
* `HinokiZK.RankGeneric`   — L8, abstract core: Schwartz-Zippel bound for rank drops.
* `HinokiZK.Main`          — composition: the leaf-hiding hop G2 -> G3 under the row condition,
                             and the unconditional idealised single-lane instance.
* `HinokiZK.Numbers`       — arithmetic of the Recovery instantiation.

This file contains no declarations; it exists so that the overview is part of the build.
-/
