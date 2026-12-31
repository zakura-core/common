# Second-tree hiding for fixed BEEP pad placement

This checkpoint covers the fixed 16 × 16 placement from [#1386] and the
[fixed-pad implementation candidate]. It proves an exact coefficient-space
lift and a conditional hiding bound on a fixed clear transcript. The protocol
change requires an end-to-end transcript argument for the second tree.

## Checked results

- `normalizerNonzero`, `novelDegree`, and `degreePrefixSpan` model the
  recurrence in [`NovelBasis`] and prove that its first 88 entries span all
  polynomials of degree below 88. The normalizer proof assumes the binary
  basis points are independent.
- `homeAddress`, `padLiftPrefix`, and `closedRowPadLift` use the 16 × 16
  placement with a 1,280-word reserve, 12 pad blocks, lane copies through
  block 87, and block copies after that. They lift all 15 directions of a
  closed second-tree row at fixed final fold when the opening uses at least
  88 blocks. The lift fixes the opened second-tree rows and the entire
  folded polynomial. It assumes normalized fold weights and a nonzero
  last-word pivot in the first fold. This instantiates the 15-dimensional
  coefficient-space premise from the fixed-tape work in [#1386].
- `pairedPrefix` constructs the unshifted and shifted columns within that
  prefix for up to 28 distinct opened second-tree positions. Both leave
  opened rows fixed. Their relation at the closed row is an evaluation
  identity, independent of the closed position.
- `equalClearFibre` checks exact clear-view simulation when the witness
  difference lies in the image of the pad map. `certifiedClosedFibre` checks
  the two-field-word conditional bound if the paired certificate holds for
  the entire clear view. `queryListBound` composes over a query list fixed
  given that view. With GF(2¹²⁸), the bounds are 2⁻²⁵⁶ for one specified row
  value and at most q · 2⁻²⁵⁶ for q such queries.

## Fixed-tape certificate

Let `R` be the final folded message and opened second-tree rows. Let `U`
be the remaining clear disclosures. For the paired pad maps `lo` and `hi`,
form the two matrices `U ∘ lo` and `U ∘ hi`. Denote by `d` the rank of
`U` restricted to the kernel of `R`, and by `g` the increase in rank from
stacking the second matrix under the first. The checked sufficient budget
is `d ≤ g + 13`, with 15 base directions before accounting for `U`. The
same budget applies at each closed row where the paired evaluation and
base-rank premises hold. This is the paired-rank criterion from the local
fixed-layout notes, connected here to the finite-fibre bound.

## Conditions for end-to-end zero knowledge

1. **Rust correspondence.** Identify the second-code row evaluations with
   the coefficient model, including interleaving, coset order, final
   truncation, and the opened rows. Identify the complete clear-view map
   in the actual order of binding, folding, DEEP, and query messages.
2. **Certificate coverage.** Prove that the clear-view image and paired
   rank conditions hold for each released tape. A checked-prover design
   also needs a verified correspondence between its public check and these
   conditions, and an honest-prover completeness bound for its retry
   policy. The 16 × 16 coefficient proof covers this geometry separately
   from the eight-lane cases.
3. **Merkle and Fiat–Shamir composition.** Apply the oracle hybrid to both
   trees jointly, including the public check and retries if used. Match
   the leaf and node domains, tree and position binding, and transcript
   framing to the implementation. A bound for a list fixed given the
   clear view requires that the hybrid justify this conditioning for
   adaptive queries. The [existing S′ zero-knowledge formalization]
   provides context and retains second-tree salts in its games.

The branch changes only the proof and its notes. The second-tree salt and
frozen vectors stay in place.

## Reproduce

Lean 4.30.0. Use a built mathlib project at
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. From the repository root:

```sh
deps=/path/to/mathlib/project/.lake/packages
LEAN_PATH="$(printf '%s:' "$deps"/*/.lake/build/lib/lean)" \
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true \
  crates/hinoki/docs/research/lean/SecondTreeHiding.lean
```

The file prints the axioms of its proof endpoints.

[#1386]: https://github.com/zakura-core/common/issues/1386
[fixed-pad implementation candidate]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/fixed_mask.rs#L21-L119
[`NovelBasis`]: https://github.com/zakura-core/common/blob/82058d4921a8e7af0db31355d62325f1cbe6a8a0/crates/hinoki/src/pcs/commitment.rs#L301-L366
[existing S′ zero-knowledge formalization]: https://github.com/zcash/pqzcash/pull/100
