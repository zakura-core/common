# Second-tree hiding for fixed BEEP pad placement

This checkpoint covers the fixed 16 × 16 placement from [#1386] and the
[fixed-pad implementation candidate]. It proves an exact coefficient-space
lift in the interleaved second-code model and a conditional hiding bound on
a fixed clear transcript. An end-to-end result for the unsalted second tree
still requires the full transcript argument.

## Checked results

- `normalizerNonzero`, `novelDegree`, and `degreePrefixSpan` model the
  recurrence in [`NovelBasis`] and prove that its first 88 entries span all
  polynomials of degree below 88. The independence premise ranges over
  the finite prefix used by the code. `binaryPrefixIndependent` discharges
  it from a linearly independent set of coordinates over GF(2), and
  `binaryBasis128` checks that such a prefix exists in GF(2¹²⁸).
- `homeAddress`, `padLiftPrefix`, and `closedRowPadLift` use the 16 × 16
  placement with a 1,280-word reserve, 12 pad blocks, lane copies through
  block 87, and block copies after that. They lift all 15 directions of a
  closed second-tree row at fixed final fold when the opening uses at least
  88 blocks. The lift fixes the opened second-tree rows and the entire
  folded polynomial. It assumes normalized fold weights and a nonzero
  last-word pivot in the first fold. This instantiates the 15-dimensional
  coefficient-space premise from the fixed-tape work in [#1386].
- `evalContractStage`, `cosetButterfliesEval`, and `interleavedRowEval`
  check the scalar algebra of the [commitment encoder and row evaluator].
  The highest basis factor is constant in each half of a coset and differs
  by one across the halves. The butterfly output for a physical row and
  lane is the same evaluation as the opened-row dot product.
  `rowOffsetInjective` checks distinct positions in the encoded domain, and
  `stageTwiddleEval` checks the split between an offset shift and twiddles.
- `closedRowEncoderLift` transports the 16 × 16 pad lift to the model's
  integer Merkle leaf indices and coefficient-major lane layout. It covers
  second-code coefficient counts of 128 or more, preserving the first 88
  basis entries as the code widens. The lift fixes every coefficient of
  the final fold, so any serialized prefix and its omitted suffix also
  stay fixed. The same layout, weight and pivot hypotheses apply, with
  fewer than 88 opened positions in this lift.
- `pairedPrefix` constructs the unshifted and shifted columns within that
  prefix for up to 28 distinct opened second-tree positions. Both leave
  opened rows fixed. Their relation at the closed row is an evaluation
  identity, independent of the closed position.
- [`SecondTreeCertificate.lean`] models the independent pad words and the
  chronological adjacent-pair folds. `rawPadEquiv` checks the bijection with
  the 3,072 raw random-word slots, including the home addresses.
  `weights16Pivot` derives the pivot
  from the first four fold challenges, assuming each is nonzero.
  `retainedPadLeafRange` identifies the unopened-row image exactly with
  the 15-dimensional kernel of the final fold. At fixed final message,
  `openedPadRowsAtFixedFinal` extends this to joint surjectivity onto
  one such kernel per row for up to 88 distinct second-tree rows.
- `physicalPairedColumns` constructs the two families of 59 polynomial
  columns on those same pad words. Each column takes a direction in the
  final-fold kernel. `physicalPairedCertificate` proves that one rank
  inequality on the resulting matrices suffices for every unopened row
  at that tape. The theorem takes the remaining clear-view map as input.
- [`SecondTreeClearTape.lean`] defines the remaining dense BEEP field
  projection on a fixed tape. It models the initial and switch batches,
  the round-by-round DEEP weight updates and both halves of each DEEP
  query, the sumcheck coefficients, and the opened first-tree rows.
  `foldedReadSwitch` and `foldedReadFinal` connect the projection to the
  same folded coefficients used by the rank certificate.
  `clearPadRank` specializes the rank implication to this projection.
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

### Rank check on the fixed-mask prover

The paired column stack now includes the 1,200 reserved-word directions
as pairs with a zero lower column. Lean proves that their first-folded
message is zero, so adjoining them preserves the shift identity at every
second-tree row. `witnessedRankGain` also checks the implication from
explicit kernel columns with a left inverse to a lower bound on the rank
increment.

Let `N` count the remaining field coordinates and `s` count the terminal
DEEP points. `terminalPairEval` identifies the interpolated value of each
last-round pair with an evaluation of the final message.
`terminalRankCeiling` proves that these give `s` independent linear
relations once the final message is fixed, even when point coordinates
repeat. `clearAugmentedRank` uses `N − s` as an upper bound on both the
restricted clear rank and the lower-column rank. If the two matrices
stack to rank `h`, the residual rank at every unopened row is at least
`15 + h − 2(N − s)`.

The dense replay now follows the [sumcheck and DEEP updates] through all
eight rounds. `denseSumcheckStep` derives the pre-batch claim from the
constant, quadratic and entering claim. `denseBatchStep` and
`replayClaimDense` carry that identity through the DEEP batches and the
switch batch, including the folded readings from the opened first-tree
rows. On directions killed by a fold, `pulseSumcheckKernel` gives the
coordinate change from the current constant and quadratic to the
preceding pre-batch claim and the quadratic. It requires the incoming
batch offset to be fixed and the fold and effective batch multipliers
to be nonzero.

The [fixed-mask weight extension] adds each occupied data weight at
the corresponding pad home. `statementPadTargetFixed` proves that this
keeps the statement target fixed for every modeled pad variation.
`terminalSumcheckRankCeiling` then subtracts one more independent
relation for the final pre-batch claim. Its coefficient on the last
constant is one, and that coordinate is outside the terminal DEEP
relations. For tapes with the modeled extended weights,
`clearAugmentedRankAtFixedStatement` tightens the residual lower bound
to `15 + h − 2(N − s − 1)` under the same column hypotheses and the
layout's capacity for copied pads.

The research-only checker ran the [pinned BEEP loop] on six independently
padded synthetic openings, two at each size. It records linear weights
and verifier-derived challenge and query coordinates in memory, and
prints only ranks and counts. Every opening passed the salted verifier.

| Synthetic data words | Second queries | N | s | Lower rank | Stacked rank | Residual lower bound from stacked rank |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 60,599 | 28 | 698 | 5 | 692 | 1,379 | 8 |
| 98,975 | 27 | 668 | 5 | 662 | 1,319 | 8 |
| 62,464 | 28 | 714 | 5 | 708 | 1,411 | 8 |

The rank computations use Rust field operations and Gaussian elimination.
The Lean theorem checks the implication from those ranks in the model.
The experiment gives concrete checks on the sampled tapes. A uniform or
probabilistic guarantee still needs a rank lower bound for the allowed
query geometries and field challenges, plus correspondence to the actual
tape distribution.

The model of the [pinned BEEP loop] puts the first-tree binding pins
and full opened rows, both sumcheck coefficients and DEEP evaluations,
and the switch pins in `U`. The dense weight vector at a fold includes
the earlier batching updates. The index set identifies field sites,
so a replay proof must connect those sites to the Rust wire order.
Any witness-dependent clear fields from the surrounding prover need to
be included at the boundary where these BEEP fields are composed with
the rest of the proof. Hashes, work searches, and the derivation of the
fixed challenges are handled by the transcript argument.

The [trace refinement PR] provides a point of comparison for the field
order and concrete values in supplied traces. The [existing S′
zero-knowledge formalization] gives a checked-prover proof under its
stated hypotheses and keeps the second-tree salts in its games. The
paired inequality is an additional obligation for this argument.

### Rank growth at a fresh field point

[`SecondTreeRankGrowth.lean`] checks one step toward the stacked rank
threshold. It derives the exact leading-coefficient ratio for paired
columns related by multiplication by X and read with a low-bit offset.
It also shows that a linear combination inherits the ratio of its
highest-degree column. Each lane of the 59-column family has at least
29 leading indices of each parity when at most 28 rows are opened.

[`SecondTreeBinaryRatios.lean`] checks the 11 normalizers and the 24
nonempty carry comparisons in the low-bit-first 128-bit word model.
The computation reduces in the Lean kernel. The transfer to field
operations uses the explicit word-model premise. The [existing binary
field formalization] provides a reference for that correspondence.
For offset widths one through four, the even indices have a common
leading ratio and every odd ratio differs from it. The odd ratios
may differ from one another.

Once earlier field observations are fixed, a nonzero direction in each
class yields a paired determinant on their kernel. Under the leading
term and dimension hypotheses, `binaryPairedFieldGrowth` proves that
the two evaluations add two ranks except at at most 2,814 field points.
This uses degree at most 1,407 for each evaluation polynomial and
allows the exception set to depend on the earlier observations. For
one fresh uniform field element in the ideal experiment this bounds
the local failure probability by 2,814 / 2¹²⁸. `idealBadTapesCard`
sums the conditional bounds over a uniform ideal tape even when the
exception set at each step is chosen from the earlier draws.

### Discrete query rows and ideal sampling

[`SecondTreeQueryGrouping.lean`] checks the low-bit decomposition of a
novel-basis evaluation. Adjacent child positions share all higher
subspace factors. Their current factors differ by one. When both
children are queried, `groupedPairKernel` proves that one retained child
and the carried fold give the same linear constraints as the two
children. `groupedTapeCarry` specializes the carry to the adjacent
folds in the dense tape projection. At depth `d` there are at most
`queries.card / 2^d` carried positions.

On the 16-dimensional space of lanes at one position, any proper subset
of lanes contributes one rank per lane at fixed final fold if all final
fold weights are nonzero. The full set contributes 15 ranks.
`retainedPadOpenLanesRank` transports the proper-subset result to a
second-tree row outside the retained view when the four final challenges
avoid zero and one. The joint lift gives 15 ranks per distinct
second-tree row at fixed final message, within the 88-row budget and
under the layout and first-fold premises above.

`firstQueryFoldReading` matches the lane dot product used in the
[switch query batch] to the folded message evaluation at the same
position. Opening a complete prefix of second-tree rows determines the
folded first-tree query readings in its corresponding prefix.
`firstTwoRowFoldedQuery` gives an individual relation for each of
second-tree positions 0 and 1. Opening row `q` fixes the folded switch
reading at `16*q + lane` for every lane. The relation also holds on
the kernel of the retained pad view. These relations concern the
folded readings. The first-tree openings disclose the full rows.

`groupedReadAtParent` identifies a grouped upper evaluation with an
ordinary novel-basis evaluation after mapping the higher coordinates
through the low-span subspace polynomial. Distinct parent positions
stay distinct under the basis-independence premise. The resulting
interpolation proof, `groupedPrefixSurjective`, gives one independent
reading per selected parent for a single family on a free coefficient
prefix of sufficient length.

[`SecondTreeQuerySampling.lean`] models the mask and duplicate
rejection in the [pinned position sampler]. With independent uniform
128-bit words and a domain of size `2^log` that fits the machine word,
the mask gives a uniform position. For a fixed draw cap, any two sets of
the requested size occur on equally many raw word tapes. Conditional
on completing within the cap, the accepted set is uniform. The proof
counts unused suffixes and separates the mask from the finite tape
model. The pinned Rust loop draws until it has enough positions.

The joint rank of the grouped first-tree constraints on the paired
pad columns remains open. The field-growth step also needs the phase
correspondence and the remaining sumcheck ranks. The ideal sampler law
requires a separate transcript argument to apply to the adaptive
Fiat–Shamir draws.

## Conditions for end-to-end zero knowledge

1. **Rust correspondence.** The scalar field model now covers the
   second-code evaluation algebra, interleaving, coset order and fixed
   final coefficients. Transfer that result to the Rust paths, including
   the field representation, batched and fused kernels, row reconstruction
   and serialization. Match the dense clear-view projection to the field
   sites and tape extracted from Rust, including the deferred verifier
   path. The [trace refinement PR] relates accepted captures to its
   specification and can help align those stages.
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
   adaptive queries.

The branch changes only the proof and its notes.

## Reproduce

Lean 4.30.0. Use a built mathlib project at
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. From the repository root:

```sh
deps=/path/to/mathlib/project/.lake/packages
proof_dir="$PWD/crates/hinoki/docs/research/lean"
proof_build="$(mktemp -d)"
export LEAN_PATH="$proof_build:$(printf '%s:' "$deps"/*/.lake/build/lib/lean)"
lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
  -o "$proof_build/SecondTreeHiding.olean" "$proof_dir/SecondTreeHiding.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_build/SecondTreeCertificate.olean" "$proof_dir/SecondTreeCertificate.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_build/SecondTreeClearTape.olean" "$proof_dir/SecondTreeClearTape.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    -o "$proof_build/SecondTreeRankGrowth.olean" "$proof_dir/SecondTreeRankGrowth.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    "$proof_dir/SecondTreeBinaryRatios.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    "$proof_dir/SecondTreeQueryGrouping.lean" &&
  lean +leanprover/lean4:v4.30.0 -DwarningAsError=true --root="$proof_dir" \
    "$proof_dir/SecondTreeQuerySampling.lean"
```

The Lean files print the axioms of their proof endpoints. The existing Rust
commitment tests exercise direct vs. butterfly evaluation, row order and
Merkle openings:

```sh
cargo test --locked -p zakura-hinoki --lib pcs::commitment::tests
```

To rerun the synthetic rank checks, use an ARM64 or x86-64 build with
the pinned candidate commit accessible to the local Git repository.
The script exports that commit to a temporary directory and adds test-only
instrumentation to the export.

```sh
python3 crates/hinoki/docs/research/check-fixed-tape-rank.py
```


[#1386]: https://github.com/zakura-core/common/issues/1386
[fixed-pad implementation candidate]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/fixed_mask.rs#L21-L119
[`NovelBasis`]: https://github.com/zakura-core/common/blob/82058d4921a8e7af0db31355d62325f1cbe6a8a0/crates/hinoki/src/pcs/commitment.rs#L301-L366
[existing S′ zero-knowledge formalization]: https://github.com/zcash/pqzcash/pull/100
[commitment encoder and row evaluator]: https://github.com/zakura-core/common/blob/82058d4921a8e7af0db31355d62325f1cbe6a8a0/crates/hinoki/src/pcs/commitment.rs#L199-L475
[trace refinement PR]: https://github.com/zcash/pqzcash/pull/140
[`SecondTreeCertificate.lean`]: lean/SecondTreeCertificate.lean
[pinned BEEP loop]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/mod.rs#L1027-L1388
[sumcheck and DEEP updates]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/mod.rs#L1162-L1221
[fixed-mask weight extension]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/fixed_mask.rs#L123-L136
[`SecondTreeClearTape.lean`]: lean/SecondTreeClearTape.lean
[`SecondTreeRankGrowth.lean`]: lean/SecondTreeRankGrowth.lean
[`SecondTreeBinaryRatios.lean`]: lean/SecondTreeBinaryRatios.lean
[`SecondTreeQueryGrouping.lean`]: lean/SecondTreeQueryGrouping.lean
[`SecondTreeQuerySampling.lean`]: lean/SecondTreeQuerySampling.lean
[pinned position sampler]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/mod.rs#L824-L829
[switch query batch]: https://github.com/zakura-core/common/blob/c30370ef207b6ea90dc28b92373c050d792b5705/crates/hinoki/src/pcs/beep/mod.rs#L1286-L1345
[existing binary field formalization]: https://github.com/zcash/pqzcash/blob/5ad73a2126a045f1be5a8ffa5cbcca7d996a3bdd/PQZcash/Fields/Binary128.lean
