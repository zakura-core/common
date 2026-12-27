# Joint BEEP query budget for Bonsai payments

At 18 bits of query work per level, removing one first-level query
saves an estimated 622 bytes for a 2×2 Bonsai payment and 657 bytes for
a 5×5 payment. Both candidates fit the modeled joint sampling subtotal
and exceed the current first-level half-budget. Keep the current
schedule until a composed soundness argument covers BEEP's adaptive
transcripts and proof of work.

## Sampling model and composition

At a level with $N$ rows and at most $A$ agreeing rows, the probability
that $q$ distinct uniform queries all hit a fixed agreement set is

```text
p(N, A, q) = binom(A, q) / binom(N, q).
```

Sampling uniform indices and discarding repeats induces a uniform subset
because each next distinct index is uniform among the remaining rows.
This calculation applies after conditioning on a history that fixes the
agreement set before the queries are sampled.

For an interactive proof, suppose each level has a conditional bound
$p_i$ for the sampling error on every eligible prefix with no earlier
error. The probability that sampling first fails at level $i$ is the
expectation of this conditional probability over eligible prefixes, at
most $p_i$. Adding the two first-error probabilities gives an upper
bound of $p_1 + p_2$ without requiring independent levels. To apply this
argument to BEEP, a proof must identify the eligible prefixes and the
agreement set or account for all candidates at each such prefix. The
first query follows the intermediate commitment and its binding claims.
The batch of first-level query values enters the second level, whose
query follows the terminal message.

In an idealized fresh trial at a fixed prefix, a work check succeeds with
probability $2^{-g_i}$. If the query challenge after absorbing the nonce
is fresh and uniform conditional on the work check, then the joint
probability of valid work and a sampling error is at most $2^{-g_i}p_i$
for that trial. This factor describes work and sampling together, while
the sampling probability conditional on valid work is $p_i$. The
offline calculation adds these joint trial quantities and normalizes to
$2^{-128}$. A Fiat–Shamir reduction still needs to justify applying
that calculation over the oracle budget, including how it counts
adaptive prefixes, work trials and challenge trials across both levels.
The work domain and the nonce absorption specify the wire procedure.
The composition needs the corresponding freshness and counting argument. If a reduction bounds
the number of eligible trials per level by $T_i$ with the stated
conditional probabilities, a union bound gives a contribution of
$\sum_i T_i\,2^{-g_i}p_i$. A composed bound then adds the other terms.

The proof also needs terms for the following checks, separately from
the sampling subtotal.

| Check | What the composed proof needs to account for |
| --- | --- |
| DEEP | The list-dependent error at each set of evaluation points, including the first fold's interleaved evaluation. |
| Binding | Initial and intermediate binding evaluations, consistency with the chosen codeword, and Merkle authentication under the suite's hash assumptions. |
| Folds | The error of each fold challenge, with its own work calculation from the agreement threshold and list size. |
| Batches | The error of batching the pinned and folded claims, with the work calculation for the level whose list is used. |
| Earlier reductions | The soundness terms that transfer the circuit claim to the BEEP opening. |

The current explicit-slack rule allocates half of the modeled sampling
subtotal to each level. The smaller-proof candidates exceed that half
at level one, so adopting them requires justifying the joint budget. The
2×2 first-level term is 0.500140 in units of the full sampling subtotal,
missing the half-budget by about 0.0004 bits. The 5×5 term is 0.558196.

## Query counts and opening size

The [Rust query-count solver](../src/pcs/beep/mod.rs) yields a
conservative bound after each distinct query. The joint-budget test
uses those same bounds. It holds the second level at its current count,
rounds its contribution up to units of $2^{-128}/2^{64}$ after accounting
for query work, and chooses the first count whose rounded upper bound
fits the remainder. The shipped schedule gives each level half of the
target sampling budget. The research solver runs in tests.

```sh
cargo test --release --locked -p zakura-hinoki --lib payment_query_budget_baselines
cargo test --release --locked -p zakura-hinoki --lib distinct_query_budget_rounds_up
```

The test derives both levels from the current policy and covers the
occupied-block boundaries and the measured payment fixtures. A small
exact-rational cross-check covers the upward rounding and equality at a
power-of-two threshold. In the table below the subtotal columns come
from the exact binomial ratios, in units of $2^{-128}$. The conservative
solver selects the same counts for these fixtures. The wide-fold
profiles use two 16× folds, inverse rate logs 6 and 8, Johnson slack logs
14 and 10, and 3,072 pad words.

| Payment | Occupied words | Rounded prefix | Rows by level | Agreement by level |
| --- | ---: | ---: | --- | --- |
| 2×2 | 62,280 | 65,536 | 262,144 / 65,536 | 32,784 / 4,160 |
| 5×5 | 100,656 | 103,936 | 524,288 / 131,072 | 58,392 / 7,423 |

| Payment | Option | Queries | Level 1 | Level 2 | Subtotal | Expected BEEP bytes |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 2×2 | Current | 38 + 28 | 0.062486 | 0.354348 | 0.416835 | 48,217.1 |
| 2×2 | One fewer query | 37 + 28 | 0.500140 | 0.354348 | 0.854489 | 47,595.0 |
| 5×5 | Current | 36 + 27 | 0.062135 | 0.267165 | 0.329300 | 50,861.8 |
| 5×5 | One fewer query | 35 + 27 | 0.558196 | 0.267165 | 0.825361 | 50,205.2 |

A first-level row sends 16 fields and one salt. The final level sends
15 fields and one salt per row. An omitted first-level row saves 256
field bytes, 32 salt bytes, and on average 10.44 or 11.52 Merkle siblings
at 32 bytes each. The sibling expectation sums the probability that a
subtree has no query while its parent has one. Under uniform sampling,
a subtree with $s$ leaves is empty with probability
$\binom{N-s}{q}/\binom{N}{q}$.

The compact mask counts 1,390 and 1,495 disclosed field values for the
current schedules, including the binding evaluations in the proof
header. One fewer first-level query reduces each count by 16. Both
payment sizes fit the pad count and the per-lane pad selection limit.
The length model includes the intermediate root and every nonce. It leaves out the initial binding
evaluations because the proof header carries them outside the BEEP
opening. At 18 bits per query nonce, the trial model gives 524,288
expected query nonce trials per proof in either schedule. The candidate
removes a first-level row from the prover's opening and the verifier's
authentication work.

The query count changes across the 62,208 and 100,096 occupied-word
boundaries. At 62,465 words, the 2×2 shape also needs a larger packed
domain. Recompute the candidate budgets after changes to the occupied
prefix or profile. At 62,208 words, for example, the current rule
already selects 37 first-level queries, and subtracting one more exceeds
the joint model budget.

## Baseline measurements and follow-up

The benchmark uses a pinned key and one fixed witness per size. It warms
up once, then proves and verifies 30 times and prints the serialized
payment size and wall-clock measurements. The BEEP phase log reports
the combined query grinding time for both levels. Sample zero is the
warm-up.

```sh
HALO2_BITZ_OPENING_TIMINGS=1 RAYON_NUM_THREADS=1 \
  cargo test --release --locked -p zakura-orchard \
  --features recovery-circuit,test-device-key --lib \
  benchmark_bonsai_payment_query_budget_baseline -- --ignored --nocapture
```

Baseline run on `330b554d2` with the benchmark fixture added, using an
Apple M4 Max, macOS 26.7.3, and rustc 1.97.1. Percentiles use nearest
rank over the 30 measured samples per size.

| Payment | Proof bytes, p50 (range) | Prove p50 / p95 (ms) | Verify p50 / p95 (ms) | Query grinding p50 / p95 (ms) | All BEEP grinding p50 / p95 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2×2 | 69,968 (69,328–70,480) | 541.4 / 566.7 | 38.0 / 39.4 | 14.3 / 45.0 | 71.1 / 106.3 |
| 5×5 | 74,532 (73,892–75,108) | 860.3 / 949.1 | 59.5 / 61.7 | 16.9 / 54.0 | 110.7 / 197.9 |

The candidate savings amount to about 0.9% of the measured median
payment size. Measure proving and verification gains on the same
fixtures if a reviewed proof supports the query reduction.

A future implementation would derive the schedule from the public
profile and occupied words, version the derivation in the opening frame
and key digest, and update the proof-length checks and the pinned
payment keys together. A proof made for a new schedule needs a matching
verifier and key pin. Before adoption, compare serialized size, proving
p50/p95, query grinding, and verification on the same fixtures. Test
occupied-length boundaries, wrong profiles, altered nonces, malformed
proofs, cross-profile rejection, and the Recovery and device key pins.

See the [protocol error budget](piop.md#error-budget) and
[issue #1155](https://github.com/zakura-core/common/issues/1155).
