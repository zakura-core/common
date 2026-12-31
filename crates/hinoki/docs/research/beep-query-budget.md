# Joint BEEP query budget for Bonsai payments

At 18 bits of query work per level, the current rule selects 37 + 28
queries for a 2×2 Bonsai payment and 35 + 27 for a 5×5 payment. A joint
sampling budget selects the same counts at these circuit sizes, and one
fewer first-level query exceeds the modeled budget under either rule.
The two rules differ only in a band of occupied words above each step
of the current rule's first-level count. There a joint budget keeps one
first-level query fewer, which saves an estimated 590 bytes for a 2×2
payment and 625 bytes for a 5×5 payment. Keep the current schedule
until a composed soundness argument covers BEEP's adaptive transcripts
and proof of work.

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
subtotal to each level. Inside a band where the two rules differ, the
first-level term of the smaller schedule exceeds that half, so adopting
it requires justifying the joint budget. For a 2×2 payment of 62,209 to
62,464 occupied words, the first-level term at 37 queries is 0.500140
in units of the full sampling subtotal, missing the half-budget by about
0.0004 bits. For a 5×5 payment of 100,656 occupied words, the term at 35
queries is 0.558196.

## Query counts and opening size

The [Rust query-count solver](../../src/pcs/beep/mod.rs) yields a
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

The test derives both levels from the current policy. It covers the
two payment sizes and both sides of each end of the ranges in the third
table below. A small exact-rational cross-check covers the upward
rounding and equality at a power-of-two threshold. In the tables the
subtotal columns come from the exact binomial ratios, in units of
$2^{-128}$. The conservative solver selects the same counts for these
sizes. The occupied words are those of the payment keys at `019b33015`.
The wide-fold profiles use two 16× folds, inverse rate logs 6 and 8,
Johnson slack logs 14 and 10, and 3,072 pad words.

| Payment | Occupied words | Rounded prefix | Rows by level | Agreement by level |
| --- | ---: | ---: | --- | --- |
| 2×2 | 60,599 | 63,744 | 262,144 / 65,536 | 32,333 / 4,104 |
| 5×5 | 98,975 | 102,144 | 524,288 / 131,072 | 57,886 / 7,360 |

| Payment | Option | Queries | Level 1 | Level 2 | Subtotal | Expected BEEP bytes |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 2×2 | Current | 37 + 28 | 0.299488 | 0.242149 | 0.541636 | 46,299.0 |
| 2×2 | One fewer query | 36 + 28 | 2.430508 | 0.242149 | 2.672656 | 45,707.7 |
| 5×5 | Current | 35 + 27 | 0.411580 | 0.212158 | 0.623738 | 48,973.2 |
| 5×5 | One fewer query | 34 + 27 | 3.729732 | 0.212158 | 3.941890 | 48,347.3 |

One fewer first-level query exceeds the full modeled budget at both
sizes, so neither rule selects it.

Each count is a step function of the occupied words, which the layout
rounds up to complete final-fold blocks of 256 words. The two rules
agree except in the band above each step of the current rule's
first-level count.

| Payment | Occupied words | Current rule | Joint budget |
| --- | --- | --- | --- |
| 2×2 | 57,089 to 62,208 | 37 + 28 | 37 + 28 |
| 2×2 | 62,209 to 62,464 | 38 + 28 | 37 + 28 |
| 5×5 | 90,881 to 100,096 | 35 + 27 | 35 + 27 |
| 5×5 | 100,097 to 101,888 | 36 + 27 | 35 + 27 |

The payment keys are 1,609 and 1,121 occupied words below the next step
of the current rule. At 62,465 words, the 2×2 shape also needs a larger
packed domain.

A first-level row sends 16 fields and no salt. The final level sends
15 fields and one salt per row. Inside a band, the omitted first-level
row saves 256 field bytes and on average 10.44 or 11.52 Merkle siblings
at 32 bytes each. The sibling expectation sums the probability that a
subtree has no query while its parent has one. Under uniform sampling, a
subtree with $s$ leaves is empty with probability
$\binom{N-s}{q}/\binom{N}{q}$.

At the occupied sizes in the table, the compact mask counts 1,325 and
1,432 disclosed field values, including the binding evaluations in the
proof header. Each first-level query accounts for 16 of them. Both payment
sizes fit the pad count and the per-lane pad selection limit. The
length model includes the intermediate root and every nonce. It leaves
out the initial binding evaluations because the proof header carries
them outside the BEEP opening. At 18 bits per query nonce, the trial
model gives 524,288 expected query nonce trials per proof in either
schedule. Inside a band, the joint budget removes a first-level row from
the prover's opening and the verifier's authentication work.

Of those disclosed values, 699 and 838 are read after the first level. With
one fold per first-level row and one interpolation per DEEP point of the
first level's last fold, the verifier computes 739 and 876 values of the
folded message. They fit the 1,872 pads that reach it, as the mask's second
budget requires.

A change to the circuit moves a query count when it carries the occupied
words across a step. The Orchard test of the pinned payment keys also
pins both query counts of each payment, so such a change fails there.
Recompute this study when it does, and after a change to the profile.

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

Baseline run on `019b33015`, which still salted first-level rows, using
an Apple M3 Pro, macOS 14.8.9, and rustc 1.97.1. Percentiles use nearest
rank over the 30 measured samples per size.

| Payment | Proof bytes, p50 (range) | Prove p50 / p95 (ms) | Verify p50 / p95 (ms) | Query grinding p50 / p95 (ms) | All BEEP grinding p50 / p95 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2×2 | 69,312 (68,448–69,792) | 594.8 / 641.3 | 47.1 / 49.5 | 14.6 / 46.4 | 68.6 / 115.4 |
| 5×5 | 73,844 (73,140–74,292) | 988.3 / 1,205.0 | 76.0 / 111.8 | 19.8 / 54.1 | 114.6 / 181.6 |

Inside a band, the omitted first-level row is about 0.9% of the measured
median payment size. Measure proving and verification gains on the same
fixtures if a reviewed proof supports the joint budget.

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
