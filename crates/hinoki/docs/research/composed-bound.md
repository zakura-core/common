# The composed soundness bound of a Hinoki proof

Two bounds for a whole proof, computed for the schedule that main derives
at `11778f57a` (after #1476 and #1477) for the 5×5 and 2×2 Bonsai payment
keys. The protocol document's error budget gives a per-round target and
says it "does not give an end-to-end bound for all rounds together";
these are that bound, with what each rests on.

- **As an interactive protocol**, one run against an honest verifier: the
  sum of every round's error, with no credit for proof of work. About
  `2^-109.5`.
- **As the non-interactive proof**, against an adversary with `T` hash
  queries: `T / 2^128 + (mu + 1) T^2 / 2^256`, where `mu` is the most
  digests a hashed point must be younger than. For a Merkle tree alone
  `mu = 2`; with Hinoki's transcripts `mu = 3`, so the bound is
  `T / 2^128 + T^2 / 2^254`.

## The schedule

Read from one proof of each size, with every work search and the BEEP
schedule printed (scratch instrumentation, not in the tree).

| Phase | Searches (5×5 / 2×2) | Work bits | Error of a round before work |
| --- | ---: | --- | --- |
| Start of the proof | 1 / 1 | 10 | |
| Pallas reductions: gate rounds of degree at most 5 over 2^126 challenges, and the projection challenges | 19 / 17 | 10 | `5 / 2^126` |
| fp64 bit sumcheck: degree 2 over a field of `(2^64 - 59)^2` | 24 / 23 | 10 | `2 / 2^128` |
| BitZ: a block of `k` coordinates | 342 / 325 | `ceil(log2(3k))`: 2 for all but two blocks (5 and 8) | `3k / 2^128` |
| Binary claim | 51 / 51 | 2 for 49 blocks, 5, 7 | `3k / 2^128` |
| Ring switch | 26 / 25 | 2 for all but one block (9) | `3k / 2^128` |
| BEEP | 20 / 20 | below | below |

BEEP, profile `6-8~14-10`, 18 bits of query work:

| | 5×5 first | 5×5 second | 2×2 first | 2×2 second |
| --- | ---: | ---: | ---: | ---: |
| Rows | 524,288 | 131,072 | 262,144 | 65,536 |
| Lane degree | 6,304 | 394 | 3,984 | 249 |
| Agreement, first fold → after the last | 57,523 → 58,207 | 7,315 → 7,595 | 32,333 → 32,781 | 4,104 → 4,208 |
| Raise a fold (the largest that keeps the queries) | 171 | 70 | 112 | 26 |
| List bound | 6,233 | 454 | 5,702 | 428 |
| Fold work | 14 | 12 | 14 | 13 |
| Exceptional fold challenges covered (`t - 1 + 2L`) | 16,384 | 4,096 | 16,384 | 8,192 |
| Batch work | 13 | 9 | 13 | 9 |
| DEEP samples a fold | 3, 3, 3, 3 | 3, 3, 3, 3 | 3, 3, 3, 3 | 3, 3, 2, 2 |
| Queries | 35 | 27 | 37 | 28 |
| Query bits at the last agreement | 111.00 | 111.01 | 111.00 | 111.03 |

The searches of one BEEP opening, in order: the first batch (13); for
each first-level fold its challenge (14) and its batch (13); the
first-level queries (18); the switch's batch (9); for each second-level
fold its challenge (12, or 13 for 2×2) and its batch (9); the last
queries (18).

## One run, no credit for work

The sum of the errors of every round. Proof of work does not appear: it
does not make an attempt less likely to succeed, it makes a new attempt
cost more.

| Term | 5×5 | 2×2 |
| --- | ---: | ---: |
| BEEP first-level queries | 2^-111.00 | 2^-111.00 |
| BEEP second-level queries | 2^-111.01 | 2^-111.03 |
| BEEP first-level folds, `4 * 2^fw / 2^128` | 2^-112.00 | 2^-112.00 |
| BEEP first-level batches, `5 * list / 2^128` | 2^-113.07 | 2^-113.20 |
| BEEP second-level folds | 2^-114.00 | 2^-113.00 |
| BEEP second-level batches | 2^-116.85 | 2^-116.94 |
| BitZ blocks | 2^-117.65 | 2^-117.70 |
| Ring switch blocks | 2^-118.80 | 2^-118.81 |
| Pallas gate rounds | 2^-119.59 | 2^-119.77 |
| Binary claim blocks | 2^-119.74 | 2^-119.74 |
| fp64 bit sumcheck rounds | 2^-122.42 | 2^-122.48 |
| Trace packing, two rounds | 2^-127.00 | 2^-127.00 |
| fp64 column mix | 2^-128.00 | 2^-128.00 |
| DEEP samples, binding points, pins | below 2^-129 each | below 2^-129 each |
| **Sum** | **2^-109.47** | **2^-109.43** |

The opening is 99% of the sum and its two query stages 69%. The block
terms take `3k` at the largest `k` its work bits allow, so they are upper
bounds.

## An adversary with `T` hash queries

In the random-oracle model every new attempt at a round costs an oracle
answer, and it succeeds on at most that round's fraction of answers after
its work check:

| Round | Fraction after work |
| --- | ---: |
| BEEP fold | 2^-128.00 |
| Trace packing; fp64 column mix (no work check) | 2^-128.00 |
| BEEP batches | 2^-128.2 to 2^-128.5 |
| BitZ, binary claim, ring switch blocks | at most 2^-128.4 |
| BEEP queries | 2^-129 |
| Pallas gate rounds | 2^-133.7 |

The largest is `1 / (2^64 - 59)^2 = 2^-128 (1 + 2^-57)`, the fp64 column
mix. So

```text
Pr[a false statement is accepted]  <=  T / 2^128  +  T (mu + (mu + 1) T) / 2^256 .
```

The first term is the rounds: `T` asks, each charged the fraction of the
point it asks, at most the largest. There is no factor for the number of
rounds.

The second is the hash: two asked points with one digest, or an opening
that is not of the tree as it stood when its root was fixed. It is
`MerkleOracle.cleanBound`. Each new answer must miss every digest already
answered and every digest an asked point mentions, and `mu` bounds how
many one point mentions, so after `T` asks there are up to
`mu + (mu + 1) T` values to miss.

### `mu` for Hinoki

`mu` is not the number of digest-sized strings inside a hashed point. In
`MerkleOracle`, `mentions` is a function the caller supplies, and the
argument uses only the values a point must be younger than. Everything
else a point holds (opened rows, sibling hashes, public inputs, earlier
challenges fed back) can be left out of `mentions` and costs nothing.

What a point has to mention, by the kind of point:

| Hashed point | Must mention | Count |
| --- | --- | ---: |
| Tree leaf | nothing | 0 |
| Tree node | its two children | 2 |
| Output block of a challenge, `(d, index)` | the transcript digest `d` it expands | 1 |
| Work hash, `(d, bits, nonce)` | the transcript digest `d` | 1 |
| Proof transcript, any prefix | the commitment root | 1 |
| Reduction and ring switch transcripts, any prefix | the context, the root, the reduction digest | 3 |
| BEEP opening transcript, any prefix | the root, the context, the second level's root | 3 |
| BEEP binding transcript | the root | 1 |

The reasons: a root has to be mentioned for the moment it is fixed to be
defined (`extraction`'s `rooted`). A digest `d` has to be mentioned by
the point that expands it or searches work on it, so that a transcript
hashed later cannot land on a `d` already expanded. A context and a
reduction digest are the only things that tie one transcript to the one
before it, so the later transcript has to be younger than they are. A
Hinoki transcript is one running BLAKE2s state and a challenge hashes
the whole prefix, so a prefix carries its own history and needs no
mention of an earlier state.

So `mu = 3`, and the hash term is about `4 T^2 / 2^256`:

| `T` | Rounds, `T / 2^128` | Hash, `mu = 3` | Bound |
| ---: | ---: | ---: | ---: |
| 2^64 | 2^-64 | 2^-126.0 | 2^-64.0 |
| 2^80 | 2^-48 | 2^-94.0 | 2^-48.0 |
| 2^100 | 2^-28 | 2^-54.0 | 2^-28.0 |
| 2^120 | 2^-8 | 2^-14.0 | 2^-8.0 |
| 2^126 | 2^-2 | 2^-2.0 | 2^-1.0 |

The two terms cross at `T = 2^128 / (mu + 1) = 2^126`. The Lean
instances on this branch (`joins/BeepSound`, `joins/RootInstances`) are
stated with `mu = 2`, a tree alone; with the transcripts counted they
should be read with `mu = 3`, which moves the hash term by a factor of
4/3.

This count is the same whether or not the opening absorbs its sibling
hashes or its opened rows: neither is in the table. An earlier version
of this note counted the first tree's siblings (up to 490 for the 5×5
key) and gave `T^2 / 2^247`. That is the bound for the reading in which
every digest a point carries is mentioned, which is safe and not
needed. PR #1511 stops absorbing the siblings; it removes a
variable-length absorb of data the transcript never needed, and it does
not change this bound.

**Not checked in Lean:** that `mentions` as tabled is a function of the
point. It is, if a point parses one way: the personalization and the
BLAKE2 parameters tell the kinds of point apart, the domain label tells
the transcripts apart, and every absorb carries a marker and its length.
The instance columns are framed by length and not by count, but a
column header is 8 bytes and the root 32, so the root's frame is still
found. Nor is the step checked that a transcript tied to its parent only
by a context inherits the parent's state.

## What it rests on

**Checked in Lean** (`lean/` beside this file; `./check.sh`):

- The composition step, for any set of oracle points with a fraction
  each: the tapes on which some asked point gets an error are at most the
  sum of the fractions of the points first asked, hence `T` times the
  largest (`OracleRounds.oracleCost`, `oracleMax`); also when a work word
  and its challenge are asked apart, in either order (`OracleSides`).
- The hash term: collisions at most `T^2 / H`, and every accepted opening
  a path of the tree as the memo held it when the root was fixed, except
  on `T (mu + (mu + 1) T) / H` (`MerkleOracle`). The value of `mu` for the
  deployed transcript is read from the code, not derived in Lean.
- The BEEP opening from a false claim to the verifier's last check, with
  commitments that fix only some rows — but at the schedule before #1476:
  a raise of 64 rows and 15 bits on the first level, none and 17 bits on
  the second, six and five DEEP samples.

**Taken from the code's own rules and the papers they cite, not checked
here:**

- The opening's schedule on main. The count of challenges a raised fold
  can succeed for is the inequality the Lean files prove (the 171-row,
  14-bit case is their certificate `tight`). The three DEEP samples are
  not: the Lean argument separates the lists of every challenge at once,
  which needs six samples, and three suffice only with the count of
  exceptional fold challenges of Dao, Kominers and Thaler (ePrint
  2026/2056, Theorem 4.4 and Corollary 6.6) and BEEP Theorem 3.4 part 2
  (ePrint 2026/2930).
- The fraction of every round outside the opening: the Pallas
  reductions, the fp64 bit sumcheck, BitZ, the binary claim, the ring
  switch and trace packing.

**Assumed:**

- BLAKE2s with its personalization tags is a random oracle.
- The earlier reductions are about the message the opening binds. The
  protocol document lists tying that message to the root as open.

## No slack

Several fractions are exactly at the target: a BEEP fold is `2^fw / 2^128`
with `fw` bits of work, and the queries deliver 111.00 bits of the 111
asked, because the raise is the largest that keeps the query count. If a
round's true error were larger than its rule says, the first term would
be `T` times that round's true fraction. There is no margin to absorb it.

The Pallas rounds are at `2^-133.7` only with the 10 bits of work the
shared constant `WORK_BITS` gives them: over 2^126 challenges a round of
degree 5 is `2^-123.7` on its own and needs 5 bits to reach the target.
Nothing in the code ties the constant to the challenge set.

## Where the proof of work is

Expected hashes of a 5×5 proof: the two query searches 524,288 (75%), the
opening's folds and batches 125,440 (18%), the 44 searches at the fixed
10 bits 45,056 (6%), everything else about 2,600.

Each query stage is held to 129 bits so that the two sum to 128. In the
second bound above a stage is one round and needs 128 on its own; 17 bits
of query work would then do at the same query counts, which is 262,144
hashes fewer (38% of a proof's work). Under the 129-bit accounting there
is no bit to spare: the raise has spent it. See issue #1446.
