# Fold work with a raised agreement, for the 5×5 Bonsai payment

A fold of the first BEEP level of a 5×5 payment does 15 bits of proof of
work where one agreement threshold for the level needs 19. Each of the
level's four folds asks 64 more agreeing rows of its output than of its
input, and the 35 first-level queries are counted at the agreement after
the last fold. The proof has the same bytes and query counts as before;
the key digest changes. The bound behind the 15 bits is argued in
[issue #1433](https://github.com/zakura-core/common/issues/1433) and is
not yet reviewed as part of a composed soundness argument: see
[What the rule rests on](#what-the-rule-rests-on).

## The rule

`Policy::security` takes the level's rows $N$, its agreement $A$ and its
list bound $L$ from the finite Johnson bound, as before. With a raise of
$s$ rows a fold, fold $j$ of the first level asks $A + js$ agreeing rows
of its output.

Suppose a fold's input has no codeword of the list within its threshold,
so that the rows agreeing at both ends of a line of candidates number at
most $M \le A_j - 1$. Each remaining row agrees for at most one
challenge. If $k$ challenges succeed against the raised threshold, then

```text
k (A_j + s) <= N + (k - 1) M,   so   k (s + 1) <= N - A_j + 1.
```

The bound is largest at the first fold. The fold's work is

```text
fold_work = ceil(log2(floor((N - A + 1) / (s + 1)) + 2 L)),
```

which with $s = 0$ is the rule for one threshold,
`ceil(log2(N - A + 1 + 2 L))`. The queries are those of
`distinct_queries(N, A + 4 s, 129 - query_work)`.

The second level keeps one threshold. The raise is the `fold_raise`
field of a key's `OpeningProfile`. Key generation fails if the ladder has
no Johnson slacks, or if the raise would take more queries than one
threshold does, since the bound is argued at a fixed query count.

## Numbers

Profile `6-8~14-10`, 18 bits of query work, $s = 64$.

| | Fixture of the issue | 5×5 key at `865875fef` |
| --- | ---: | ---: |
| Occupied words | 98,975 | 97,537 to 97,792 |
| Lane degree | 6,384 | 6,304 |
| Rows $N$ | 524,288 | 524,288 |
| Agreement $A$, first and last fold | 57,886 → 58,142 | 57,523 → 57,779 |
| List bound $L$ | 6,340 | 6,233 |
| Challenges that can succeed | 7,175 | 7,181 |
| With $2L$ | 19,855 | 19,647 |
| Fold work, before → after | 19 → 15 | 19 → 15 |
| First-level queries | 35 | 35 |

The key's column is computed from its lane degree, which is the same
for every count of occupied words in the range given. The test `keys_match_the_pinned_digests` pins the key's query
counts and fold work, so a circuit change that moves either fails there.

The largest raise that keeps 35 queries is 80 rows a fold at the
fixture's size and 171 at the key's. A size within 256 rows of agreement
of the next query, such as 99,500 occupied words, does not fit 64 rows,
and a key of that size is refused.

Expected nonce trials of the four first-level folds fall from 2,097,152
to 131,072. The four second-level folds (17 bits each, 524,288 trials)
and the two query searches (18 bits each, 524,288 trials) are unchanged
and are then the larger part.

## Binding

The raise is absorbed into the key digest and into the opening's
transcript after the occupied words, under the tag
`Halo2 BEEP fold agreement raise v1`, only when it is not zero. A key
without a raise has the digest and transcripts it had. The work bits are
already part of each nonce's seed. A proof made with one raise does not
verify with another or with none.

A stored device key has no field for a raise, and
`HinokiKey::into_device` refuses a key that has one.

## What the rule rests on

`crates/hinoki/docs/research/lean/Fold15.lean` on the branch
`research/hinoki-fold15` proves, for the fixture's size, the counting
bound above, the separation of six DEEP samples, the finite list bound,
the seven-weight batch composed with a fold, and the accounting of one
fresh 15-bit work check. By its own scope note it does not cover:

- the key's size (the file fixes lane degree 6,384, agreement 57,886 and
  list 6,340);
- that the Rust field, normalizers, zero padding, row order and encoders
  implement the modeled maps, and that each fold's output is the next
  one's input;
- carrying the raised thresholds through the switch to the second tree
  and into the first-tree query check;
- composition under adaptive Fiat–Shamir queries
  ([issue #1155](https://github.com/zakura-core/common/issues/1155)).

The 2×2 payment, the key switch and the Recovery keys keep one threshold
until their sizes are worked out. By the same inequality the 2×2 key
would reach 14 bits from 18, and the second levels 12 bits from 17 and
16; none of these is argued in the file.
