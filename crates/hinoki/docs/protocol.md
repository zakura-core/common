# Hinoki

Hinoki proves Pallas circuits with a packed bit witness, [BitZ][bitz] and
[BEEP][beep]. The [protocol flow](research/piop.md) gives the message order and encodings.

## 1. Proof at a glance

Let $F_p$ be the Pallas base field, with $p$ a 255-bit prime,
$q = 2^{64} - 59$ the fp64 prime, and $`B = \mathbb{F}_{2^{128}}`$ the binary
field.

Pallas handles the circuit equations. The bit sumcheck runs over
$`\mathbb{F}_{q^2}`$ in the basis $(1,u)$ with $u^2=2$. Hinoki commits to
the packed witness and opens it over $B$.

| Stage | What the verifier carries forward |
| --- | --- |
| [Witness commitment](research/piop.md#instance-proof-layout-and-circuit-transcript) | A Merkle root, mixer seed and two binding evaluations of the masked message. |
| [Pallas and fp64](research/piop.md#pallas-and-fp64-messages) | A masked Pallas claim, bounded bridge sums and the terminal claim of the fp64 bit sumcheck. |
| [BitZ and GKR](research/piop.md#bitz-reduction-stream) | Integer folds, prime fingerprints and fp64 recomposition reduce to a binary claim on witness and pad bits. |
| [Optional binary circuit](research/piop.md#binary-gate-messages) | The verifier batches the binary circuit claim with the GKR claim. |
| [Opening sumcheck and ring switching](research/piop.md#ring-switch-messages) | One packed inner product $\sum_i q_i M_i = t$ over $B$. |
| [BEEP](research/piop.md#beep-messages) | The verifier checks the packed claim against the witness commitment. |

[Interactive protocol flow diagram](research/piop.md#interactive-protocol-flow-diagram)

## 2. Key generation and witness synthesis

[Key generation](../src/proof/keygen.rs) runs `configure` and uses the
[Halo 2 backend](../../halo2_proofs/src/plonk/backend.rs) to assemble the
circuit layout. Hinoki compiles that layout into a `Relation`
with Pallas equations, products, lookups, public input bindings and a recipe
for deriving witness slots. Copies share a value. By default the compiler
[inlines eligible private advice](../src/circuit/layout/inlining.rs), limiting
each rewritten gate to degree six and 64 expanded terms.

The [instance shape](../src/instance.rs) fixes each column's length,
including trailing zeros, and the allowed values of each cell.
`circuit_digest()` identifies the compiled relation. `key_digest()` also binds
the application domain, witness grid, BEEP policy and sumcheck work threshold.
[`into_verifier()`](../src/proof/verifier.rs) drops the witness program and keeps both digests.

A `Slot { bit, width }` starts at bit $u$ and holds $w$ bits. Its Pallas value
is $\sum_{k=0}^{w-1} 2^k b_{u+k} \pmod p$. For instance, $(1, 1, 0, 1)$ in
increasing index order encodes 11.

A width of $w$ bounds the encoded integer below $2^w$. A circuit can set a
width for a whole column with `ConstraintSystem::require_advice_width`. Copies
inherit that bound, including public inputs. Other widths come from range
gates, lookups, public inputs and binary bindings. A 255-bit value bound to
binary wires also gets a comparison against $p$ to enforce a canonical encoding.

For each proof the [circuit prover](../src/proof/prover.rs) collects the
advice cells that the relation reads, runs the recipe and packs the resulting
values and any binary trace into the key's bit grid.

The `unstable-hinoki` feature in [Halo 2](../../halo2_proofs/src/plonk.rs)
exposes the backend for key generation and synthesis. Hinoki's
`device-prover` feature enables a low-memory prover with the same proof
format.

## 3. Packing and commitment

Write $b_a \in \{0, 1\}$ for the bit at Boolean address $a \in \{0, 1\}^m$. For
a field $T$ used in the proof, its multilinear extension is

```math
\mathrm{W}_T(x) = \sum_{a \in \{0,1\}^m} b_a \, \mathrm{eq}_T(x, a),
\qquad
\mathrm{eq}_T(x, a) = \prod_{k=0}^{m-1}
\begin{cases}
1 - x_k & \text{if } a_k = 0 \\
x_k & \text{if } a_k = 1
\end{cases}.
```

The prover packs 128 consecutive bits into each word of $B$. In the
[binary field](../src/binary_field.rs), $\beta_j$ is $X^j$ modulo
$X^{128}+X^7+X^2+X+1$. The packed word is
$M_i = \sum_{j=0}^{127} b_{128i+j} \, \beta_j$. The grid includes the bit pads
for the arithmetic reductions.

The [commitment](../src/pcs/mod.rs) keeps the words through the last pad,
drops unused grid padding and appends masks for GKR, any binary circuit, the
opening sumcheck and ring switching. Call this data vector $M$ and its
length `data_words`. The [compact mask](../src/pcs/beep/compact_mask.rs)
mixes in random pads and extends $M$ to a power of two. BEEP encodes the
resulting vector $\widetilde M$.

The first encoding interleaves $\widetilde M$ into 16 lanes. Each lane
holds a polynomial in the additive FFT basis. At rate $\rho$, a message of
$N$ words yields $N/\rho$ field symbols in $N/(16\rho)$ rows. The prover
hashes each row with BLAKE2s-256 and sends the Merkle root $R_0$. The first
tree has unsalted leaves. After four folds, the prover builds the second
tree with a 32-byte salt per leaf drawn from a [keyed stream](research/piop.md#hash-domains-and-byte-streams).

A separate [binding transcript](../src/pcs/beep/mod.rs) absorbs $R_0$, the
six-byte policy frame, the number of data words in $M$ and the mixer seed.
It gives two evaluation points. The prover sends the seed and both evaluations
of $\widetilde M$ before the first circuit challenge. BEEP authenticates them
along with the packed claim.

## 4. Circuit checks

### 4.1 Pallas circuit reduction

The verifier batches the Pallas equations with transcript challenges. A
multiplication constraint $xy = z$ contributes the product $xy$ and a linear
term $-z$. The gate sumcheck reduces batched products to evaluations of their
factors. The [split Sinsemilla lookup](../src/circuit/relation/split_lookup.rs)
uses factored Pallas equations with shared point selections. The Pallas masks
also cover these lookup messages. For fewer than four terminal products,
each committed multiplication triple gets its own sacrifice check.
Otherwise one sumcheck and a single sacrifice check cover the batch.

The reduction leaves a claim about a weighted sum of witness-slot values. The
bit sumcheck of the next section projects the slot weights to bit positions and
carries mask corrections into the opening.

[Bit sumcheck](../src/proof/reductions/bit_sumcheck.rs)

### 4.2 Masked fp64 bit sumcheck

Hinoki runs the bit sumcheck in $`\mathbb{F}_{q^2}`$. To link it to the
Pallas claim, the prover splits each slot weight $w_i$ into 13 digits in base
$D_b = 2^{20}$. The value $x_i$ uses only the digits its slot needs. Write
$w_{i,h}$ and $x_{i,l}$ for the digits, extending with zeros.

```math
S_k = \sum_i \sum_{h+l=k} w_{i,h} \, x_{i,l},
\qquad
\sum_i w_i x_i = \sum_k D_b^k S_k \quad \text{in } F_p.
```

If the slots contain $n$ digits in total, each $S_k$ is at most
$n(D_b-1)^2$. Key generation takes the bit length of this bound (at least
one) and rejects widths above 63. The prover XORs each of the 25 sums with a
committed pad of that width and sends it in eight bytes. The verifier rejects
masked sums with bits above the bound's width.

The verifier absorbs the masked sums and samples coefficients in
$`\mathbb{F}_{q^2}`$ to batch them. The additively masked bit sumcheck reduces
the batch to an evaluation of the bit table at an extension-field point.
The opening checks both the Pallas recomposition and this terminal claim,
including their pad corrections.

[Masked bit sumcheck](../src/proof/reductions/fp64_bit_sumcheck.rs)

### 4.3 Binary hash checks

A circuit can supply binary gates and bind intervals of bits to Halo 2 cells.
For example, the [shielded circuits](../../orchard/src/circuit/halo2/pq_shielded)
use BLAKE2s-256 for note membership. Each pool defines its leaf encoding,
personalization and parent layers, counted from the bottom up.

| Pool | Tag | Leaf fields in order | Leaf bytes | Parent layers |
| --- | --- | --- | ---: | --- |
| Ironwood | `ZcashIRW` | `cmx`, `rho` | 64 | 0–31 |
| Orchard | `ZcashORC` | `cmx`, `rho`, `epk`, ciphertext prefix | 148 | 0–26 |
| Sapling | `ZcashSAP` | `cmu`, `epk`, ciphertext prefix | 116 | 0–26 |

For Ironwood, the Pallas circuit recomputes the note commitment coordinate
`cmx` and uses the note's `rho`. The closed Orchard and Sapling pools include
the 32-byte ephemeral key `epk` and the first 52 bytes of the note ciphertext.
Their current tree depth of 27 is a cost model assumption.

All three trees use the deterministic salt `LE32(layer) || LE32(position)`.
A leaf uses layer 255 and its original commitment position, counting dummy
outputs. A parent uses the position of its leftmost leaf. At parent layer
$l$ the circuit clears the low $l+1$ bits of the position used for routing.

The tree fills from the left. A parent hashes the left digest alone (32 bytes)
or both digests in order (64 bytes), each in a single final compression.
The [hash gadget](../../halo2_gadgets/src/utilities/hinoki/blake2b_binary.rs)
selects the byte counter and zero padding together. A right child always
requires a left sibling. An empty tree has no anchor.

For Ironwood, the binary circuit binds each computed root as three
little-endian 96-bit limbs, with 32 zero bits at the top of the last limb.
The Pallas circuit compares the root with the public anchor for each
nonzero input. This anchor authenticates notes. The root $R_0$ authenticates
the prover's packed witness.

[Ironwood tree](../../orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/tree.rs) · [Closed pools](../../orchard/src/circuit/halo2/pq_shielded/gadget/static_tree.rs) · [Hash bindings](../../orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/proof/binary.rs)

In the [separated layout](../src/circuit/relation/separated_binary.rs),
selected wrapping additions use Pallas equations. Binary-only columns share
the commitment but skip the arithmetic bit sumcheck and row folds. The
binary opening checks the bound bits against the corresponding Pallas cells.

## 5. Integer folds, fingerprints, and GKR

With $2^r$ rows, write $b_{i,j} = b_{i + 2^r j}$. The fp64 bit sumcheck
reads the original witness with zeros at the arithmetic pad positions and
outside the arithmetic prefix. The first $r$ coordinates of its point
give row weights $a_i$. The rest give column weights $c_j$.

The evaluation is $\sum_j c_j \sum_i a_i \, b_{i,j}$. Each column's bits
select which row weights to add. The [opening](../src/proof/mod.rs) scales
the column weights by the bit sumcheck's terminal weight.

### 5.1 fp64 coordinates

The fp64 opening lifts the two base-field coordinates of each row weight $a_i$
to integers. For each arithmetic column $j$ and coordinate $k$, the fold is
$s_{j,k} = \sum_i d_{i,k} \, b_{i,j}$, where $d_{i,k}$ is the lifted
coordinate. Modulo $q$, the two folds of a column are the coordinates of
$\sum_i a_i \, b_{i,j}$. The prover sends these **row folds** XORed with
committed pads. These sums come from the evaluation point. The bridge sums
$S_k$ came from the slot and weight digits before the bit sumcheck.

### 5.2 Prime fingerprints and product checks

Recombining the bridge sums gives the claimed Pallas weighted sum, including
the corrections for the Pallas masks. The prover lifts that congruence to a
bounded integer equality of the form $U - V = kp$, where $p$ is the Pallas
modulus and $k$ is the quotient. It binds the masked quotient. The transcript
then samples three distinct 64-bit primes. A false residual must vanish modulo
all three to pass. The prover sends a masked quotient per prime and one for
each fp64 coordinate congruence. The latter two check the fp64 endpoint using
row folds, column weights, and pad corrections.

[Pallas bridge](../src/pcs/bitz/mod.rs)

Let $g$ generate $B^\times$, of order $2^{128} - 1$. A row fold satisfies

```math
g^{s_{j,k}} = \prod_i \bigl(1 + (g^{d_{i,k}} - 1) \, b_{i,j}\bigr).
```

The bounds keep the integer exponent below the group order. Hinoki uses
committed pad factors for the masked row sums and auxiliary product trees for
the bridge congruences. [GKR][gkr] batches the roots, joins the two branches
and descends $r$ layers to the leaves. The leaf factors are affine in bits,
so the endpoint is a binary weighted sum over witness and pad bits.

[fp64 opening and GKR](../src/pcs/bitz/mod.rs)

## 6. Binary sumcheck and [ring switching][ring-switching]

### 6.1 Optional binary gate sumcheck

After GKR, the [binary gate sumcheck](../src/proof/reductions/binary_sumcheck.rs)
reduces the circuit's ordinary products. With `unstable-temporary-products`,
the prover then reduces one layer per dependency depth, deepest first.
The [Bonsai Lite signature check](../../orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/proof/binary/bonsai_lite.rs)
uses temporary products for carries without committing each intermediate bit.

One challenge block batches four mask checks per layer. The verifier
includes any separated cell bindings and batches the binary claim with the
GKR leaf claim. Circuits without binary bits skip this stage.

### 6.2 Opening sumcheck and trace packing

The opening sumcheck reduces the combined claim, or the GKR claim alone,
to a claim about the unpacked bits at a point $z$ over $B$, with mask
corrections.

Split $z$ into the seven coordinates for a bit within a word and the remaining
word-address coordinates. The sums below cover the packed witness and
arithmetic pads. Let $e_i$ be the word interpolation weight and
$\ell_j$ the bit interpolation weight. Define the $`\mathbb{F}_2`$-linear map
$L(M_i) = \sum_j \ell_j \, b_{128i+j}$. Before applying the terminal weight,
the bit evaluation is $v = \sum_i e_i \, L(M_i)$.

Write $e_i = \sum_k \beta_k \, e_{i,k}$ with binary $e_{i,k}$. The tensor
slices are $T_k = \sum_i e_{i,k} M_i$. Each slice is the XOR of the words
selected by one bit of the word weights, and $v = \sum_k \beta_k \, L(T_k)$.
The prover computes the slices locally and does not send them.

The terminal weight scales the bit weights $\ell_j$. The product of all
coordinates of $z$ scales the inherited mask weights. The verifier also
includes the opening sumcheck's own mask corrections.

[Trace packing][trace-packing] uses the slices and committed seeds to form
128 masked elements of $B$. The verifier checks that each has trace zero,
then samples 128 weights. The prover sends a blinded linear combination of
the seeds. One more challenge combines the checks into $\sum_i q_i M_i = t$
over the data words, including the masks, seeds and two blinding words.

[Ring switching](../src/pcs/ring_switch/mod.rs)

## 7. BEEP authentication

[BEEP][beep-4-2] extends the weights $q_i$ to the masked message
$\widetilde M$. The coefficients at the pad positions cancel the mixer's
contribution, so the target stays $t$. The verifier batches this claim with
the two binding evaluations from [§3](#3-packing-and-commitment).

For each fold the prover sends a pair of DEEP evaluations per sampled point
and the constant and quadratic coefficients of the round polynomial $h$.
The verifier recovers the linear coefficient from $h(0) + h(1)$, the current
claim. At challenge $x$, each pair $(a,b)$ folds to $(1-x)a + xb$. The
verifier rejects $x=0$ on the first fold. The next claim batches $h(x)$
with the interpolated DEEP evaluations.

1. **First tree.** After four folds the prover re-encodes the smaller message,
   sends a new root and supplies binding evaluations. The verifier checks
   sampled rows against $R_0$, folds their 16 lanes and batches the results
   with the new evaluations and the current claim.
2. **Second tree.** After three or four more folds the prover sends the
   occupied prefix of the final message. The verifier restores its zero
   suffix, checks the terminal inner product and authenticates sampled rows
   under the second root. It reconstructs the lane with the first nonzero
   fold weight from the final message and the other lanes.

The prover folds dense weights each round. The verifier absorbs the initial
weights in a linear pass, records fold challenges and defers the additional
evaluation rows until the terminal check.

[Opening and verification](../src/pcs/beep/mod.rs)

## 8. Sizes and parameter choices

The [opening profile](../src/proof/mod.rs) sets the witness row count
separately from the Halo 2 circuit size. Key generation widens the grid
until the witness and arithmetic pads fit. The BEEP domain is the smallest
power of two that covers both the packed grid and the data words plus 3,072
compact pads. A `final_log` of zero selects the resulting final length
automatically. Any other value must match its base-two logarithm.

These are the pinned keys in [Orchard's shielded circuits](../../orchard/src/circuit/halo2/pq_shielded).
Columns show arithmetic columns over total grid columns. Data words count
the vector $M$ from [§3](#3-packing-and-commitment). Domain words count
$\widetilde M$. Final words show the prefix sent over the full folded length.
Queries count distinct rows in the first and second trees.

| Circuit | Columns | Data words | Domain words | Second fold | Final words | Queries |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Bonsai payment][payment] 2×2 | 36/128 | 60,599 | 65,536 | 16× | 249/256 | 37, 28 |
| [Bonsai payment][payment] 5×5 | 77/256 | 98,839 | 131,072 | 16× | 399/512 | 35, 27 |
| [Signed recovery][recovery] 2×2 | 37/64 | 30,916 | 65,536 | 8× | 266/512 | 32, 25 |
| [Signed recovery][recovery] 5×5 | 79/256 | 69,332 | 131,072 | 8× | 566/1,024 | 33, 26 |
| [Key switch authorization][authorization] | 16/64 | 3,692 | 8,192 | 8× | 53/64 | 54, 32 |
| [Ironwood key switch validity][validity] 10×2 | 125/256 | 114,581 | 131,072 | 16× | 460/512 | 37, 28 |
| [Orchard key switch][orchard-switch] (10 inputs) | 138/256 | 125,201 | 131,072 | 8× | 1,003/1,024 | 37, 28 |
| [Sapling withdrawal][sapling] (2 inputs) | 98/128 | 51,931 | 65,536 | 8× | 430/512 | 36, 28 |

All keys here use a 16× first fold. The second fold factor is $s=2^k$,
where $k$ is `recursive_k`. For $d$ data words the prover sends
$3072/(16s) + \lceil d/(16s) \rceil$ final words.
Each first-tree query sends 16 words. A second-tree query sends $s-1$ words
and a 32-byte salt. Merkle siblings are shared across queries.

[Key switch authorization][authorization] uses $2^{14}$ rows, rates 1/16
and 1/128, and 13 bits of query work (`beep-mask-pallas-compact:4-7~12-10`).
The other keys use $2^{16}$ rows, rates 1/64 and 1/256, and 18 bits of query
work (`beep-mask-pallas-compact:6-8~14-10`). The suffix after `~` specifies
the two [Johnson slack exponents](research/piop.md#error-budget).

[payment]: ../../orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/proof/payment.rs
[recovery]: ../../orchard/src/circuit/halo2/pq_shielded/ironwood_joinsplit/proof/mod.rs
[authorization]: ../../orchard/src/circuit/halo2/pq_shielded/key_switch/authorization.rs
[validity]: ../../orchard/src/circuit/halo2/pq_shielded/key_switch/validity.rs
[orchard-switch]: ../../orchard/src/circuit/halo2/pq_shielded/key_switch/orchard/proof.rs
[sapling]: ../../orchard/src/circuit/halo2/pq_shielded/sapling_withdrawal/proof.rs

## 9. Application circuits and reported performance

A [Bonsai payment][payment] checks the signature in the JoinSplit proof.
A [key switch][validity] uses one authorization proof for the transaction,
one validity proof per Ironwood JoinSplit and one proof per group of closed
Orchard inputs. The verifier requires at least one Ironwood JoinSplit and
checks all proofs against the same key commitment and transaction digest.

The [payment benchmark][payment] reuses the key and authorization. Proving
includes serialization. On an Apple M3 Pro with 12 Rayon workers, each size
had one warm-up and 30 measured proofs. Sizes vary with the number of
Merkle siblings. One kB is 1,000 bytes.

| Payment | Median proving | Median decoding and verification | Mean proof size |
| --- | ---: | ---: | ---: |
| 2×2 | 303.4 ms | 38.6 ms | 68.1 kB |
| 5×5 | 414.3 ms | 59.4 ms | 72.6 kB |

Run the benchmark from the workspace root and omit sample zero for each size.

```sh
RAYON_NUM_THREADS=12 cargo test --locked --release -p zakura-orchard \
  --features recovery-circuit --lib benchmark_bonsai_payment_query_budget_baseline \
  -- --ignored --nocapture
```

## 10. Zero knowledge

Pallas and fp64 sumchecks use additive masks. Committed bit pads mask bridge
sums, row folds and quotients. GKR, the binary sumchecks and trace packing
carry their mask corrections into the shared opening.

The compact mask uses 3,072 random words. A data word draws a scaled pad
from another lane. Pads are distinct within each lane and may be reused
across lanes. The opening policy reserves the equivalent of one 16-word
row in its disclosure count for the unsalted first tree. The second tree
uses a fresh salt per row.

Joint hiding must also account for pad reuse. For example, the bridge pads
enter both the Pallas fingerprints and the fp64 terminal check.

[Compact mask](../src/pcs/beep/compact_mask.rs) · [Pallas masks](../src/proof/reductions/masked_pallas.rs) · [Transcript masking](research/piop.md#compact-mask)

## 11. Security

The [BEEP policy](../src/pcs/beep/mod.rs) derives work and query counts
from a 128-bit per-round target. The [error budget](research/piop.md#error-budget)
explains the scope of [BEEP Theorem 4.6][beep-thm-4-6]. The target alone
does not establish a security level for [Hinoki](../src/lib.rs) as a whole.

## References

- Remco Bloemen, Albert Garreta, Marcin Kostrzewa, Shreyas Londhe, Lev
  Soukhanov, and John Wu. *BitZ: proofs and commitments in arbitrary rings
  through binary fields*. Cryptology ePrint Archive, 2026/2141.
  [November 2026 revision][bitz]
- Remco Bloemen and Albert Garreta. *BEEP: IOPPs from List Decoding with Better
  Elimination of Pretenders*. Cryptology ePrint Archive, 2026/2930.
  [November 2026 revision][beep]
- Matteo Frigo and abhi shelat. *Sumcheck bit packing*. Cryptology ePrint
  Archive, 2026/2770. [Paper](https://eprint.iacr.org/2026/2770)

[beep]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf
[beep-4-2]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf#page=22
[beep-thm-4-6]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf#page=23
[bitz]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf
[gkr]: https://guyrothblum.wordpress.com/wp-content/uploads/2014/11/gkr08.pdf
[ring-switching]: https://opencryptology.org/2024/504
[trace-packing]: https://opencryptology.org/2026/2770
