# Hinoki

Hinoki is a hash-based, multivariate sumcheck prover built with
[BitZ PCS][bitz] and [BEEP][beep].

## 1. Proof at a glance

Let $F_p$ be the Pallas base field, with $p$ a 255-bit prime,
$q = 2^{64} - 59$ the fp64 prime, and $`B = \mathbb{F}_{2^{128}}`$ the binary
field.

Pallas handles the circuit equations. The bit sumcheck runs over
$`\mathbb{F}_{q^2}`$, and the packed witness is committed and opened over $B$.

| Stage | What the verifier carries forward |
| --- | --- |
| **Commit** | A Merkle root, mixer seed, and two binding evaluations of the packed message. |
| **Check the circuit** | A masked Pallas claim, bounded bridge sums, and the terminal claim of the fp64 bit sumcheck. |
| **Bridge fields** | [GKR][gkr] reduces the integer folds, prime fingerprints, and fp64 recomposition to a binary claim on witness and pad bits. |
| **Switch to packed words** | The binary hash claim joins the GKR claim. A binary sumcheck and ring switching give $\sum_i q_i M_i = t$ over $B$. |
| **Authenticate** | BEEP checks the packed claim against the witness root. |

[Interactive protocol flow diagram](research/piop.md#interactive-protocol-flow-diagram)

## 2. Key generation and witness synthesis

Key generation runs the circuit's `configure` and a static synthesis pass to
assemble its layout. Hinoki compiles the PLONKish layout into a `Relation` with
Pallas equations, products of expressions, lookup checks, public input
bindings, and a recipe for deriving witness slots. The compiler resolves copies
through shared cells. The compiled key is reusable across proofs and binds the
layout to the transcript.

A slot `Slot { bit, width }` gives the starting bit index $u$ and the width $w$
of a value in the witness. The corresponding Pallas value is
$\sum_{k=0}^{w-1} 2^k b_{u+k}$. For instance, the bits $(1, 1, 0, 1)$ in
increasing index order encode 11. The equations refer to values decoded from
these slots.

A slot's width bounds its value below $2^w$, which is how Hinoki range-checks a
cell. A circuit can require a width for every cell of an advice column with
`ConstraintSystem::require_advice_width`, and the width holds for whatever a
copy constraint identifies such a cell with, a public input included. The
other widths come from range gates with small roots, lookup tables, public
inputs, and binary bindings.

For each proof, Halo 2 runs synthesis and retains the advice cells that the
compiled relation reads. Hinoki evaluates the witness recipe, packs the derived
values and binary trace into one bit array, and pads it to the grid selected by
the key.

[Advice collection](../src/proof/prover.rs)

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

The prover packs each group of 128 bits into one element of $B$. With $\beta_j$
the binary basis element at bit position $j$, the packed word is
$M_i = \sum_{j=0}^{127} b_{128i+j} \, \beta_j$. The prover adds its committed
pads and masks the message before encoding.

The prover interleaves the message into $L$ lanes. Each lane holds a polynomial
in the additive FFT basis, which the encoder evaluates on the expanded domain.
At rate $\rho$, a message of $N$ words yields $\frac{N}{\rho}$ field symbols in
$\frac{N}{\rho L}$ rows. BLAKE2s-256 hashes each row into a Merkle leaf
and the prover sends the root $R_0$. The [Merkle hash domains](research/piop.md#hash-domains-and-byte-streams)
use native personalization so two child digests fit in one BLAKE2s block.

The root and opening profile, including the compact mixer seed, determine two
evaluation points. The prover sends the seed and both evaluations in the
encoder basis. These claims enter the transcript before the circuit challenges
and are authenticated by [BEEP][beep]. They help pin the candidate message in
the list-decoding analysis.

[Witness binding](../src/pcs/beep/mod.rs)

## 4. Circuit checks

### 4.1 Pallas circuit reduction

The verifier batches the Pallas equations with transcript challenges. A
multiplication constraint $xy = z$ contributes the product $xy$ and a linear
term $-z$. The gate sumcheck reduces batched products to evaluations of their
factors. The split Sinsemilla lookup is lowered to factored Pallas equations.
Pallas gate masking also covers the lookup messages.

[Lookup lowering](../src/circuit/relation/mod.rs)

The reduction leaves a claim about a weighted sum of witness-slot values. The
bit sumcheck of the next section projects the slot weights to bit positions and
carries mask corrections into the opening.

[Bit sumcheck](../src/proof/reductions/bit_sumcheck.rs)

### 4.2 Masked fp64 bit sumcheck

Recovery runs the bit sumcheck in $`\mathbb{F}_{q^2}`$. To relate it to the
Pallas claim, the prover represents each Pallas slot weight $w_i$ and the value
$x_i$ in that slot by their 20-bit digits. Write $D_b = 2^{20}$ and let
$w_{i,h}$ and $x_{i,l}$ denote the digits. The coefficient at each power of
$D_b$ is a bounded integer sum. Key generation caps each sum at 63 bits, below
the fp64 modulus.

```math
S_k = \sum_i \sum_{h+l=k} w_{i,h} \, x_{i,l},
\qquad
\sum_i w_i x_i = \sum_k D_b^k S_k \quad \text{in } F_p.
```

The prover sends the 25 bridge sums $S_k$ XORed with committed pads. The
verifier absorbs the masked sums and derives coefficients in $`\mathbb{F}_{q^2}`$
to batch them. The bit sumcheck reduces that batched claim to a weighted
evaluation of the bit table at an extension-field point, with corrections for
the committed pads. The round messages are additively masked.

The two ends of the reduction give the opening different checks. The **bridge
sums** have to reconstruct the Pallas claim. The extension-field **terminal
claim** has to match the bits under the witness commitment. The verifier
rejects sums above the cap.

[Masked bit sumcheck](../src/proof/reductions/fp64_bit_sumcheck.rs)

### 4.3 Binary hash checks

The application supplies binary gates and binds bit intervals to Halo 2 cells
at key generation. The binary circuit hashes the leaf and follows the supplied
BLAKE2s-256 Merkle path. Each pool has its own eight-byte personalization tag,
leaf encoding and range of parent layers, counted from the bottom up.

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
The circuit selects the byte counter and zero padding together. A right child
always requires a left sibling. An empty tree has no anchor. This adapts the
[addressing and optional right child rules](https://github.com/zcash/pqzcash/pull/60)
to BLAKE2s and produces different roots from keyed BLAKE3.
The public anchor uses little-endian limbs of 96, 96 and 64 bits, low limb
first. The binary circuit pads the last limb with 32 constrained zero bits.
The binary circuit also checks the delegated BLAKE2b
calls. The circuit constrains the computed root to the public anchor for a
nonzero input. The note-tree anchor and the witness commitment $R_0$
authenticate different objects.

[Recovery hash bindings](https://github.com/zcash/orchard/blob/ironwood-recovery/src/circuit/recovery/proof/binary.rs)

Recovery's separated layout checks the hash bytes bit for bit against the
canonical Pallas encodings in the binary opening. Selected wrapping word
additions use Pallas equations. The binary-only columns share the witness
commitment and skip arithmetic bit sumcheck and row-fold work. A bitwise
comparison with the Pallas modulus keeps each 255-bit binding canonical.

Recovery runs the masked binary gate sumcheck after arithmetic GKR and batches
both claims before ring switching.

[Separated layout](../src/circuit/relation/separated_binary.rs) · [Shared opening](../src/pcs/mod.rs)

## 5. Integer folds, fingerprints, and GKR

Arrange the witness bits as a table $b_{i,j}$ and split the sumcheck point into
row and column coordinates. The interpolation weights $a_i$ and $c_j$ come from
the binary addresses of row $i$ and column $j$. The witness evaluation has the
form $\sum_j c_j \sum_i a_i \, b_{i,j}$. The bits in each column select which
row weights to add. With 16 row coordinates, the all-zero row has weight
$\prod_{k=0}^{15} (1 - r_{\mathrm{row},k})$ in every column.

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

The bounds keep the integer exponent below the group order. Recovery uses
committed pad factors for the masked row sums and auxiliary product trees for
the bridge congruences. [GKR][gkr] batches the roots and uses sumcheck to move
from parent products to child evaluations. The leaf factors are affine in bits,
so the endpoint is a binary weighted sum over witness and pad bits.

[fp64 opening and GKR](../src/pcs/bitz/mod.rs)

## 6. Binary sumcheck and [ring switching][ring-switching]

The verifier batches the GKR leaf claim with the binary hash claim. A binary
opening sumcheck reduces this weighted sum to an evaluation of the unpacked
bits at a point $z$ over $B$, with mask corrections.

Split $z$ into the seven coordinates for a bit within a word and the remaining
word-address coordinates. Let $e_i$ be the word interpolation weight and
$\ell_j$ the bit interpolation weight. Define the $`\mathbb{F}_2`$-linear map
$L(M_i) = \sum_j \ell_j \, b_{128i+j}$. The unmasked evaluation is
$u = \sum_i e_i \, L(M_i)$.

Write $e_i = \sum_k \beta_k \, e_{i,k}$ with binary $e_{i,k}$. The tensor
slices are $s_k = \sum_i e_{i,k} M_i$. Each slice is the XOR of the words
selected by one bit of the word weights, and $u = \sum_k \beta_k \, L(s_k)$.
The prover computes the slices locally and does not send them.

[Trace packing][trace-packing] uses the slices to form 128 field elements with
trace zero, one for each bit of the claimed evaluation, masked with committed
seeds. The prover sends those elements, then a blinded linear combination of
the seeds after the verifier samples batch weights. The verifier checks the 128
traces, samples a fresh challenge, and batches the checks into one packed claim
$\sum_i q_i M_i = t$. The claim covers the witness words, sumcheck masks, trace
seeds, and two blinding words.

[Ring switching](../src/pcs/ring_switch/mod.rs)

## 7. BEEP authentication

[BEEP][beep-4-2] batches the packed claim with the two initial binding
evaluations. For a fold challenge $x$, the witness pair $(M_0, M_1)$ becomes
$(1 - x) M_0 + x M_1$. The weights fold at the same challenge. The verifier
derives the linear coefficient of $h$ from the requirement that $h(0) + h(1)$
equals the current inner product, then carries forward $h(x)$.

1. **Intermediate commitment.** After the first group of folds, the prover
   encodes the smaller message and sends a Merkle root and binding evaluations.
   The verifier authenticates sampled rows from the prior codeword and folds
   their lanes. Those expected evaluations join the next packed claim.
2. **Final message.** After the second group of folds, the prover sends the
   occupied prefix of the remaining field elements. The verifier restores the
   zero suffix, which enforces the degree bound, computes the final inner
   product, and checks the folds at sampled positions under the intermediate
   root.

The opening also batches DEEP evaluations to constrain the folded messages
against the committed codewords. The verifier checks Fiat–Shamir challenges,
proof-of-work messages, and Merkle multiproofs. The public target $t$ is the
inner product authenticated under $R_0$.

[BEEP §4.2][beep-4-2] · [Opening](../src/pcs/beep/mod.rs)

## 8. Sizes and parameter choices

The Recovery benchmark uses a padded $2^{22}$-bit grid with $2^{16}$ rows and
64 bit columns. Of those columns, 44 pass through the arithmetic opening. The
commitment domain has 32,768 packed words.

[Recovery profile](https://github.com/zcash/orchard/blob/ironwood-recovery/src/circuit/recovery/proof.rs)

| Message | Packed words | Code rate | Codeword symbols | Row queries |
| --- | ---: | ---: | ---: | ---: |
| **Initial** | 32,768 | 1/64 | 2,097,152 | 37 |
| **After first 16× fold** | 2,048 | 1/256 | 524,288 | 28 |
| **After second 8× fold** | 256 | — | — | — |

A lower code rate expands the encoding and can reduce the number of queried
rows at the same modeled error target. With explicit Johnson slacks, the
query counts take each lane's occupied prefix as its code dimension. The
benchmark uses 18-bit query grinding. The prover sends the occupied prefix of
the final 256 words, at most 4 KiB. Each final-level query transmits seven
words. The verifier reconstructs the lane with the first nonzero fold weight.
A first-level query carries 16 words. A 16× second fold on the same grid
would send at most 128 final words and 15 words per final query. Merkle
proofs and fold messages also contribute to the proof size.

The verifier folds a dense vector of weights with one entry per packed word.
Its opening work includes a linear pass over those weights, and the final
message scales with the size of the table for this fold schedule. [FRI's][fri]
proximity test uses repeated folding with polylogarithmic verifier work in the
committed codeword size. The full circuit verifier also processes the compiled
relation.

## 9. Application circuits and reported performance

The standard Orchard Action's variable-base multiplication uses the Halo 2
affine double-and-add gadget. Its incomplete rounds use the
Eisenträger–Lauter–Montgomery two-slope formula for $2A + P$, eliding the
intermediate $y$ coordinate of $A + P$. The final rounds use complete addition.
Recovery's $[\mathrm{ivk}] \, g_d$ uses incomplete ELM steps in the main loop
and complete operations at the boundaries. Its fixed-base multiplications,
including Sinsemilla blinding, use four-bit windows and complete addition in
the last offset-correcting window.

The reported measurements use Orchard `9d2d658f` and Halo 2 `0af33e3f`. The
benchmark reuses a key. Synthesis measures advice generation. Proving includes
binary witness preparation and serialization. Peak memory footprint is sampled
during proving.

Benchmarks on an M3 Pro, single-threaded:

| Circuit | Pallas backend | Synthesis | Prove (with Zero-Knowledge) | Synthesis + prove | Decode + verify | Proof bytes | Peak memory footprint |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Recovery JoinSplit** | Portable | 16.3 ms | 0.335 s | 0.351 s | 87 ms | 62,894 | 191 MiB |
| **Recovery JoinSplit** | ARM64 assembly | 13.8 ms | 0.330 s | 0.343 s | 86 ms | 63,054 | 241 MiB |

[Halo 2 benchmarks](https://github.com/zcash/halo2/pull/1021) · [Orchard benchmarks](https://github.com/zcash/orchard/pull/605)

## 10. Zero knowledge

Hinoki and [Longfellow][longfellow] both mask sumcheck messages with additive
pads and commit to pads alongside the witness. Longfellow pads the Ligero rows,
salts its Merkle leaves, and proves constraints on the padded transcript.
Hinoki salts only the leaves of its second tree. In the first it relies on the
compact mask to keep the rows behind their hashes unpredictable. It uses
committed multiplication triples for masked products and batches the resulting
checks into the [BitZ][bitz] and [BEEP][beep] opening. A sacrificed triple
checks each one, alone or in a batch.

[Longfellow §4](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-longfellow-00#section-4) · [§5](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-longfellow-00#section-5) · [§6.5](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-longfellow-00#section-6.5) · [Hinoki masks](../src/proof/reductions/masked_pallas.rs)

For the Recovery circuit, Pallas and fp64 sumchecks use additive masks.
Committed bit pads mask bridge sums, row folds, and quotients. Binary gates,
GKR, and ring switching carry pad corrections. The BEEP commitment uses the
compact mask with 3,072 random pad words in a 32,768-word domain, and salted
leaves in the second Merkle tree.

[Compact BEEP mask](../src/pcs/beep/compact_mask.rs)

[BitZ's][bitz-7-3] reported instantiation in §7.3 omits zero knowledge.
[BEEP §4.2][beep-4-2] adapts [Zook's][zook] folding and code switching without
its zero-knowledge layer. Earlier fixed-challenge rank experiments exercised
selected BEEP disclosures. Hinoki's masks require a joint hiding argument for
the sampled rows, DEEP evaluations, final message, and earlier transcript. The
compact mixer reuses pads across packed words. The bridge-sum pads enter both
the Pallas fingerprints and the fp64 terminal check. A rank argument for BEEP's
linear disclosures must bound the probability of bad mixer seeds and
challenges. Zero knowledge for the Recovery circuit with the compact mask
remains open.

[BitZ §7.3][bitz-7-3] · [BEEP §4.2][beep-4-2]

## 11. Security

Hinoki is an experimental backend behind `unstable-hinoki`. The prototype has
hash-based polynomial commitments and openings without an ECDLP assumption. The
parameter analysis uses [BEEP Theorem 4.6][beep-thm-4-6] and list-decoding
cutoffs inside the Johnson radius. The agreement thresholds are the square root
of the effective code rate, which counts each lane's occupied prefix, plus
slacks of 1/16,384 and 1/1,024 for the first and second stages, respectively.
[BitZ's][bitz-proximity] reported 128-bit instantiation uses unique decoding.
With 29,076 occupied data words, the raw query bounds give 111.44 and 111.81
bits. Summing the two error bounds after crediting 18 bits of work per query
stage gives about 128.62 bits in the work model. Other rounds use up to 17 bits
of proof of work. The three prime fingerprints give about 168 bits for a fixed
nonzero residual. Coefficients are reduced modulo the Pallas modulus first, so
the residual fits in 280 bits and at most four such primes divide it. A
composed analysis still needs to establish round-by-round soundness,
end-to-end classical security in the random-oracle model, and zero knowledge.

[Error budget](research/piop.md#error-budget) · [Halo 2 PR 1021](https://github.com/zcash/halo2/pull/1021) · [BEEP Theorem 4.6][beep-thm-4-6]

## References

- Remco Bloemen, Albert Garreta, Marcin Kostrzewa, Shreyas Londhe, Lev
  Soukhanov, and John Wu. *BitZ: proofs and commitments in arbitrary rings
  through binary fields*. Cryptology ePrint Archive, 2026/2141.
  [November 2026 revision][bitz]
- Remco Bloemen and Albert Garreta. *BEEP: IOPPs from List Decoding with Better
  Elimination of Pretenders*. Cryptology ePrint Archive, 2026/2930.
  [November 2026 revision][beep]
- Eli Ben-Sasson, Iddo Bentov, Yoni Horesh, and Michael Riabzev. *Fast
  Reed–Solomon Interactive Oracle Proofs of Proximity*. ICALP 2018.
  [Paper][fri]
- Matteo Frigo and abhi shelat. *Longfellow ZK*. Internet-Draft.
  [Draft][longfellow]
- Matteo Frigo and abhi shelat. *Sumcheck bit packing*. Cryptology ePrint
  Archive, 2026/2770. [Paper](https://eprint.iacr.org/2026/2770)

[beep]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf
[beep-4-2]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf#page=22
[beep-thm-4-6]: https://opencryptology.org/2026/2930/versions/20261128T184421Z.pdf#page=23
[bitz]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf
[bitz-7-3]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf#page=65
[bitz-proximity]: https://opencryptology.org/2026/2141/versions/20261128T184948Z.pdf#page=35
[fri]: https://doi.org/10.4230/LIPIcs.ICALP.2018.14
[gkr]: https://guyrothblum.wordpress.com/wp-content/uploads/2014/11/gkr08.pdf
[longfellow]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-longfellow-00
[ring-switching]: https://opencryptology.org/2024/504
[trace-packing]: https://opencryptology.org/2026/2770
[zook]: https://opencryptology.org/2026/391
