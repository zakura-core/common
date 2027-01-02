# Hinoki protocol flow

The prover and verifier agree on a compiled key and the public instance.
The prover uses the witness recipe to pack the advice cells and any
binary trace. The verifier can discard the recipe with
`HinokiKey::into_verifier` without changing either digest.

As in the [protocol overview (PDF)](../Hinoki.pdf), $p$ is the Pallas base field
modulus. The bit sumcheck uses $\mathbb{F}_{q^2}$ with $q = 2^{64} - 59$.
GKR, binary gates, ring switching and BEEP use $B=\mathbb{F}_{2^{128}}$.

## Interactive protocol flow diagram

```mermaid
sequenceDiagram
    participant P as Prover
    participant V as Verifier
    Note over P,V: Compiled relation key and public instance
    P->>V: Witness Merkle root and binding evaluations
    P->>V: Masked Pallas gate and lookup checks
    P->>V: Masked bridge column sums and fp64 bit sumcheck
    P->>V: Masked integer column folds and Pallas bridge quotient
    Note over P,V: Sample three fingerprint primes
    P->>V: Masked fingerprint and fp64 congruence quotients, then GKR
    opt Circuit has a binary trace
        P->>V: Masked binary gate sumcheck
        opt Circuit uses temporary products
            P->>V: Product layers from deepest to shallowest
        end
        Note over P,V: Batch the binary and GKR claims
    end
    P->>V: Masked binary opening sumcheck
    P->>V: 128 trace-zero values from trace packing
    Note over P,V: Sample trace-packing batch weights
    P->>V: Blinded seed combination
    Note over P,V: Sample a challenge and batch into one packed inner-product claim
    P->>V: Four BEEP folds, second root and binding evaluations
    P->>V: First-tree rows and Merkle siblings
    P->>V: Three or four more folds and the final message prefix
    Note over P,V: Verifier restores zeros and checks the final inner product
    P->>V: Partial second-tree rows, Merkle siblings and salts
    Note over P,V: Verifier reconstructs omitted lanes and checks the second root
```

Both parties derive challenges from the transcript with Fiat–Shamir. Each
arrow groups the proof messages for that step.

BitZ PCS (ePrint 2026/2141) · BEEP (ePrint 2026/2930) · GKR (2008)

<details>
<summary>Witness commitment</summary>

The prover packs 128 bits per word.
It keeps the words through the last arithmetic pad, then appends the masks
for GKR, the optional binary circuit, the opening sumcheck and trace packing.
This gives the data vector $M$ of length `data_words`. The count excludes the
fixed mask's 3,072 pad words, block padding and zero suffix.

The prover applies the fixed pad placement, encodes $\widetilde M$ in 16 lanes
and commits to the rows with an unsalted BLAKE2s-256 Merkle tree. The
verifier absorbs the instance, root $R_0$ and two binding evaluations
before deriving circuit challenges. BEEP authenticates those evaluations
in the final opening.

A slot's bits encode an integer that the Pallas equations read modulo $p$.
When the binary circuit reads a full-width cell, the relation also enforces
its canonical 255-bit encoding.

### Instance, proof layout, and circuit transcript

The instance must match the key's column count, column lengths and value
bounds. A cell accepts any Pallas element, an unsigned integer of at most
$n$ bits or a signed integer in $[-2^{n-1}, 2^{n-1})$. Negatives use field
negation. A zero-bit bound admits only zero. Columns must fit the usable
rows. The circuit reads missing rows as zero, but adding or dropping
trailing zeros changes the instance length and fails verification.

The Pallas base field modulus $p$ satisfies $2^{254} < p < 2^{255}$.
The signed encoding is therefore injective for $n \le 254$. At $n = 255$,
the signed bound admits every field element. For example, $-2^{254}$ and
$p - 2^{254}$ are both in range and encode to the same field element.

A proof is the concatenation of the following parts. All integers are
little-endian.

| Part | Bytes |
| --- | --- |
| Merkle root | 32 |
| Two binding evaluations | 2 × 16 |
| Proof-of-work nonce | 8 |
| Pallas stream | 4-byte length, then the stream |
| fp64 bit sumcheck | 25 × 8, then 40 for each round |
| BitZ reduction stream | 4-byte length, then the stream |
| Opening stream | 4-byte length, then the stream |

Decoding rejects trailing bytes, incorrect Pallas or reduction stream
lengths and non-canonical fp64 coefficients. The opening stream contains
the optional binary gate reduction, the binary opening sumcheck, trace
packing and BEEP. For a given key, only the number of Merkle siblings affects
the proof length. Decoding checks the key's multiproof bounds. Verification
derives the exact paths from the transcript and consumes each stream in full.
Section 9 of the overview reports payment proof sizes.

### Hash domains and byte streams

Transcripts, key digests and work checks start
with unkeyed BLAKE2s-256 personalized with `HinokiS1`. Hash the domain label's
byte length as an 8-byte little-endian integer, then the label.

[Codeword Merkle hashes](../../src/pcs/commitment.rs) set the personalization
directly and hash only the payload. Roots and siblings carry all 32 bytes.

| Node | Personalization | Payload |
| --- | --- | --- |
| First-tree leaf | `HinokiL1` | Complete row in lane order, 16 little-endian bytes per field element |
| Second-tree leaf | `HinokiA1` | 32-byte salt followed by the complete row in the same encoding |
| Parent in either tree | `HinokiN1` | Left digest followed by right digest, one 64-byte block |

The [relation digest](../../src/proof/keygen.rs), `circuit_digest()`, uses
`zcash/halo2-bitz/native-pallas-key/v1`. It hashes these fields in order.

1. `Pallas relation in chunks v1` and a chunked section for the sizes, slots,
   coefficient table, equations, products and public cells.
2. `BitZ instance shape v1`, the column count and, for each column, its length
   and cell descriptors. Counts and lengths take 8 bytes. The two-byte
   descriptors are `[0, 0]` for field elements, `[1, n]` for unsigned values
   and `[2, n]` for signed values.
3. When there are binary bits, `binary circuit placement v2`, the 8-byte start
   bit, the chunked binary circuit and a one-byte placement flag. A flag of
   one adds a chunked description of the separated layout.
4. When present, `batched Pallas bit products v1` and its entries, then
   `shared Pallas point selection v2` and its entries. Each list has an
   8-byte count and is omitted with its tag if empty.

For each [chunked section](../../src/transcript/mod.rs), hash consecutive
65,536-byte chunks with unkeyed BLAKE2s-256 personalized with `HinokiKC`.
Use the remaining bytes for a short last chunk. Feed `0x01` and the digest
of each chunk to the outer hash, then `0x00` and the section's total byte
length as 8 little-endian bytes.

To pin a verifier, use the [full key digest](../../src/proof/mod.rs), `key_digest()`.
Under `zcash/halo2-hinoki/key/v3`, hash the outer transcript tag, the Pallas
reduction tag, and the application domain, each preceded by its byte length
as 8 little-endian bytes. Then hash the 32-byte relation digest, the
base-two logarithms of the row count and total witness grid
size in bits (one byte each), then the six-byte opening frame and
`data_words` (8 bytes). Append the target and field width (8 bytes each),
the default Johnson slack log (4 bytes), binding sample count (8 bytes),
both effective slack logs (one byte each) and the sumcheck work threshold
(4 bytes). Concatenate the fields directly in little-endian order.

All BLAKE2Xs streams use unknown output length (`0xffff`), even for a
short read. To expand a BLAKE2s digest,
use its 32 bytes as the entire message of an unkeyed BLAKE2Xs stream.

The prover also uses three keyed BLAKE2Xs streams. Each takes a 32-byte
seed as the key and the literal label bytes as the entire message.

| Purpose | Message | Seed | Output order |
| --- | --- | --- | --- |
| Row salts | `Hinoki/S1/row-salts` | Fresh random seed for the second tree | Row $i$ reads 32 bytes at offset $32i$ |
| Field masks | `Hinoki/S1/field-masks` | Fresh random seed per batch | 16 bytes per field element |
| Binary weights | `Hinoki/S1/binary-weights` | Transcript sample | 16 bytes per bound bit |

The verifier reproduces the binary weights from the transcript. The prover
reveals the salts for the opened rows and keeps the salt and mask seeds private.

### Transcript operations

1. To absorb a message, hash `0x00`, the message length in bytes as an 8-byte
   little-endian integer, then the message. Each tag, hash, integer, nonce,
   and field element is a separate message unless stated otherwise.
2. To sample $n$ bytes, hash the byte `0x01` and $n$ as an 8-byte
   little-endian integer. Take a digest of the current state and read the
   first $n$ bytes of its expansion. Hash those bytes directly back into
   the running state without an absorption header.

To check an implementation of the [hash suite](../../src/suite.rs),
start a fresh circuit transcript and absorb the integers 0 through 512,
each as a separate 16-byte little-endian message. The first 16 sampled
bytes, read as a little-endian integer, must equal
`0x25fec0470a92680735a130244b04c994`. The [transcript test](../../src/transcript/mod.rs)
checks this value and the next three challenges.

The circuit transcript supplies one 32-byte context to both the BitZ
reduction and the ring switch. The ring switch also absorbs the complete
reduction stream and supplies a fresh 32-byte context to BEEP.

The circuit transcript uses `Halo2 BitZ circuit proof v1` and absorbs these
messages in order.

1. the key's application domain,
2. the 32-byte relation digest,
3. the base-two logarithm of the witness grid's row count, as 8 bytes,
4. for each instance column, its length as 8 bytes and then each cell as a
   canonical 32-byte Pallas element, one message per cell,
5. the Merkle root,
6. the six-byte opening frame,
7. the tag `masked binary reduction v1`,
8. the two binding evaluations as one message,
9. the tag `Halo2 BitZ masked BEEP bridge v2`.

The proof's nonce must then pass the 10-bit work check of the next section,
before the first circuit challenge.

The six-byte opening frame is
`[0xe0 | packed_log, query_work, 4, rate0, recursive_k, rate1]`.
`packed_log` is the base-two logarithm of the masked domain size in words.
The two fold logarithms are 4 and `recursive_k`. Each rate byte holds the
inverse-rate logarithm in its low nibble. Its high nibble is zero by default
or $a - 7$ for an explicit Johnson slack of $2^{-a}$.

The two binding points come from a separate transcript with the domain
`Halo2 BEEP witness binding v2`. It absorbs the root, the opening frame
and `data_words` as 8 bytes. If the fold agreement raise is nonzero, it also
absorbs `Halo2 BEEP fold agreement raise v1` and the raise as 8 bytes.
It then samples two elements of
$\mathbb{F}_{2^{128}}$.

[Commitment](../../src/pcs/commitment.rs) · [Witness binding](../../src/pcs/beep/mod.rs) · [Transcript](../../src/transcript/mod.rs) · [Proof encoding](../../src/proof/proof_encoding.rs) · [Instance shape](../../src/instance.rs)

</details>

<details>
<summary>Pallas gates, lookups, and the bit sumcheck</summary>

The verifier batches the Pallas equations with equality weights derived from
the transcript. Masked gate sumcheck reduces the products to a claim about
a weighted sum of witness slots.

`lookup_with_key` declares which positions identify a tuple. Hinoki checks
the entire tuple. After deduplicating rows it recognizes two indexed tables.

| Tuple | Key positions | Required rows |
| --- | --- | --- |
| `(index, x, y)` | `[0]` | One per index from 0 through 1,023 |
| `(enabled, index, x, y)` | `[0, 1]` | One enabled row per index and one all-zero disabled row |

For these tables the compiler splits the index into groups of three, three
and four bits, starting with the low bits. It commits to subset products
within each group. Queries with the same tuple set and key positions share
the selection coefficients for both output coordinates.

A complete $k$-bit range table or a gate with the same roots can constrain
a cell by its slot width alone. A public cell still gets a slot and an
instance equation. The complete four-bit XOR table uses bit equations for
the result and its high bit. Other lookups use one selector bit per table
row for every query. This includes the two indexed formats above when the
circuit omits the key declaration.

The bridge collects products
of 20-bit digits of the Pallas weights and slot values by powers of
$2^{20}$. The prover XORs the sums with committed pads. The verifier batches
them in $\mathbb{F}_{q^2}$ and replays the masked fp64 bit sumcheck. The
opening checks the resulting evaluation and the Pallas recomposition.

### Projection in a verification-only key

After key generation, `HinokiKey::into_verifier` can replace two flat
tables with smaller templates. A full key retains the original tables
for proving. Both representations use the same transcript and proof bytes.

- [Pallas products](../../src/circuit/relation/projection.rs) of the same
  degree share an instruction sequence when their coefficients and early
  factor wiring agree after renumbering slots in order of first use.
  For each early slot the verifier sums the weighted coefficients across
  factors once per template or worker piece. Each copy supplies its actual
  slots and product equality weight. Only the last factor also receives
  the equation weight and product coefficient.
- [fp64 slots](../../src/proof/reductions/fp64_bit_sumcheck/projection.rs)
  with the same width and low address share the low equality weights of
  their limb intervals. A limb spanning two rows contributes to both with
  the appropriate power of two. Each copy keeps its own high row and
  canonical Pallas digits, including when the scalar is zero.

### Verifying several proofs under one key

[`HinokiVerifier::verify_batch`](../../src/proof/verifier.rs) replays each
proof with its own transcript and public inputs. In a group of four, the
verifier walks the relation and available templates once, with separate
weights and accumulators per proof. The aligned binary evaluator places
corresponding field elements from the proofs in SIMD lanes on supported
targets. Each opening still checks its own Merkle paths and root.

The verifier returns one result per input. It verifies partial groups
individually. If a proof fails before the shared projection finishes, it
replays the group individually to identify the failures.

### Pallas and fp64 messages

After the header nonce, the circuit transcript supplies the coordinates
that batch the Pallas equations. Both sides absorb
`masked Pallas circuit reduction v3-upper-limb-bbcgi19`. The prover sends
the masked linear term. In a round of degree $d$ it sends the masked constant
and coefficients of degrees 2 through $d$. The running claim determines the
linear coefficient.

At the terminal point the prover sends the masked factors and two masked
operands per multiplication. For a single multiplication, sample $\tau$,
reject zero, and send the two sacrifice differences. For $m \ge 2$
multiplications, after the projection challenge, sample one Pallas point
$\rho$ with no work nonce and send the two evaluations $(u, v)$ from the
[batched triple check](#batched-multiplication-triples). The final challenge
batches the resulting mask checks after both evaluations are absorbed.

- A Pallas message is a canonical 32-byte encoding. The verifier rejects any
  other encoding and absorbs each message as it reads it.
- Pallas gate rounds of degree at most 256 sample 16 bytes for a 126-bit
  upper-limb Montgomery challenge. Higher-degree rounds and the other
  Pallas challenges, including $\rho$, reduce 64 sampled bytes modulo $p$.
- A work check samples a 32-byte seed from the transcript. Under the BLAKE2s
  domain `zcash/halo2-blake2s-bitz/work/v1`, hash the seed followed by the
  8-byte little-endian nonce. The first four digest bytes, read as a
  little-endian integer, must be below $2^{22}$ for 10 bits of work.
  The transcript then absorbs the nonce.
- A work check precedes the challenge of each gate sumcheck round, the
  projection challenge, and the final challenge that batches the mask checks.
  The single-triple sacrifice also samples its challenge without a nonce.

The prover sends 25 masked bridge sums of 8 bytes each. The verifier rejects
any masked sum at least $2^b$, where $b \le 63$ is the key's column width.
It absorbs each sum separately and samples 25 batching weights without a
work check.

In the [fp64 extension](../../src/fp64_field.rs), $u^2 = 2$. Encode $a + b u$
as two 8-byte integers, $a$ first. Both must be below $q$. For a challenge,
sample 16 bytes at a time until both coordinates are in range. Each bit
address coordinate gives one sumcheck round. The prover sends the masked
constant and quadratic coefficients, then an 8-byte nonce for the same
10-bit work check.

After the last round the verifier samples a 32-byte context from the circuit
transcript. The BitZ reduction and ring switch transcripts absorb it.

[Key generation](../../src/proof/keygen.rs) · [Prover](../../src/proof/prover.rs) · [Verifier](../../src/proof/verifier.rs) · [Lookup key declaration](../../../halo2_proofs/src/plonk/circuit.rs) · [Table validation](../../src/circuit/relation/mod.rs) · [Factored lookup checks](../../src/circuit/relation/split_lookup.rs) · [fp64 bit sumcheck](../../src/proof/reductions/fp64_bit_sumcheck.rs) · [Masked Pallas reduction](../../src/proof/reductions/masked_pallas.rs) · [Work check](../../src/proof/reductions/sumcheck.rs)

</details>

<details>
<summary>BitZ integer folds, fingerprints, and GKR</summary>

The fp64 opening uses
the first $r$ coordinates of the bit sumcheck point for the $2^r$ rows.
The remaining coordinates give column weights, scaled by the terminal
weight. The prover lifts the two coordinates of each row weight to integers.
Only arithmetic columns contribute fold sums, one per coordinate.

For one column and coordinate, write the fold as $s = \sum_i d_i b_i$.
With $g$ a generator of $B^\times$, the product tree has leaves
$1+(g^{d_i}-1)b_i$ and root $g^s$. A zero bit contributes $1$ and a one bit contributes
$g^{d_i}$. The fold bound keeps $s$ below the multiplicative group order
$2^{128}-1$.

The prover announces the column fold sums XORed with their pads.
The bridge column sums from before the bit sumcheck also have to recompose
the Pallas claim, including its mask corrections. The prover binds a masked
quotient for the multiple of the Pallas modulus in the lifted integer
equation. This fixes the integer residual before both sides derive three
distinct 64-bit primes from the transcript. Each prime gives a fingerprint
of the same equality. Two further congruences check the fp64 terminal claim by
recombining the column folds with the column weights and mask corrections, one
congruence per base-field coordinate.

GKR batches the column-fold products and the auxiliary products for these
congruences. Its leaf factors are affine in the witness and pad bits.
The verifier carries their weighted sum and the checks on the committed
product masks into the shared opening.

### BitZ reduction stream

The reduction stream has its own transcript, with the domain
`Halo2 BitZ reduction v2`. It absorbs the 32-byte context, the Merkle
root, the binding evaluations, the two-byte grid frame, and
the six-byte opening frame. The grid frame holds the base-two logarithms of
the row and column counts. If the relation has shared point selections
from indexed lookups, absorb `compact opening work v1`. Always absorb
`masked binary reduction v1` and `masked GKR products v2`, in that order.
The ring switch transcript absorbs those same two tags.

- An element of $\mathbb{F}_{2^{128}}$ is 16 bytes, and every 16-byte string
  is valid. A challenge is 16 sampled bytes.
- A masked column fold takes $\lceil (64 + r) / 8 \rceil$ bytes for $2^r$ rows.
  The verifier rejects a value of $2^{64 + r}$ or more. Each masked quotient
  is 3 bytes. The transcript absorbs every message as it is read.
- Each prime candidate is 8 sampled bytes with the top and bottom bits set.
  The transcript keeps a candidate that is prime and differs from the
  earlier primes, and absorbs it. The primes have no work check.
- An empty challenge block consumes no bytes. For a nonempty block, the work
  is $\lceil \log_2(3d) \rceil$ bits. Normally $d$ is the number of sampled
  challenges. The batched triple point $\rho$ is a single challenge with
  $d = 2m$ for $m$ triples, so it requires $\lceil \log_2(6m) \rceil$ bits.
  Under the BLAKE2s domain `Halo2 BitZ opening proof of work v1`, hash the
  transcript's current 32-byte digest, the bit count as 4 bytes, and the
  nonce as 8 bytes, in that order. Both integers are little-endian. The
  first eight digest bytes, read as a little-endian integer, must have at
  least that many leading zero bits. The transcript then absorbs the
  nonce as 8 bytes.
- BitZ and ring switch nonces occupy 2 bytes on the wire for keys with
  shared point selections and 8 bytes otherwise. Both forms enter the
  transcript as 8 bytes. The circuit and BEEP always use 8-byte nonces.

The prover sends the masked folds for the first coordinate across all
arithmetic columns, then those for the second. The transcript absorbs the
fixed-width little-endian values as one length-prefixed frame in wire order.
The prover sends the masked Pallas bridge quotient before sampling the
primes, then the three prime quotients and the two fp64 quotients.

For a grid of $2^r$ rows and $2^c$ columns, GKR samples a root block of
$c + 2$ challenges. One layer joins the two branches of product trees and
$r$ layers descend to the leaves. Each sumcheck round sends two masked
fields and samples one scalar. At each layer the prover sends two masked
children and samples the scalar that joins them. After the last layer,
sample the batched triple point $\rho$ and send $(u, v)$ for all $m = r + 1$
triples. One final block samples $m + 3$ weights, one for each masked
product and one for each of the three checks on the batched evaluations.

[BitZ bridge](../../src/pcs/bitz/mod.rs) · [Prime fingerprints](../../src/pcs/bitz/prime_fingerprints.rs) · [GKR](../../src/pcs/gkr/mod.rs) · [Challenge blocks](../../src/pcs/mod.rs)

</details>

<details>
<summary>Binary gate sumcheck</summary>

This stage runs after GKR if the compiled circuit has any binary bits.
Otherwise the GKR claim goes directly to the opening sumcheck.

The application specifies the gates and cell bindings
at key generation. The prover supplies the private binary inputs. In a
separated layout, the opening checks the bindings against canonical Pallas
encodings. Binary-only columns share the commitment but skip the arithmetic
column folds.

The ordinary product layer reduces the gates to a claim on their operands.
A circuit can also use intermediate products
without allocating committed bits for their outputs. The sumcheck then
reduces one more layer per dependency depth, deepest first.

### Binary gate messages

The ring switch transcript absorbs `masked binary gate sumcheck v1`
immediately after its header and the completed BitZ transcript digest.
For $g > 1$ gates, a block of $\lceil\log_2 g\rceil$ challenges batches
them. The following steps repeat for each product layer.

1. Send a masked starting value, the linear term for the ordinary layer.
2. For $n > 1$ products, run $\lceil\log_2 n\rceil$ rounds. Each sends
   masked constant and quadratic coefficients and samples one scalar.
3. Send two masked operands. For a circuit with only the ordinary layer,
   sample $\tau$ with the usual single-scalar work check, reject zero, and
   send the two sacrifice differences. Then sample the scalar that combines
   the operands with the running claim. For a circuit with temporary layers,
   sample that combining scalar immediately after the two masked operands.

With $m \ge 2$ layers, including the ordinary layer, sample the batched
triple point $\rho$ after the last layer and send $(u, v)$. The final
challenge block samples $m + 3$ weights. For the single-layer fallback,
the final block samples four weights.

For separated bindings, absorb `Halo2 BitZ binary cell bindings v1` and
sample a 32-byte seed for the binary weights stream. Read one 16-byte
weight per bit in binding order, starting at bit zero of each binding.
Finally absorb the arithmetic target and the binary target and sample one
scalar to combine the claims. Neither the seed nor that scalar needs work.

[Binary circuit](../../src/circuit/binary_circuit/mod.rs) · [Separated layout](../../src/circuit/relation/separated_binary.rs) · [Binary sumcheck](../../src/proof/reductions/binary_sumcheck.rs)

</details>

<details>
<summary>Masked ring switch and trace packing</summary>

| Prover | Verifier |
| --- | --- |
| Runs the masked binary opening sumcheck on the GKR claim combined with any binary circuit claim. Computes tensor slices locally and sends 128 masked trace-zero elements, then a blinded combination of the seeds. | Replays the sumcheck and checks all 128 traces. Samples the seed weights and a final batching challenge. The resulting inner product covers the data words, including the sumcheck masks, trace seeds and two blinding words. |

### Ring switch messages

The opening stream has the third transcript, with the domain
`Halo2 BitZ ring switch v2`. It absorbs the same header as the reduction
transcript, then its final 32-byte BLAKE2s digest as one message. The digest
binds the reduction messages, sampled values, and canonical 8-byte nonces.
The verifier derives it after consuming the entire reduction stream. The
proof still carries that stream. Both transcripts use the same challenge
blocks, work check, and nonce width.

After the optional binary gate reduction, the opening sumcheck
runs once per bit address coordinate. Each round sends the masked constant
and quadratic coefficients and samples one scalar. At the terminal point
$z$ the verifier scales the bit weights by the terminal weight and the
inherited mask weights by the product of the point's coordinates. It
appends the opening sumcheck's mask weights.

The prover sends 128 field elements, and the transcript absorbs them as one
length-prefixed frame in wire order. The verifier checks each trace is zero
before sampling a block of 128 challenges. The prover sends the blinded
seed combination, then the verifier samples one more scalar. This gives
the packed claim $\sum_i q_i M_i = t$ over $B$.

A final 32-byte sample from this transcript gives BEEP its context.
The rest of the opening stream is the BEEP proof.

### Soundness of the batch

The opening sumcheck derives the missing coefficient of each round from
the running claim. The verifier checks the work nonces and the traces
locally. BEEP authenticates the resulting packed claim.

For a fixed committed message, a false claim at the end of the sumcheck
gives a false packed claim, except with probability $2^{-128}$ in each of
the two rounds of trace packing. This is Theorem 4.3 of the bit packing
paper. Hinoki commits to all 128 seeds and adds the sumcheck masks as one
more linear term, and neither changes the argument.

Write $s_k$ for the committed seeds, $r$ and $b$ for the two blinding words,
and $Z_k$ for the value that the prover would send for bit $k$ without the
seed mask $s_k^2 + s_k$. If the claimed evaluation is wrong, some $Z_k$ has
trace one. The value $U_k$ that the prover sends has trace zero, or the
verifier rejects, and $s_k^2 + s_k$ always has trace zero. So
$E_k = U_k + Z_k + s_k^2 + s_k$ has trace one for that $k$ and is nonzero.
Every $E_k$ is fixed before the batch weights $\delta_k$ are sampled.

Let $A$ be the blinded combination that the prover sends, let
$D = A + r + \sum_k \delta_k s_k$, and let $\eta$ be the last challenge. The
packed claim holds exactly when
$\eta D = \sum_k \delta_k^2 E_k + r^2 + b + D^2$. If $D \neq 0$, a single
value of $\eta$ satisfies it. If $D = 0$, it reads
$\sum_k \delta_k^2 E_k = r^2 + b$. Squaring permutes the field, so the
weights $\delta_k^2$ are uniform and this holds with probability $2^{-128}$.
The commitment does not have to enforce $b = r^2$.

The argument takes the committed message as fixed. Tying that message to the
Merkle root through the binding evaluations and BEEP belongs to the composed
argument, which remains open.

[Ring switch](../../src/pcs/ring_switch/mod.rs) · [Trace packing](../../src/pcs/ring_switch/trace_packing.rs) · [Shared opening](../../src/pcs/mod.rs)

Frigo and shelat, *Sumcheck bit packing* (ePrint 2026/2770).

</details>

<details>
<summary>BEEP opening</summary>

The prover folds the masked message
$\widetilde M$. Both parties extend the weights $q_i$ to cancel the scaled
pad contributions, leaving $t$ unchanged. The prover maintains dense
weights. The verifier records the folds and batching weights and computes
the final weights for the terminal inner product.

### BEEP messages

The fourth transcript uses `Halo2 BEEP opening v2`. Absorb the same root
and policy fields as the witness binding transcript, then the binding
evaluations and the 32-byte context from the ring switch. Then absorb the occupied witness-word
count and three field vectors in order:

1. The packed-word equality point, with the low coordinate first.
2. The trace map's images of the polynomial basis, in increasing degree.
3. The affine, sumcheck and trace mask coefficients in commitment order.

Each count is a separate message containing an 8-byte little-endian integer.
Each field vector starts with its count and absorbs its fields as separate
messages. The occupied count takes a prefix of the equality table. Applying
the specified trace map to that prefix and appending the mask coefficients
gives the logical weights. The bound opening frame and `data_words` determine
the pad weights and zero padding. Both parties use these same derived
coefficients in BEEP. Absorb the target as the last statement message.

The previous encoding began the weights with a 16-byte field message. The
compact encoding has an 8-byte count as its first weight message. Transcript
length framing distinguishes the encodings before the first BEEP challenge.
Proofs must be generated and verified with the same statement encoding.

1. Check the batch nonce and sample three weights for the packed claim and
   the two initial binding evaluations.
2. For each fold, sample the DEEP points. Send two evaluations per point,
   then the constant and quadratic coefficients of the round polynomial.
   Check the fold nonce and sample $x$. Reject zero on each of the first
   four folds.
   Fold the message pairs at $x$. Check the batch nonce and combine the
   new claim with the interpolated evaluations using fresh weights.
3. After four folds, send the second root, sample its binding points and send
   their evaluations. Check the first query nonce, sample positions in the
   first tree and authenticate the complete 16-word rows. Check a batch
   nonce and batch the current claim, new evaluations and folded rows, in
   that order.
4. Repeat step 2 for `recursive_k` folds. Send the occupied prefix of the
   final message. Restore the zero suffix and check the terminal inner
   product. Check the second query nonce, sample positions in the second
   tree and authenticate the rows using the final message.

The first fold evaluates the interleaved lanes. Later folds use the ordinary
additive FFT basis. All BEEP work checks use the BitZ rule with 8-byte
nonces. At a level with $b$ positions outside the agreement threshold and
list bound $L$, fold work is $\lceil\log_2(b+1+2L)\rceil$ bits and batch
work is $\lceil\log_2 L\rceil$ bits. The batch after the first queries uses
the second level's list bound. Both query nonces use `query_grinding`.

For each query, take the low bits of a sampled binary-field element. Repeat
until the requested number of distinct positions is reached and sort them.
The proof gives the rows in that order, then the 32-byte siblings. Only the
second tree adds a 32-byte salt per row, after all siblings. Each second-tree
row omits the first lane with a nonzero fold weight. The verifier recovers
it from the final polynomial and absorbs the **complete** row.

The multiproof gives each sibling outside the queried paths, from the leaves
up and in increasing position order within a level. The verifier uses the
[Merkle hash domains](#hash-domains-and-byte-streams) above and rejects any
missing siblings or trailing bytes.

[BEEP opening](../../src/pcs/beep/mod.rs) · [Merkle multiproofs](../../src/pcs/commitment.rs)

</details>

<details>
<summary>Zero-knowledge masking</summary>

The Pallas and fp64 sumcheck messages use additive masks. Committed bit pads
mask bridge sums, column folds, and quotients. Committed multiplication triples
check products in the Pallas reduction, GKR and the binary gate reduction.
Checks from GKR, the binary sumchecks, and trace packing enter the shared
packed opening with their mask corrections.

### Batched multiplication triples

For $m \ge 2$ products in one reduction, the BBCGI19 check uses degree-$m$
polynomials $A$ and $B$ whose evaluations at nodes $0$ through $m-1$ are
the operand masks. The prover samples an independent blinding value for
each polynomial at node $m$. It commits to $A$ and $B$ at nodes $0$ through
$m$ and to the degree-$2m$ product $C = AB$ at nodes $0$ through $2m$.
These are $4m+3$ pad elements fixed by the witness root. In Pallas a node
is the corresponding field integer. In $B$ its integer label gives its
bit representation.

After the masked products, both sides derive $\rho$ from the transcript
and reject nodes $0$ through $2m$ before transmitting either evaluation.
The prover sends $u=A(\rho)$ and $v=B(\rho)$. Interpolation expresses the
checks $A(\rho)=u$, $B(\rho)=v$, and $C(\rho)=uv$ as linear equations in
the committed pads. The transcript absorbs both values before sampling the
challenge that batches these checks with the masked product checks.
The coefficient at node $m$ is nonzero for every accepted $\rho$, so
the fresh pads at that node blind both opened evaluations. [Binary masks](../../src/pcs/gkr/transcript_masks.rs) · [Pallas masks](../../src/proof/reductions/masked_pallas.rs)

### Fixed witness pad placement

For a second fold factor $s$, each final word covers a block of $16s$ words.
Let $L=16s$, either 128 or 256. The message starts with 3,072 pad words.
Round `data_words` up to a multiple of $L$ and place the data at
the **end** of those blocks. Witness masking adds a secret pad to
every word in the blocks, including any leading zero fillers. The suffix
after the last block stays zero.

The opening frame and `data_words` fix the pad that each word receives.
A proof carries no seed for the placement.

1. Words 0 through 1,279 hold independent random pads.
2. Words 1,280 through 3,071 form 112 groups of 16 words. The last word of
   a group holds an independent random pad. The other 15 are home slots.
3. Split the masked blocks into groups in message order. Count blocks of
   $L$ words from the start of the message. Before block 88 a group is 16
   consecutive words. From block 88 on a group is a whole block.
4. Group $i$ takes home slot $i \bmod 15$ of home group $\lfloor i/15
   \rfloor$. The prover samples a random pad at that home and adds it to
   every word of the group. A home slot without a group holds zero.
5. The verifier sets the weight at each home to the sum of the weights of
   its group. In characteristic two the copies of a pad cancel against its
   home, which preserves the inner product.

Before block 88 every row of 16 words has a pad of its own, so each lane
of the second code begins with 88 separately padded words.

Key generation requires a home slot for every group, which allows 1,680
groups. It also requires the disclosure count plus 16 to fit within the
pads that the placement holds, which number 1,392 plus one per group.
The 16-word allowance is for one closed row of the unsalted first tree.
The count includes binding and DEEP evaluations, fold coefficients, the
transmitted row values and the final prefix. Joint hiding of the placement
in both opening stages, with the closed rows whose hashes appear in the
multiproofs, remains part of the
[formalization work](https://github.com/zakura-core/common/issues/1283).

### Error budget

The implementation sets a 128-bit per-round target. Its work model counts
a $w$-bit nonce check as a cost of about $2^w$ hashes per new attempt. This
cost leaves the statistical error of a single attempt unchanged. The model
does not give an end-to-end bound for all rounds together.

The [BEEP policy](../../src/pcs/beep/mod.rs) derives the number of queries at
each level with integer arithmetic. Let $w$ be `query_grinding`.

| Opening profile | Dimension used for the threshold | Query count |
| --- | --- | --- |
| Explicit `~a-b` | Occupied prefix per lane, with slacks $2^{-a}$ and $2^{-b}$ | `distinct_queries` with budget $128 + 1 - w$ at each level |
| No suffix | Full lane, with slack $2^{-8}$ | `independent_queries` with budget $128 - w$, plus one query |

Both paths sample distinct rows. For explicit slacks the occupied prefix
includes the pad words and every complete masked block. It shrinks by the
fold factor at each level. Section 8 of the overview
lists the query counts for the pinned application keys.

BEEP Theorem 4.6 motivates the folding and code-switching
parameters. The implementation also uses initial binding evaluations,
interleaved first-fold evaluations, distinct queries, a direct final-message
check and proof of work. A composed argument must account for those choices
and link the earlier reductions to the same committed message.

[Fixed BEEP mask](../../src/pcs/beep/fixed_mask.rs) · [GKR masks](../../src/pcs/gkr/transcript_masks.rs) · [Trace-packing masks](../../src/pcs/ring_switch/trace_packing.rs) · [Pallas masks](../../src/proof/reductions/masked_pallas.rs)

</details>
