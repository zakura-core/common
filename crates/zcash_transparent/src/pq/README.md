# PQ transparent outputs

The optional `pq` feature provides Bonsai (ZPQ-SHA2-160) transparent spends behind a dedicated output
type. Its format and signature scheme are bytes of the output itself, so both are visible on
chain when the payment is made rather than when the receiver spends. These library APIs
activate no consensus rule. The Unified Address receiver that carries a commitment lives
in `zcash_address` and `zcash_keys`.

## Encoding

An output of the one format defined here is exactly `00 5s 20 <commitment>`, 35 bytes:
`OP_0 OP_<scheme> PUSH32(commitment)`. The commitment is `SHA-256(body)`, where the body is
an ordinary transparent script and carries no header of its own. A spending input is
push-only, pushes the body last, and pushes the body's arguments before it. All of the body
executes, and every signature operation receives those same bytes as its signing script.

The first two bytes are both opcodes rather than pushed data, so each costs one byte. That
is not economy for its own sake. A byte sitting loose in a script is not a field: the bytes
`0x01` through `0x4b` are push opcodes, and one in that position would swallow what follows
it and leave the commitment to be read as opcodes — which would also make the output's
signature-operation count depend on its hash bytes, since that count walks output scripts
opcode by opcode. `OP_0` and `OP_1` through `OP_16` are the only single bytes that denote a
small number without consuming what comes after, which is why SegWit spells witness versions
this way too, and which caps each of these bytes at seventeen or sixteen values.

Byte 0 names the **format** and byte 1 the **signature scheme** within it. Format 0 is the
only one defined here, and it fixes the commitment at a 32-byte `SHA-256`, so every output
defined by this document is 35 bytes. The two bytes are separate because they change for
different reasons: adding a signature scheme should not need a new format, and a format can
later change what the commitment *is* — a different hash, a different length — without
needing a second namespace.

The **namespace** is every script whose first byte is `0x00` or in `0x51`..`0x60`, whose
second byte is in `0x51`..`0x60`, and whose third byte is a direct push opcode
(`0x01`..`0x4b`) followed by exactly that many bytes and nothing more — so 4 to 78 bytes in
all. It deliberately claims far more than is defined, because a shape left outside it would
be spendable under the legacy rules and so could not be taken back later without a second
consensus change, while a shape inside it is refused from the start and stays available to
define. Everything inside it that format 0 does not define is **restricted**: a transaction
creating one is rejected and no spend of one is ever evaluated.

Anything outside the namespace — a second byte that is not a scheme opcode, a commitment
push that is not the shortest encoding of its payload, a trailing byte after the commitment —
is a legacy output and keeps the legacy rules. It is not a malformed PQ output, because
unlike under the previous marker those scripts really are spendable under those rules and may
already have an owner. A commitment *length* that format 0 does not fix is not one of those:
it is inside the namespace and restricted.

The format collides with nothing: Bitcoin's P2WSH is `OP_0 0x20 <32>` and Taproot is
`OP_1 0x20 <32>`, both 34 bytes with `0x20` as the second byte, so a 35-byte script whose
second byte is `0x51` matches no Bitcoin template and is shown as unknown rather than
mislabelled. Zcash has no witness programs, so no `OP_0`-led script is a standard template
here either. The other leading opcodes `OP_1`..`OP_16` are claimed as formats of this same
namespace rather than left free, which is what keeps a future format inside one set of rules
instead of needing a namespace of its own.

The two header bytes appear once, in the output. An earlier draft repeated them inside the
committed script so the commitment would cover them too; that cost three bytes in every
spend and a rule that the two copies agree, to bind something the signing context and the
transaction's v7 signature digest already bind. What it gave up by removing it:
the committed bytes are not self-describing, and the same thirty-two bytes could appear in
outputs of two schemes once a second is defined. Those would be separate
outputs, separately funded, and each is spent only by the rules its own output selects, so
nothing crosses between them — a signature made for one cannot authorize another, because
the context names both bytes and the signature digest covers the whole previous output.

Format 0, whose commitment is `SHA-256(body)`:

| Scheme | Parameter set | Public key | Signature | Commitment | Signing context |
| --- | --- | --- | --- | --- | --- |
| 1 | Bonsai (ZPQ-SHA2-160) | 40 bytes | 7,812 bytes | `SHA-256(body)` | `ZCASH/PQ/OUT/<network>` + `00 01` |
| 2–16 | undefined | — | — | — | — |

One parameter set is defined for now. Bonsai is a SPHINCS+-style hash-based signature with
160-bit hash values, specified in the draft ZIP "Post-Quantum Transparent Signature Scheme"
and implemented by the `zpq-sha2-160` crate, whose pinned
[specification](https://github.com/valargroup/bonsai/blob/b8e24e25e22a3353007d755ca36e3f3e7f217eb6/docs/spec.md)
gives the exact byte layout this crate verifies. A regular key (hardware wallets and phones) and
a custody key (busy servers) make the same signature format and share one verifier, but the
same seed gives a different public key in each mode, so a wallet keeps the mode with the
seed. A further parameter set would take the next free scheme number in this table.

The context's last two bytes are the format and the scheme. Both are there because scheme
numbering restarts in each format, so two formats will reuse scheme numbers; a context naming
only the scheme would let a signature made under one format verify under another.

`<network>` is `main`, `test` or `regtest`. Consensus branch identifiers are scoped to a
network upgrade rather than to a network, so no transaction digest separates mainnet from
testnet; the context does. A signature argument appends one strict transparent sighash
selector, which must be ALL, since only a v7 transaction can spend a PQ output. The caller
supplies the transaction signature digest. Bonsai signs the context's length as one byte,
the context, then the 32-byte digest. There is no additional application hash.

These two bytes are the lever for replacing any of this: the scheme selects the parameter
set and the signing context, and the format selects the commitment and the lengths it
implies. Within format 0, schemes and parameter sets are one to one, and the code relies on
that: a parameter set stands in for a scheme where that is convenient. A second format, or a
scheme that reuses an existing parameter set under a new commitment, is exactly the change
that ends it. Such a row must carry both bytes through `PqOutput` and key the signing context
on both, or two schemes would share a context.

Because the body carries no header, nothing in it says which parameter set may spend it.
The output decides: its scheme byte selects the parameter set, and the signing context and
the v7 digest both bind that byte, so a signature made under one scheme cannot authorize a
spend of an output naming another.

## The body

A body is an ordinary transparent script, and the output commits to it and to nothing else.
It is also the whole of what a spend runs: the input pushes the body last, the evaluator
checks it hashes to the output's commitment, and then that script decides what the spend
must supply. So the output says which rules apply, and the body says who may spend. Multiple
signers, timelocks and recovery branches are all just bodies, indistinguishable from one
another in an output.

Whoever will spend the output keeps its body; the payer never needs it, and is given only
the commitment. That is the same bargain as pay-to-script-hash, with the same consequence: a
body nobody kept is a coin nobody can spend.

An address is the one case where that bargain is not enough, because an address a wallet
hands out should be reproducible from the wallet's seed and the key's mode, so that restoring
them finds the funds. A key restored in the other mode has a different public key, and so a
different address. `single_key` fixes the body shape that makes that true — one public key and
one signature check — so the chain runs from the seed and mode to the address with nothing
else kept beside them, and a wallet that hands out addresses should commit to that body. Nothing in the
consensus rules requires it: a wallet that commits to any other body simply owns its backup.

## Rules

Two rules apply at different times, and both are the caller's to enforce.

**When an output is created.** `output::classify_created_output` returns `Pq` for an output
of a defined format and scheme, `Malformed` for a script in the namespace that format 0 does
not define — an undefined format, a commitment length format 0 does not fix, or an undefined
scheme within it — and `Legacy` for every other output, near misses of the namespace
included. Only a v7 transaction can create a `Pq` output, and the builder selects v7 for
one. A node activating this format rejects a transaction containing a `Malformed`
output, so neither a wallet nor a miner can mint one, and no such output can appear after
activation. This format is deliberately not
forward-compatible in the way an anyone-can-spend reserved program would be.

Legacy outputs stay creatable and spendable, for good. This format adds a namespace beside
them and bans nothing: an earlier draft used the marker's presence in the output to let a
node refuse to create legacy outputs from a chosen height, and that is no longer part of
it. Coins paid to a legacy output stay spendable under exactly the rules that spend them
today.

Everything the namespace claims and format 0 does not define — the other sixteen formats,
schemes 2 through 16, and every commitment length but 32 — is restricted in four places, so
none of them is a way in: a transaction creating one is rejected, such an output cannot be
spent, the legacy guard below covers the whole claimed shape rather than only what is
defined, and `ParameterSet` has no variant for an undefined scheme — the builder takes a
parameter set, not a script, so this library cannot construct one at all.

**When an output is spent.** `output::parse_output` recognizes a PQ output, and
`PqOutput::verify_spend` requires the last pushed script to match that output's commitment,
then executes it under the scheme's parameter set and context.
Undefined pairs and failed authentication reject; nothing falls back to ECDSA, and no
script argument can select or weaken the verifier. Spendability does not depend on the
height at which the output was created.

A PQ body checks signatures only with opcodes of its own: `OP_CHECKPQSIG` (`0xba`),
`OP_CHECKPQSIGVERIFY` (`0xbb`) and `OP_CHECKPQSIGADD` (`0xbc`). Legacy scripts read those
bytes as unknown opcodes, which fail when executed. The legacy `CHECKSIG`,
`CHECKSIGVERIFY`, `CHECKMULTISIG` and `CHECKMULTISIGVERIFY` are invalid anywhere in a PQ
body, executed or not, so no opcode means one thing in a legacy script and another in a PQ
one.

Every signature check in a PQ body is Bonsai. The checker requires a public key of
exactly the scheme's length and aborts on anything else, and the legacy checking opcodes
are refused, so one body cannot mix algorithms: "my PQ key, or my existing ECDSA key after
a timelock" is a body that can never be spent, by either branch. That is the intent — an adversary who
can forge ECDSA must have no path to the coins, which is also why no script argument can
select a verifier — but it costs the usual migration and recovery shape, which a legacy
P2SH script can express. Build a recovery path from several Bonsai keys instead. The same
check blocks the opposite shape too, a body requiring a Bonsai *and* an ECDSA signature,
which would be stronger than either alone; that one falls out of the rule rather than
having been weighed on its own.

PQ execution rules are fixed rather than flag-driven: `CHECKLOCKTIMEVERIFY` is always
enforced, every push in the input and every push the body executes must use its shortest
encoding, every item read as a number must be minimally encoded, `IF` and `NOTIF` take
only an empty item or `0x01`, and execution must end with exactly one stack item. These
deny a third party cheap edits to someone else's spend, since ZIP 248 leaves the
serialized input out of the transaction identifier: without them a true `OP_1` given to
`IF` could be respelled `OP_2`, or a false `OP_0` a pushed `0x00`, and the spend would
stay valid. The body's own pushes are committed and cannot be edited, but are held to the
same rule so a script has one spelling; a wallet must write bodies minimally, or a path
that executes a longer push cannot be spent. An item a body reads only for its truth
elsewhere (`VERIFY`, `IFDUP`, the final result) is not constrained, so a body should not
take one from its input. There are no interpreter flags to pass: this module verifies PQ
outputs and nothing else, so every other output keeps the evaluator, flags and limits the
caller already applies to it.

Transaction version: only a v7 transaction can spend a PQ output. Its digest commits to
the previous output and therefore directly to both header bytes and the commitment, and it
has a single signing mode, so there is one message to sign and one meaning for an input's
byte budget.

For a decoded transaction, use `TransactionData::verify_pq_input` in
`zakura-primitives` with feature `pq`. Supply the network, input index, and one trusted
previous output for each transparent input in transaction order. The verifier reads the
input script and locktime from that transaction and derives the digest, and refuses a
PQ spend in any version but v7. Only `PqInputStatus::Verified` accepts a PQ spend. `PqInputStatus::NotPq` identifies an output
outside the PQ namespace for ordinary script verification. The caller controls activation.

At the lower-level script API the message a signature signs comes from the caller's
digest callback, which must supply the ZIP 248 sighash variant 0 digest for the input. It
commits to every effect of the transaction (through the transaction identifier), to the
amount and script of every spent output, and to the input's position. It does not commit to
the input scripts of other inputs.

That digest does not depend on the hash type, so `SIGHASH_ALL` is enforced here and not
left to the callback: without the rule anyone relaying a transaction could change a
signature's hash type byte and leave it valid. A non-empty signature naming another hash
type fails the spend before any digest is requested.

The rule covers all three checking opcodes of a PQ body: `OP_CHECKPQSIG`,
`OP_CHECKPQSIGVERIFY` and `OP_CHECKPQSIGADD`. ZIP 248 names only the legacy opcodes. A byte
that is none of the six defined hash types is reported as an undefined hash type, where the
legacy evaluator's `SigHashAllOnly` flag reports it as not `SIGHASH_ALL`; the spend is
invalid either way.

## Signature checks and their budget

The size of a signature limits how many fit in a block, about 256 in 2 MB. That
bounds the verification work only if one signature means one check, which legacy script
does not guarantee: a script can copy a signature and check it again, and `CHECKMULTISIG`
tries keys in turn, so a 1-of-20 signed by the first key listed runs twenty checks. Within
the 201-operation limit one input could run 182 checks, a block more than a hundred times
the checks of an ordinary full one. PQ bodies therefore have two rules legacy scripts do not:

1. **`OP_CHECKPQSIGADD` replaces multisig.** `CHECKMULTISIG` and `CHECKMULTISIGVERIFY` are
   invalid anywhere in a PQ body, executed or not. `CHECKPQSIGADD` (as Bitcoin's BIP 342
   `CHECKSIGADD`) takes `sig n pubkey` and leaves `n` when `sig` is empty, `n + 1` when it is a
   valid signature. A non-empty signature that fails, under any checking opcode, makes the
   spend invalid; only an empty one is false. A 2-of-3 over keys A, B and C is

   ```
   <A> CHECKPQSIG <B> CHECKPQSIGADD <C> CHECKPQSIGADD 2 NUMEQUAL
   ```

   and is spent with a signature or an empty item for each key, A's on top. A k-of-n runs
   exactly k checks for k signatures, has no twenty-key limit, and costs one byte for each
   key that does not sign.
2. **A byte budget.** Each check run with a non-empty signature costs the scheme's
   signature size (7,812 bytes), charged before the check runs.
   A spend whose checks cost more than its whole serialized input, revealed body included,
   is invalid. An honest check is paid for by its own signature; a copy is a check with no
   bytes behind it; junk bytes buy checks only at the price of a signature. However its
   scripts are written, a block can demand at most its size divided by the signature size:
   about 256 checks, against 253 in an ordinary full block.

Scripts that check one signature twice fail unless the input's script, its pushed arguments
and revealed body together, is at least two signatures long (15,624 bytes). The outpoint and
sequence number around it do not count. No known script does it on purpose.
Wallets need the slot shape above for multisig, as Bitcoin wallets did for Tapscript.

`PqSpend::sig_op_count` reports the most checks a spend can run: the checking opcodes in
the body, all branches included, or what the budget pays for, whichever is fewer. Both are
upper bounds, since a body has no loops and no multisig. So a 2-of-20 counts 2. Do not use
the legacy counter on a PQ input or body: it stops at the input's large pushes and reads
the PQ checking opcodes as unknown opcodes worth nothing.

Hashing is not covered by the budget. Copying a large stack item and hashing it costs about
a hundred bytes hashed per input byte within the 201-operation limit, the same ratio legacy
scripts with 520-byte items already allow.

## Resource rules

The committed body is limited to 10,000 bytes, as any script is. Serialized input
arguments are limited to 512 KiB with at most 7,813 payload bytes per push (one signature and its mode byte). The main and
alternate stacks together retain the 1,000-item limit and additionally have a 1 MiB
payload limit, checked initially and after each instruction. The 201-operation limit is
unchanged, and each PQ checking opcode counts as one operation, executed or not. Fees use ZIP 317's
existing size rule, which already charges an 8 kB input for its bytes.

## Security argument and limits

The output commits to the algorithm, the exact key and signature encodings, and the
committed body. Per-scheme, per-network contexts separate these signatures from other
protocols, formats and networks. Malformed signatures, public keys and selectors abort, and
so does a non-empty signature that does not verify or has no digest; only an empty signature
with a correctly sized key evaluates false.

**A PQ output is claimable, not unspendable, wherever these rules are not active.** The
script is three pushes, so under legacy execution it leaves the truthy commitment on top of
the stack and is satisfied by an *empty* scriptSig: anyone takes the coins. This is the same
property that let SegWit ship as a soft fork, and it was accepted knowingly. `OP_RESERVED`,
which aborts legacy execution and would have made the output unspendable to any validator
lacking these rules, was considered and rejected for the marker: `OP_0` was chosen for the
SegWit idiom and because `OP_RESERVED` renders these outputs as invalid or burned in
script-aware tooling.

Three things carry the weight that marker would have carried, and none of them is optional:

1. `zcash_script`'s `Flags::PqOutputs`, which makes the legacy evaluator return
   `Error::PqNamespace` instead of running any `scriptPubKey` in the namespace, for every
   shape it claims and not only the defined ones. It does not touch a P2SH redeem script:
   a namespace script revealed there keeps the legacy rules, so turning the rules on
   cannot freeze a P2SH output whose hidden script has that shape. Such a script is not
   PQ-protected, since no arguments at all satisfy it, so a wallet must never build one.
   The flag must be set
   uniformly once these rules activate; setting it for some inputs and not others makes the
   same output spendable or not depending on the verifier. It does not protect an
   implementation that does not use this crate, nor code that evaluates a script component
   directly rather than through a two-component entry point.
2. The restriction on everything in the namespace that format 0 does not define, described
   under Rules.
3. Policy before activation: a wallet built on this library must not create a PQ output
   until the rules are active, and relay policy should treat the whole namespace as
   nonstandard. Before activation there is no node anywhere with these rules, so a PQ
   output created early is claimable by anyone until then, and policy is all that stands in
   the way.

What the marker does not do: it says nothing about the body, which stays hidden behind the
commitment until the spend. A body of `OP_TRUE` is anyone-can-spend, a body whose key is
the wrong length is unspendable, and a body of ordinary ECDSA operations is unspendable
here. No output rule can detect any of these when the payment is made, and only an output
type carrying its body in the clear could. Behind a commitment, body correctness remains
the receiver's responsibility.

The signature scheme's security level is not a claim about the whole transaction system. Existing transaction hashes, alternative branches, ordinary ECDSA operations, the
`SHA-256` commitment, caller validation and private-key custody all still constrain the
composed system, and a branch that permits a weaker authorization remains weaker. The
digest callback is a security boundary: a valid signature authorizes the digest it returns,
so the caller must supply the authentic previous output and amount and must reject invalid
transaction structure before returning one.

Key-generation and signature fixtures from the Bonsai repository, which its Ledger research
firmware reproduces, are documented in `test_vectors/README.md`. Dependency review, network activation, node admission, the
standalone address encoding, wallet derivation, signing-device support and production
resource qualification all remain outside this library change.
