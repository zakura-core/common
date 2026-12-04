# PQ transparent outputs

The optional `pq` feature provides Bonsai (ZPQ-SHA2-160) transparent spends. A PQ output is
not a script: it is an entry of its own in the post-quantum lists of a v7 transaction's
transparent bundle (ZIP 248 type 0, variant 0), which `zakura-primitives` encodes
(`transaction::v7::PqParts`). This
crate holds what the spend rules need from such an output (`output::PqOutput`), the PQ script
evaluator's caller (`script`) and the canonical single-signer body (`single_key`). These
library APIs activate no consensus rule. The Unified Address receiver that carries a
commitment lives in `zcash_address` and `zcash_keys`.

## In the transparent bundle

PQ inputs and outputs exist only in v7 transactions, as two lists that follow the legacy
inputs and outputs in the transparent bundle's effecting data:

- **PQ inputs**: a count, then per input a previous outpoint and an `nSequence`, like a
  transparent input.
- **PQ outputs**: a count, then per output a value, a format byte, a scheme byte and a
  32-byte commitment.
- **Authorization**: after the legacy inputs' records, one record per PQ input, a
  `sighashInfo` and a `scriptSig` that pushes the spend's arguments and then the committed
  script (the *body*) last.
- **Value**: the transparent bundle's one `mValuePoolDeltas` entry covers both kinds: the
  value of all coins spent less the value of all outputs created. There is no separate
  value pool: PQ coins are transparent value.

The two counts are always written, so a v7 transaction with no PQ entries carries two zero
bytes there. The transaction identifier hashes the PQ lists' bytes into a digest of their own
(`ZTxIdPqTrnspHash`) that the transparent effects digest includes after the legacy digests,
and the authorizing data commitment does the same with the PQ input records
(`ZTxAuthPqTrnHash`). The bundle is omitted only when all four counts are zero. This layout
is a draft pending the ZIP 248 owners.

The format and the scheme are visible on chain when the payment is made, not when the
receiver spends, so a pair no rules define is rejected while the sender still holds the
coins: decoding a PQ output with an undefined pair fails.

**One set of unspent outputs.** PQ outputs share the transparent outpoint space. Output `j`
of the PQ outputs of transaction `T` is the outpoint `(T, n + j)`, where `n` is the number of
legacy outputs of `T` (zero without any); `v7::pq_outpoint` computes it. A
transparent input may spend only a legacy output and a PQ input only a PQ output. One
transaction cannot tell which kind an outpoint is, so a node stores the kind with each
unspent output and enforces this rule itself.

**Fail closed.** A PQ output is never a legacy script, so there is nothing for the legacy
rules to run and nothing an empty scriptSig can satisfy. Without the `pq` feature a non-zero PQ
input or output count is a decode error, so every parser rejects a transaction that carries a
PQ entry, while legacy-only transactions decode the same in both builds. ZIP 248 bundle type 7
is unregistered in every build. Without the feature the envelope cannot digest a
transparent payload that carries PQ entries either, so `Envelope::txid` fails on it rather
than taking a caller's digest for it; a tool built without the feature can still identify
such a transaction with `Envelope::txid_with_bundle_digests`, supplying the transparent
effects digest itself. With the feature PQ entries parse wherever v7 does, so
activation is the node's: a node must reject a transaction carrying any PQ input or output
before its own activation height. No legacy script has a special meaning: a legacy output that
happens to look like an earlier draft's PQ output (`OP_0 OP_1 PUSH32`) is an ordinary legacy
output under the ordinary rules.

## Format, scheme and commitment

Format 0 is the only format defined here, and it fixes the commitment at a 32-byte
`SHA-256` of the body. The format and the scheme are separate because they change for
different reasons: adding a signature scheme should not need a new format, and a format can
later change what the commitment *is* (a different hash, a different length) without a new
bundle type.

Format 0:

| Scheme | Parameter set | Public key | Signature | Commitment | Signing context |
| --- | --- | --- | --- | --- | --- |
| 1 | Bonsai (ZPQ-SHA2-160) | 40 bytes | 7,812 bytes | `SHA-256(body)` | `ZCASH/PQ/OUT/<network>` + `00 01` |
| 2 | Hybrid Bonsai + BIP 340 Schnorr (candidate) | 72 bytes | 7,876 bytes | `SHA-256(body)` | `ZCASH/PQ/OUT/<network>` + `00 02` |

Scheme 2 is a candidate: a Bonsai key and an x-only secp256k1 key, both of which must sign
(see `hybrid.rs`). Bonsai is a SPHINCS+-style hash-based signature with
160-bit hash values, specified in the draft ZIP "Post-Quantum Transparent Signature Scheme"
and implemented by the `zpq-sha2-160` crate, whose pinned
[specification](https://github.com/valargroup/bonsai/blob/b8e24e25e22a3353007d755ca36e3f3e7f217eb6/docs/spec.md)
gives the exact byte layout this crate verifies. A regular key (hardware wallets and phones)
and a custody key (busy servers) make the same signature format and share one verifier, but
the same seed gives a different public key in each mode, so a wallet keeps the mode with the
seed. A further parameter set would take the next free scheme number in this table.

The context's last two bytes are the format and the scheme. Both are there because scheme
numbering restarts in each format, so two formats will reuse scheme numbers; a context naming
only the scheme would let a signature made under one format verify under another.
`<network>` is `main`, `test` or `regtest`. Consensus branch identifiers are scoped to a
network upgrade rather than to a network, so no transaction digest separates mainnet from
testnet; the context does. Bonsai signs the context's length as one byte, the context, then
the 32-byte digest. Under scheme 2, the Schnorr half signs the `SHA-256` of those same bytes
with BIP 340.

Within format 0, schemes and parameter sets are one to one, and the code relies on that: a
parameter set stands in for a scheme where that is convenient. A second format reusing a
parameter set ends that; it must carry the format through `PqOutput` and key the signing
context on both bytes.

Because the commitment covers the body alone, the same thirty-two bytes could appear in
outputs of two schemes once a second is defined. Those would be separate outputs, separately
funded, and each is spent only by the rules its own output selects: the signing context names
both bytes and the signature digest covers every spent PQ output's format and scheme.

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

## Spending

`PqOutput::verify_spend` requires the last push of the input to hash to the output's
commitment, then executes that body under the scheme's parameter set and context. Failed
authentication rejects; nothing falls back to ECDSA, and no script argument can select or
weaken the verifier.

A PQ body checks signatures only with opcodes of its own: `OP_CHECKBONSAISIG` (`0xba`),
`OP_CHECKBONSAISIGVERIFY` (`0xbb`) and `OP_CHECKBONSAISIGADD` (`0xbc`). Legacy scripts read those
bytes as unknown opcodes, which fail when executed. The legacy `CHECKSIG`,
`CHECKSIGVERIFY`, `CHECKMULTISIG` and `CHECKMULTISIGVERIFY` are invalid anywhere in a PQ
body, executed or not, so no opcode means one thing in a legacy script and another in a PQ
one.

Every signature check in a PQ body uses the output's scheme: Bonsai under scheme 1, and
hybrid Bonsai + Schnorr under scheme 2. The checker requires a public key of exactly the
scheme's length and aborts on anything else, and the legacy checking opcodes are refused,
so one body cannot mix algorithms: "my PQ key, or my existing ECDSA key after
a timelock" is a body that can never be spent, by either branch. That is the intent — an adversary who
can forge ECDSA must have no path to the coins, which is also why no script argument can
select a verifier — but it costs the usual migration and recovery shape, which a legacy
P2SH script can express. Build a recovery path from several Bonsai keys instead. The same
check blocks the opposite shape too, a body requiring a Bonsai *and* an ECDSA signature.
Scheme 2 provides that as one hybrid key instead, so no body needs to express it.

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

For a decoded transaction, use `TransactionData::prepare_pq_inputs` in `zakura-primitives`
with feature `pq`, then `PreparedPqInputs::verify` for each PQ input. Preparation takes one
trusted previous output per transparent input and one trusted PQ output per PQ input, each
in input order, checks the counts and the transparent value pool delta against every coin
spent and created, legacy and PQ, and computes the parts of the
digest every PQ input shares, once per transaction. Verification takes the transaction, the
network and the index of the input among the PQ inputs; it reads the input script and locktime
from the transaction and finishes the digest in time proportional to that input, so checking
every input of a transaction is linear in its size. The prepared value holds no reference to
the transaction and can be shared between threads. The caller resolves outpoints, enforces
the coin-kind rule and controls activation. The caller also checks the transparent value pool
delta against the coins spent and the outputs created, of both kinds, for every transaction:
preparation checks it again only for a transaction it is given, which is one with PQ inputs to
verify, so a legacy input funding PQ outputs is checked by the caller alone.

**Signing.** A PQ input signs the v7 (ZIP 248) signature digest, extended for PQ inputs:
it commits to the transaction identifier (so to every effect, including every PQ input and
output), to the outputs the transparent inputs spend, to a digest of every PQ spent output's
value, format, scheme and commitment, and to the input's own previous outpoint, value,
commitment, sequence number and position among the PQ inputs. It signs in the transparent
bundle, and its context begins with the 16-byte tag `ZTxPqSigContext_`, which keeps it apart
from a legacy input's digest. It
does not commit to the input scripts of other inputs. A signature argument appends one strict
sighash selector, which must be `SIGHASH_ALL`.

That digest does not depend on the hash type, so `SIGHASH_ALL` is enforced here and not
left to the callback: without the rule anyone relaying a transaction could change a
signature's hash type byte and leave it valid. A non-empty signature naming another hash
type fails the spend before any digest is requested.

The rule covers all three checking opcodes of a PQ body: `OP_CHECKBONSAISIG`,
`OP_CHECKBONSAISIGVERIFY` and `OP_CHECKBONSAISIGADD`. ZIP 248 names only the legacy opcodes. A byte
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

1. **`OP_CHECKBONSAISIGADD` replaces multisig.** `CHECKMULTISIG` and `CHECKMULTISIGVERIFY` are
   invalid anywhere in a PQ body, executed or not. `CHECKBONSAISIGADD` (as Bitcoin's BIP 342
   `CHECKSIGADD`) takes `sig n pubkey` and leaves `n` when `sig` is empty, `n + 1` when it is a
   valid signature. A non-empty signature that fails, under any checking opcode, makes the
   spend invalid; only an empty one is false. A 2-of-3 over keys A, B and C is

   ```
   <A> CHECKBONSAISIG <B> CHECKBONSAISIGADD <C> CHECKBONSAISIGADD 2 NUMEQUAL
   ```

   and is spent with a signature or an empty item for each key, A's on top. A k-of-n runs
   exactly k checks for k signatures, has no twenty-key limit, and costs one byte for each
   key that does not sign.
2. **A byte budget.** Each check run with a non-empty signature costs the scheme's
   signature size (7,812 bytes for Bonsai, 7,876 for the composite), charged before the
   check runs.
   A spend whose checks cost more than its whole serialized input, revealed body included,
   is invalid. An honest check is paid for by its own signature; a copy is a check with no
   bytes behind it; junk bytes buy checks only at the price of a signature. However its
   scripts are written, a block can demand at most its size divided by the signature size:
   about 256 checks, against 253 in an ordinary full block.

Scripts that check one signature twice fail unless the input's script, its pushed arguments
and revealed body together, is at least two signatures long (15,624 bytes for Bonsai, 15,752
for the hybrid). The outpoint and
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
arguments are limited to 512 KiB, with at most one signature of the output's scheme and its
mode byte per push: 7,813 bytes for Bonsai and 7,877 for the composite. The main and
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

The bundle says nothing about the body, which stays hidden behind the commitment until the
spend. A body of `OP_TRUE` is anyone-can-spend, a body whose key is the wrong length is
unspendable, and a body of ordinary ECDSA operations is unspendable here. No output rule can
detect any of these when the payment is made. Behind a commitment, body correctness remains
the receiver's responsibility.

The signature scheme's security level is not a claim about the whole transaction system.
Existing transaction hashes, ordinary ECDSA spends elsewhere in the transaction, the
`SHA-256` commitment, caller validation and private-key custody all still constrain the
composed system. The digest is a security boundary: a valid signature authorizes the digest
it is given, so the caller must supply the authentic previous outputs and must reject invalid
transaction structure.

Key-generation and signature fixtures from the Bonsai repository, which its Ledger research
firmware reproduces, are documented in `test_vectors/README.md`. Dependency review, network
activation, node admission, the standalone address encoding, wallet derivation,
signing-device support and production resource qualification all remain outside this
library change.
