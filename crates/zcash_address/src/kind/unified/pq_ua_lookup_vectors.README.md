# Post-quantum receiver vectors

`pq_ua_lookup_vectors.json` holds test strings for addresses that carry a post-quantum
(PQ) transparent receiver: ZIP 316 Revision 2 Unified Addresses with an item of the
provisional typecode `0x04`, whose 33 bytes of data are a scheme byte (Bonsai is `0x01`)
and the 32-byte commitment a PQ output stores on chain. The PQ typecode is provisional, so
every string here changes when the ZIP process assigns it.

## Provenance

`scripts/generate_pq_ua_lookup_vectors.py` writes the file. It does not call this crate or
any other Rust code: Bech32m, F4Jumble, CompactSize, the ZIP 316 item encoding and the
single-key commitment are implemented in it from their specifications. Before it writes
anything it checks its F4Jumble against the upstream vectors in
`f4jumble/test_vectors.rs` and its checksums against strings from BIP 173 and BIP 350. Each
Orchard and Sapling receiver in it is a real one from the ZIP 316 test vectors.

To regenerate the file, or to check it without writing, from the repository root:

```sh
python3 scripts/generate_pq_ua_lookup_vectors.py
python3 scripts/generate_pq_ua_lookup_vectors.py --check
```

Edit the generator, not the JSON. The script needs only the Python standard library.

## What a case says

Every case has a `name`, a `network` (`main`, `test` or `regtest`), the `address` string,
and a `note` saying what it tests. Two answers describe it:

- `ua_valid`: whether a ZIP 316 parser that knows the PQ receiver accepts the string for
  that network. Such a parser refuses a PQ receiver in a `zu` or Revision 0 address, or
  beside a P2PKH, P2SH or Sapling receiver, and ignores an unknown receiver beside it.
- `lookup_eligible`: whether the string is a lookup string, the form a wallet uses to name
  one PQ key to an indexer: a Revision 2 `tu` address for that network whose only data item
  is one PQ receiver, at most `max_lookup_length` characters long. An eligible case also
  gives the lowercase, metadata-free `canonical` string and the key it names: `format`
  (always 0), `scheme` and `commitment_hex`.

`probe` gives, per network, the lookup string of the all-zero commitment.

## Cases for integrators

The cases at the end of the file serve an exchange or other integrator that starts from a
public key held in a hardware security module:

- `bonsai_key`, on each network, is the lookup string of the published Bonsai
  known-answer public key in
  `crates/zcash_transparent/src/pq/test_vectors/bonsai_ledger.pk.hex`. It carries
  `public_key_hex` beside the commitment, so the whole path can be checked: the
  single-key body `PUSH40(key) OP_CHECKPQSIG` (`0x28 || key || 0xba`, 42 bytes), its
  commitment (BLAKE2b-256 personalized `ZcashIP273Script`), the receiver (scheme byte then
  commitment), and the address.
- `bonsai_key_and_orchard`, on each network, pays the same key beside an Orchard receiver:
  a valid payment address, but not a lookup string. It also carries `public_key_hex`,
  `format`, `scheme` and `commitment_hex`.
- `pq_unknown_scheme` on each network, and `pq_unknown_scheme_0` and
  `pq_unknown_scheme_255` on Mainnet, carry a scheme no parameter set defines yet. The
  address still parses and keeps the scheme byte; it is the sender that must refuse to pay
  a scheme it does not know.

A Bonsai key's mode (regular or custody) does not appear in its address. The same seed
gives a different key in each mode, and so a different commitment and address, but nothing
in the address says which mode made it. A wallet keeps the mode with the seed to find its
funds again.

## Where the vectors are checked

- `zakura-address` checks every case against its lookup parser and its general Unified
  Address decoder (`kind::unified::pq_lookup` tests).
- `zakura-transparent` checks each public-key case against its single-key commitment
  function and the address it decodes to (`pq::single_key` tests).
- `zakura-keys` checks that every valid case passes its strict decoder, which parses each
  Orchard receiver as a curve point.

Dependent crates read the file as `zcash_address::unified::pq_lookup::TEST_VECTORS_JSON`
with the `test-dependencies` feature. Copies outside this repository must be refreshed
from this file when it changes.
