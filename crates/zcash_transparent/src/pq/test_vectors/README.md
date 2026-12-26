# Bonsai reference vectors

These files contain public test material, never wallet secrets.

They are the `fixture-key-message-130` case of the Bonsai repository's
[`vectors/kat.json`](https://github.com/valargroup/bonsai/blob/e0878f97e41119da7b04e2f9074dc2242fa29c50/vectors/kat.json),
at the `zpq-blake2-160` 0.4.0-rc.3 release this crate depends on. That file's SHA-256 is
`fa06fb28292d49c3011a534a690dcce866311c1bcc60281a1870cebc550a0dbb`.

- `bonsai_ledger.seed` is 60 bytes: the case's 40-byte `secret` and 20-byte `pk_seed`, in that
  order. The key is a regular one.
- `bonsai_ledger.pk.hex` is the lowercase hex encoding of the 40-byte public key in
  `vectors/pk.bin`.
- `bonsai_ledger_130.msg` and `bonsai_ledger_130.sig` are the repository's `vectors/130.msg`
  and `vectors/130.sig`, a 36-byte message and its 7,812-byte signature with no context.

To check the files against that release, from this directory:

```sh
git clone https://github.com/valargroup/bonsai.git /tmp/bonsai
git -C /tmp/bonsai checkout e0878f97e41119da7b04e2f9074dc2242fa29c50
xxd -r -p bonsai_ledger.pk.hex | cmp - /tmp/bonsai/vectors/pk.bin
cmp bonsai_ledger_130.msg /tmp/bonsai/vectors/130.msg
cmp bonsai_ledger_130.sig /tmp/bonsai/vectors/130.sig
python3 -c 'import json, sys; c = next(c for c in json.load(open("/tmp/bonsai/vectors/kat.json"))["cases"] if c["name"] == "fixture-key-message-130"); sys.exit(open("bonsai_ledger.seed", "rb").read() != bytes.fromhex(c["secret"] + c["pk_seed"]))'
```

The Rust tests derive the public key from the seed and compare it with the fixture, verify
the fixture signature, and check how this crate binds a signing context. They use the
bundled files and need no network access.
