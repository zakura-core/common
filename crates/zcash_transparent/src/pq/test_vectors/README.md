# Bonsai reference vectors

These files contain public test material, never wallet secrets.

They are the `fixture-key-message-130` case of the Bonsai repository's
[`vectors/kat.json`](https://github.com/valargroup/bonsai/blob/zpq-sha2-160-v0.2.0/vectors/kat.json),
at the `zpq-sha2-160` 0.2.0 release this crate depends on. That file's SHA-256 is
`2e25d12b57c56290b0c9c8a88384c3db97b86bbd2853327e009cec4de0b12a4f`.

- `bonsai_ledger.seed` is 60 bytes: the case's `sk_seed`, `sk_prf` and `pk_seed`, in that
  order. The key is a regular one.
- `bonsai_ledger.pk` is the 40-byte public key, the same bytes as the repository's
  `vectors/pk.bin`.
- `bonsai_ledger_130.msg` and `bonsai_ledger_130.sig` are the repository's `vectors/130.msg`
  and `vectors/130.sig`, a 36-byte message and its 7,812-byte signature with no context.

The Bonsai repository checks that its reference signer produces exactly these bytes, that
its Ledger Nano S Plus research firmware reproduces `130.sig`, and that a separate Python
verifier accepts it.

To check the files against that release, from this directory:

```sh
git clone https://github.com/valargroup/bonsai.git /tmp/bonsai
git -C /tmp/bonsai checkout zpq-sha2-160-v0.2.0
cmp bonsai_ledger.pk /tmp/bonsai/vectors/pk.bin
cmp bonsai_ledger_130.msg /tmp/bonsai/vectors/130.msg
cmp bonsai_ledger_130.sig /tmp/bonsai/vectors/130.sig
python3 -c 'import json, sys; c = next(c for c in json.load(open("/tmp/bonsai/vectors/kat.json"))["cases"] if c["name"] == "fixture-key-message-130"); sys.exit(open("bonsai_ledger.seed", "rb").read() != bytes.fromhex(c["sk_seed"] + c["sk_prf"] + c["pk_seed"]))'
```

The Rust tests derive the public key from the seed and compare it with the fixture, verify
the fixture signature, and check how this crate binds a signing context. They use the
bundled files and need no network access.
