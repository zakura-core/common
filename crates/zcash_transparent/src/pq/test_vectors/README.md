# Bonsai reference vectors

These files contain public test material, never wallet secrets.

They are the `fixture-key-message-130` case of the Bonsai repository's
[`vectors/kat.json`](https://github.com/valargroup/bonsai/blob/b8e24e25e22a3353007d755ca36e3f3e7f217eb6/vectors/kat.json),
at the revision this crate depends on. That file's SHA-256 is
`558539d4886bf708ee7720dbc754013c0719710803880fc906a6f18c26559c1e`.

- `bonsai_ledger.seed` is 60 bytes: the case's `sk_seed`, `sk_prf` and `pk_seed`, in that
  order. The key is a regular one.
- `bonsai_ledger.pk` is the 40-byte public key, the same bytes as the repository's
  `vectors/pk.bin`.
- `bonsai_ledger_130.msg` and `bonsai_ledger_130.sig` are the repository's `vectors/130.msg`
  and `vectors/130.sig`, a 36-byte message and its 7,812-byte signature with no context.

The Bonsai repository checks that its reference signer produces exactly these bytes, that
its Ledger Nano S Plus research firmware reproduces `130.sig`, and that a separate Python
verifier accepts it.

To check the files against that revision, from this directory:

```sh
git clone https://github.com/valargroup/bonsai.git /tmp/bonsai
git -C /tmp/bonsai checkout b8e24e25e22a3353007d755ca36e3f3e7f217eb6
cmp bonsai_ledger.pk /tmp/bonsai/vectors/pk.bin
cmp bonsai_ledger_130.msg /tmp/bonsai/vectors/130.msg
cmp bonsai_ledger_130.sig /tmp/bonsai/vectors/130.sig
python3 -c 'import json, sys; c = next(c for c in json.load(open("/tmp/bonsai/vectors/kat.json"))["cases"] if c["name"] == "fixture-key-message-130"); sys.exit(open("bonsai_ledger.seed", "rb").read() != bytes.fromhex(c["sk_seed"] + c["sk_prf"] + c["pk_seed"]))'
```

The Rust tests derive the public key from the seed and compare it with the fixture, verify
the fixture signature, and check how this crate binds a signing context. They use the
bundled files and need no network access.
