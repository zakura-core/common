# Bonsai reference vectors

These files contain public test material, never wallet secrets.

They are the `fixture-key-message-130` case of the Bonsai repository's
[`vectors/kat.json`](https://github.com/valargroup/bonsai/blob/d4cdb9f2cf2027e746bfb42a3293c6653d6f5804/vectors/kat.json),
at the `zpq-blake2-160` commit this crate depends on. That file's SHA-256 is
`fac6339de5ed5ceab1fd81539498b69e6993250f801d823a1c0d066356c0ea9f`.

- `bonsai_ledger.seed` is 60 bytes: the case's 40-byte `secret` and 20-byte `pk_seed`, in that
  order. The key is a regular one: Bonsai pruning size 9.
- `bonsai_ledger.pk` is the 40-byte public key, the same bytes as the repository's
  `vectors/pk.bin`.
- `bonsai_ledger_130.msg` and `bonsai_ledger_130.sig` are the repository's `vectors/130.msg`
  and `vectors/130.sig`, a 36-byte message and its 7,812-byte signature with no context.

To check the files against that commit, from this directory:

```sh
git clone https://github.com/valargroup/bonsai.git /tmp/bonsai
git -C /tmp/bonsai checkout d4cdb9f2cf2027e746bfb42a3293c6653d6f5804
cmp bonsai_ledger.pk /tmp/bonsai/vectors/pk.bin
cmp bonsai_ledger_130.msg /tmp/bonsai/vectors/130.msg
cmp bonsai_ledger_130.sig /tmp/bonsai/vectors/130.sig
python3 -c 'import json, sys; c = next(c for c in json.load(open("/tmp/bonsai/vectors/kat.json"))["cases"] if c["name"] == "fixture-key-message-130"); sys.exit(open("bonsai_ledger.seed", "rb").read() != bytes.fromhex(c["secret"] + c["pk_seed"]))'
```

The Rust tests derive the public key from the seed and compare it with the fixture, verify
the fixture signature, and check how this crate binds a signing context. They use the
bundled files and need no network access.
