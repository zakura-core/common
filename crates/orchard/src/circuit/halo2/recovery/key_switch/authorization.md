The key switch authorization ZKP.

A key switch transaction carries two ZKPs. This is the one the hardware wallet
makes. A hardware wallet can't make an IronwoodJoinSplit proof, which shows
knowledge of the spending key `sk` and needs far more memory than the device has.
Instead it makes this much smaller proof: that it knows the `sk` behind a commitment `C` to
the wallet's keys. A spend circuit then opens `C` instead of deriving the keys
from `sk`.

This adapts ZIP 2005's `SoK^sk` (its `BindKeys^sk`, for keys with
`use_qsk = false`) by hiding the public keys behind `C`, as ZIP 2005's "Usage with
hardware wallets" hides `qk` behind `LinkCommit` for `SoK^qsk`. `BindKeys^sk`
takes the point `[ask] G^Orchard`, while `C` takes only its x-coordinate `ak`, as
the raw full viewing key encoding does. The sign normalization of `ask` in § 4.2.3
leaves that x-coordinate unchanged.

# Statement

Public inputs: `C : B^Y[64]` and a message `M : B^Y[32]`.

Witness: `sk : B^Y[32]`, `r : B^Y[32]` and `extra : B^Y[36]`.

The proof shows that:

- `ask = H^ask(sk)` and `[ask] G^Orchard` is not the identity
- `ak = Extract_P([ask] G^Orchard)`
- `nk = H^nk(sk)`
- `rivk_ext = H^rivk_legacy(sk)`
- `C = PRF^expand_r([D] || I2LEOSP_256(ak) || I2LEOSP_256(nk) || I2LEOSP_256(rivk_ext) || extra)`

The functions are those of § 4.2.3 and ZIP 2005, with `D = 0xFE`. The 96 bytes
after `D` are the raw full viewing key encoding of § 5.6.4.4, so
`C = PRF^expand_r([D] || fvk || extra)`. No constraint reads `M`. The proof binds
it through its transcript, as the JoinSplit binds `SigHash`, which makes the proof
a signature of knowledge on `M`.

In a key switch, `M` is the transaction's `SigHash`, and `extra` is its first
nullifier and then zeros (`KeyCommitmentExtra::for_key_switch`). No constraint reads
`extra`, and no validator checks it. It only makes each key switch's `C` differ, so
that nobody can link a wallet's key switches.

`C` is eight little-endian 64-bit words in the first instance column. `M` is two
little-endian 128-bit words in the second. The key's instance shape rejects any
other column length or a word out of range, so each `(C, M)` has one encoding.

# Constraints and code

| Constraint | Where |
|------------|-------|
| One `sk`, as 32 bytes, keys all three key derivations | `keys::legacy_key_limbs` assigns it once and hashes those same cells three times |
| `ask`, `nk` and `rivk_ext` are `PRF^expand_sk` with `0x06`, `0x07` and `0x08`, reduced modulo `r_P`, `q_P` and `r_P` to canonical limbs | `keys::legacy_key_limbs`, `prf_expand`, `ReductionConfig::reduce` |
| `ak = Extract_P([ask] G^Orchard)`, not the identity | `keys::spend_validating_key_x`: complete multiplication, and `require_nonzero` on `y` |
| `ak` is hashed as its canonical encoding below `q_P` | `ReductionConfig::base_words` in `KeySwitchAuth::synthesize` |
| `C` hashes `r`, `D`, `ak`, `nk`, `rivk_ext` and `extra` in that order | `KeySwitchAuth::synthesize`, `prf_expand` with `COMMITMENT_DOMAIN` |
| `C`'s eight words are the public words | `constrain_instance` in `KeySwitchAuth::synthesize` |
| Each BLAKE2b call is checked in the binary trace on the bytes the field circuit assigned | `binary_circuit` binds every captured call. Hinoki rejects a key that leaves one out |
| `M` is bound | The Hinoki transcript, and `instance_shape` |
| The layout, `TRANSCRIPT_DOMAIN` and `PROFILE` are the reviewed ones | `KeySwitchAuthKey::new` checks `KEY_DIGEST` |

# Security

**Hiding.** `PRF^expand` is a pseudorandom function (§ 4.1.2). Under a uniform,
secret `r`, `C` reveals nothing about the keys or `extra`. A wallet derives a
secret `s` as the first 32 bytes of `PRF^expand_sk([0xFD])`
(`TrapdoorSecret::from_spending_key`), then `r` as the first 32 bytes of
`PRF^expand_s([0xFC] || extra)` (`TrapdoorSecret::trapdoor`). So `r` looks uniform
to anyone without `s`, the wallet can recompute it to open `C` again, and each
`extra` gets its own `r`. The device gives `s` to the phone it pairs with, and both
derive `r`. Holding `s` gives away every `r` of the account, one for each `extra`.
With the viewing keys and an `extra`, which in a key switch is a public nullifier,
that shows which `C` is the wallet's. It's never enough to spend: `s` and `r` authorize
nothing, and proving this statement needs `sk`. Without `s`, two commitments with
different `extra` can't be linked, and the same `extra` gives the same `C`. The
proof hides `sk`, `r` and `extra` only as far as Hinoki's witness masking does, and
the `hinoki` crate still lists a complete zero-knowledge analysis as open.

**Binding.** Two openings of one `C` are a BLAKE2b-512 collision. The preimage is
injective: every field has a fixed width, `D` separates it from every other
`PRF^expand` input, and the circuit hashes only canonical key encodings. Finding a
collision takes about 2^256 work classically. ZIP 2005 ("QROM lift of the security
arguments") bounds a quantum attacker's chance at `O(q^3 / N)`, which is about
2^170 queries for a 512-bit output. Treating `PRF^expand` as a random oracle, as
ZIP 2005 does, also makes `C` collapse-binding, which is what ZIP 2005 asks of
`LinkCommit`.

**Signature of knowledge.** The authorization proof relies on Hinoki binding every
public input through the transcript. The JoinSplit relies on the same property
for `SigHash`. Changing either `C` or `M` fails verification.

**Opening profile.** The device proves with `PROFILE`, at 2^14 rows. Hinoki gives
each of the two query stages half of a 2^-128 error budget, so it derives each
stage's query count from a 129-bit target less the grinding bits
(`Policy::security` in the `hinoki` crate's BEEP opening). The JoinSplit's profile
uses the same rule. Both parameter sets fix Johnson slacks and stay inside
the Johnson radius. Each lane's code dimension is its occupied prefix, which
gives the effective rates below. The table compares the transaction's other
proof, which uses the JoinSplit's profile with a second fold of four variables,
with the device's authorization proof, at each key's size.

| Statement | Packed words | Effective rates | Query grinding | Queries (bits) per stage | With grinding |
|-----------|--------------|-----------------|----------------|--------------------------|---------------|
| Key switch validity | 2^17 | 7360/524288, 460/131072 | 18 | 37 (113.8), 28 (113.6) | 131.8, 131.6 |
| Key switch authorization | 2^13 | 424/8192, 53/8192 | 13 | 54 (116.1), 32 (116.8) | 129.1, 129.8 |

These are the opening's parameter targets, not a proof of the composed system's
soundness. The `hinoki` crate still lists a complete soundness analysis as open,
for both profiles alike.

**Security level.** `C` keeps the full 64-byte output, so it clears a 144-bit
collision margin, and it binds all of `extra`. The 128-bit parts are Hinoki's
round-by-round target and `M`.

# What a circuit that opens `C` must do

It hashes the same 96 key bytes, in the same order, under the same `D`. `C` then
fixes those bytes, but not how the opener reads them. Wherever the opener uses a
key as a field element, it must range-check `ak` and `nk` below `q_P` and
`rivk_ext` below `r_P`, so that each key has one encoding.

# Not yet assigned

- `D` (`COMMITMENT_DOMAIN`). It's unused among the `PRF^expand` inputs of § 4.1.2
  and the ZIPs, and needs an assignment in the specification.
- `0xFD` (`TRAPDOOR_SECRET_DOMAIN`), which derives `s` from `sk`, and `0xFC`
  (`TRAPDOOR_DOMAIN`), which derives `r` from `s`. They're unused in the same
  places. The statement reads neither, so changing one changes only the derived
  `r`.
- `TRANSCRIPT_DOMAIN`. It follows the JoinSplit's
  `zcash/ironwood-bitz-signed-recovery/native-pallas/v1`, and still carries this
  statement's earlier name, `key-binding`.

Changing `D` or `TRANSCRIPT_DOMAIN` changes `KEY_DIGEST`, the test vectors and the
stored device proof.
