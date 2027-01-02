# 0010. Choose a PCLMUL build by its linked callers as well as its kernels

The PCLMUL-only self-check uses 20 codegen units for Hinoki. On the
current build the resulting executable retains a separate scalar wrapper
and eleven identifiable direct calls, including the complete NovelBasis and
BinaryWeights caller images. Changing this setting requires rechecking the
linked artifact. The earlier experiment below explains why this profile
was selected. Its performance figures describe that particular revision.

## Original choice

Keep the release checks exact. For the port to Common `a71b2fe43`, use
20 codegen units for the Hinoki package in the PCLMUL-only build.
This setting keeps all 18 standalone field helpers and the sizes of the
three AVX2 nonce-search routines in this executable. It requires no source
annotations. This choice is specific to this revision. A distribution
build must use the same profile to reuse this evidence.

## Release-build experiment

Build the upstream revision with the Hinoki changes from this branch
through `12f9f4e1c`, using rustc 1.97.1, the locked workspace, and

```sh
RUSTFLAGS='-C target-feature=+pclmulqdq' cargo \
  --config 'profile.release.package.zakura-hinoki.codegen-units=20' \
  build --locked --release -p zakura-hinoki --features experimental-field \
  --target x86_64-unknown-linux-gnu --bin hinoki-self-check
```

Compare the functions in `binary_field_x86` with the checked profile on
`82058d492` including the same branch changes. Count code bytes without
the function address. A missing standalone symbol can indicate inlining.
The operation may still exist in several callers.

| Candidate on the newer source | Standalone | Identical bytes | Consequence |
|---|---:|---:|---|
| Default | 3 | 3 | Reprove or relocate fifteen helper boundaries. |
| Default plus `#[inline(never)]` on those fifteen | 18 | 6 | Nine sizes change. This also changes the Rust source. |
| 17 units | 3 | — | Most boundaries still missing. |
| 20 units | 18 | 13 | All helper lengths preserved. Two field wrappers change size. |
| 24 units | 17 | — | One boundary missing. |
| 32 units | 18 | 13 | All three nonce-search routines change size. |
| 64 units | 18 | 13 | Same two wrapper size changes as 20, more changes across Hinoki. |

With 20 units the five differing helpers use PC-relative references in
batch weights, interleaving, coset evaluation and both ring-switch rounds.
Normalizing branch targets and RIP displacements for comparison leaves
matching instruction listings. The proof still needs the actual bytes,
targets, constants and all caller contexts. In particular
`ring_switch_bind_and_packed_round` grows from 118 to 158 bytes and
`fold_sumcheck_dot_round` from 58 to 76. Treat a build that changes either
as unverified until checked again.

## Timing check

[Raw pairs](0010-timings.csv) compare each variant with the newer default
on an AMD Ryzen 7 PRO 8840HS. Run the entire self-check pinned to logical
CPU 4 with one Rayon thread. Warm each executable twice, then alternate
which executable runs first across 32 pairs. Check success on every run.
The `stable` variant in the CSV is the source annotation experiment.

| Variant | Default mean ms | Variant mean ms | Mean paired difference ms | Paired sample SD ms |
|---|---:|---:|---:|---:|
| Inline annotations | 155.91 | 155.72 | −0.19 | 20.00 |
| 20 units | 141.58 | 139.91 | −1.67 | 13.03 |
| 32 units | 99.09 | 97.99 | −1.11 | 12.04 |
| 64 units | 151.63 | 148.54 | −3.09 | 17.55 |

The small randomized circuit, process startup and concurrent compilation
limit this test. Compare within a row. These samples do not establish a
speed advantage or rule out a regression on production circuits.
