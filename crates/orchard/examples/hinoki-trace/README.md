# Serial synthetic Hinoki captures

Run from the Common workspace at the adapter commit. Use a new private directory
for each invocation.

```sh
cargo build --locked --release -p zakura-orchard --example hinoki-trace \
  --no-default-features --features hinoki-trace
for c in payment2-sk payment2-bonsai payment5-sk payment5-bonsai ks-auth ks-validity ks-orchard; do
  target/release/examples/hinoki-trace bundle --circuit "$c" --case synthetic-01 --tape 1 --compare-sink --out "artifacts/$c"
done
```

The example requires `hinoki-trace`. The recorder and deterministic entropy
source are thread-local. The example refuses to run if Orchard or Hinoki
was built with `multicore`, including through Cargo feature unification.
Keep captures private. They contain synthetic secret inputs, advice,
entropy and the full witness.
`--compare-sink` repeats the production recipe with the same entropy and the sink
disabled, then compares the proof bytes. A verification or construction error
exits before publishing a successful artifact.

`keygen` stops after the Orchard pin check and rejects `--compare-sink`
because it produces no proof. `prove` and `bundle` retain the key and
include preprocessing, proving and a call to the verifier. Vary the synthetic
case for different inputs and the tape for different proof randomness.

| Selector | Wallet circuit and authorization |
| --- | --- |
| `payment2-sk`, `payment2-bonsai` | 2×2 Ironwood Payment with a spending key or a Bonsai signature |
| `payment5-sk`, `payment5-bonsai` | 5×5 Ironwood Payment with a spending key or a Bonsai signature |
| `ks-auth` | Key-switch authorization using the host prover |
| `ks-validity` | 10×2 Ironwood validity for a key switch |
| `ks-orchard` | Old-Orchard spend for a key switch, with the wallet's input padding |

CI checks the seven wallet-facing selectors against the
[prover baseline](../../../../.github/fixtures/hinoki-prover.tsv). At synthetic
case 1 and tape 1, it compares the key digest, proof length, and proof SHA-256
across revisions. The full trace bundles stay in the runner's temporary
directory.

The Payment captures use `BonsaiJoinSplitKey` to prove and
`BonsaiJoinSplitVerifier` to verify. Key-switch captures use
`KeySwitchAuthKey`, `KeySwitchValidityKey`, and `KeySwitchOrchardKey`. Each
bundle checks one proof. A transaction verifier checks key-switch authorization
together with validity and any old-Orchard spends.

The `js2` selector remains available for reference Recovery traces. Its
ChaCha12 seed is the BLAKE2s digest of `hinoki-trace/js2/synthetic/v1` followed
by the little-endian u64 case number. The proof entropy tape is separate.

## Schema 2

| Artifact | Contents |
| --- | --- |
| `manifest.json` | Build revision, compiler, execution mode, advice layout, case, tape, geometry, file lengths and BLAKE2s transport digests |
| `compile/` | HAS1 assembly as documented in `trace/assembled.rs`, digest sections and binary compilation streams. `counts` gives bits, inputs, derived wires, gates, products and temporaries. |
| `key/` | Orchard domain, pinned key identity and relation digest, instance shape and BEEP frame. `grid` holds the row log, bit log and binary start. `groups` holds home, start and exclusive-end triples. |
| `run/` | Synthetic inputs, tape, entropy reads, advice, witness, reduction inputs, transcript events, serialized proof and verifier result |

Integers use little-endian encoding. The key grid and group entries are u64s.
The policy starts with active words, commitment domain, block size, occupied
prefix, independent pads and views. Each level then gives positions, queries,
fold work, batch work, binding samples and per-fold DEEP counts.

## Replaying the witness and the opening

`run/advice` uses `witness-reads-v1`. From `compile/program`, collect every
Read opcode whose cell is in the advice region. Sort the distinct physical
cell indices (column × rows + row) in ascending order. Each has one canonical
32-byte Pallas field encoding. Debug assertions can request additional cells
for copy diagnostics. The recorder excludes these extra cells and reports the
Hinoki build's `debug_assertions` setting separately.

The pinned PQZcash Lean workflow consumes `js2` and `ks-auth` from its
pinned Common revision. For JS2, it checks the 64 KiB chunk digests of `compile/shapes` against
`compile/binary`. It expands each shape at the recorded block placements
in `compile/binary` and compares the resulting records byte for byte with
`compile/derived` and `compile/gates`. For `ks-auth`, Lean checks the chunk
digests of those two lists directly against `compile/binary`. Bundle replay
evaluates the checked lists on the witness.

`run/events` starts with the initial binding, then the prover and verifier
transcripts. Each event has a one-byte tag, a u64 length and a payload.
Tags 0, 1 and 2 mean absorb, sample and start domain. When the BEEP opening
enters the nested witness-binding domain, save the opening state and replay
the binding in a fresh state. The empty tag 4 event restores the saved
opening state before batch work. Three tag 3 events at the end of each
opening carry full terminal rows, Merkle siblings and salts. Tags 3 and 4
are recorder metadata and never enter either transcript.

`run/wire` records seven payloads in proof order, each prefixed with its u64
length. `run/result` holds the production wire bytes. A single status byte
of 1 denotes verified success.

`run/ring-weights` contains one prover copy of the initial combined ring-switch
weight table. Its entries are 16-byte field encodings in column-major bit order.
It occupies 64 MiB for `js2` and 16 MiB for `ks-auth`. `run/ring-terminal` and
`run/ring-masks` concatenate prover and verifier copies of the terminal weight
and inherited mask coefficients, respectively. The dense table supports replay
of each ring-switch round from that input boundary.

The manifest reports the build's Git commit in `adapter`, with `-dirty`
for tracked changes and `unknown` when Git metadata is unavailable. Verify
the intended upstream ancestry separately against that commit, as in the
pinned Lean workflow. Build from a clean checkout for reproducible captures.
The transport digests check file integrity. The Lean checker validates the
mathematical contents at its stated input boundaries.

## Verifier fingerprints

Orchard's `recovery-fingerprint` feature enables the verifier fixture tests.
They export a stored proof's Hinoki verifier run as `Honest.lean`, the pinned
key as a `.key` file, and any rejected runs for that key.

| Export directories | Transaction verifier |
| --- | --- |
| `Payment`, `Payment5` | `BonsaiJoinSplitVerifier<2>`, `BonsaiJoinSplitVerifier<5>` |
| `KeySwitchAuthorization`, `KeySwitchValidity`, `KeySwitchOrchard` | `KeySwitchAuthKey`, `KeySwitchValidityKey`, `KeySwitchOrchardKey` |
| `SaplingRecovery` | `SaplingRecoveryKey` for Sapling withdrawals |

`KeySwitchAuthorization/Honest.lean` records verification of the pinned
hardware-device proof. The `Recovery` and `Recovery5` directories retain the
reference JoinSplit fixtures, including the reference verifier's rejection
coverage.

Set `ORCHARD_LEAN_RECOVERY_FIXTURE_DIR` to write the exports when running
`cargo test --release -p zakura-orchard --features recovery-fingerprint --lib --
recovery_fingerprint`. CI checks the export paths and SHA-256 digests against
[`.github/fixtures/recovery-verifier.sha256`](../../../../.github/fixtures/recovery-verifier.sha256).
