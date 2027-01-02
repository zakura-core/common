# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.14] - 2027-01-01

### Changed

- Changed the keys of Bonsai payments of 2 and of 5 notes, which now commit
  410,058 and 1,025,145 fewer witness bits for their membership paths. A proof
  made with an earlier key does not verify with the new one, and the reverse
  ([#1235](https://github.com/zakura-core/common/pull/1235)).
- Changed every Hinoki proof with the BEEP transcript: payment, key switch
  and Recovery proofs made before this change no longer verify. This change
  alone leaves the key digests as they were
  ([#1511](https://github.com/zakura-core/common/pull/1511)).
- Changed the key digests and the proofs of every payment, key switch and
  Recovery circuit with Hinoki's new check of multiplication triples. The
  device key of the key switch authorization changed too. Proofs do not verify
  across this change
  ([#1474](https://github.com/zakura-core/common/pull/1474)).

## [8.0.0-alpha.13] - 2027-01-01

### Added

- Added synthetic JoinSplit Recovery and key-switch authorization fixtures
  and the serial `hinoki-trace` example behind the `hinoki-trace` feature
  ([#1483](https://github.com/zakura-core/common/pull/1483)).
- Added the `recovery-fingerprint` feature, which builds the test drivers that
  export a Lean fixture and the key file of each pinned Hinoki key, and the
  rejected runs of the two-note Recovery key
  ([#1496](https://github.com/zakura-core/common/pull/1496)).

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Use `Rho::from_nf_old` to derive an output’s note randomness directly from its matching input nullifier
  ([#1277](https://github.com/zakura-core/common/pull/1277)).
- Withdraw Sapling notes with an extended spending key that was exported without
  its wallet's seed, up to the pre-quantum spend limit, through
  `SaplingRecoveryWitness::new_exported` and `single_exported`
  ([#1296](https://github.com/zakura-core/common/pull/1296)).
- Added `hardware_wallet::payment_message` and `hardware_wallet::PAYMENT_MESSAGE_BYTES`, the message that a Bonsai key signs for a payment: the transaction's `SigHash` and a range of its Ironwood input positions
  ([#1299](https://github.com/zakura-core/common/pull/1299)).
- Added `BonsaiJoinSplitKey::prove_with_spending_key`, which pays from Ironwood notes with their spending key instead of a Bonsai signature. The proof doesn't show which of the two authorized the payment
  ([#1329](https://github.com/zakura-core/common/pull/1329)).
- `Proof::heap_bytes` and `OpaquePayload::heap_bytes` report the capacity of
  their owned buffers ([#1344](https://github.com/zakura-core/common/pull/1344)).
- Added `hardware_wallet::{OneTimeKeyId, OneTimePurpose}`, which name a one-time
  key of an account, and `hardware_wallet::one_time_viewing_key`, which derives
  it ([#1434](https://github.com/zakura-core/common/pull/1434)).

### Changed

- Payment, recovery and key switch proofs use Hinoki's new format, without salts
  in the first Merkle tree. Proofs from earlier versions no longer verify
  ([#1072](https://github.com/zakura-core/common/pull/1072)).
- `KeySwitchOrchardKey::new` and `SaplingRecoveryKey::compile` check the
  compiled key against a pinned digest and return an error when it differs, as
  the other recovery keys do. A change to either circuit must regenerate its
  digest ([#1279](https://github.com/zakura-core/common/pull/1279)).
- Select `pq-shielded-proofs` for the PQ shielded proof implementation. The existing `recovery-proofs` feature continues to work
  ([#1292](https://github.com/zakura-core/common/pull/1292)).
- `SaplingRecoveryKey::prove` and `verify` take a `PreQuantumSpendLimit`, and a
  proof verifies only under the limit it was made with. The Sapling withdrawal
  circuit and its key digest changed, so earlier proofs no longer verify
  ([#1296](https://github.com/zakura-core/common/pull/1296)).
- A Bonsai payment signature now authorizes only the inputs in its signed range, instead of every input of its key in the transaction. `BonsaiAuthorization` has a new `inputs` field, and `prove` and `verify` of `BonsaiJoinSplitKey`, and `BonsaiJoinSplitVerifier::verify`, take the position of the JoinSplit's first input. Payment proofs and signatures from earlier releases no longer verify
  ([#1299](https://github.com/zakura-core/common/pull/1299)).
- The payment statement of `BonsaiJoinSplitKey` and `BonsaiJoinSplitVerifier` now also accepts a spending key. Payment proofs from earlier releases no longer verify
  ([#1329](https://github.com/zakura-core/common/pull/1329)).
- The payment circuit names one more word in each BLAKE2b mix of its signature
  check. Both payment key digests change, and a payment proof made with an
  earlier key no longer verifies. Building a payment key is about 9% faster on
  one core
  ([#1339](https://github.com/zakura-core/common/pull/1339)).
- Changed the Ironwood JoinSplit, payment and key switch circuits to refuse a
  note commitment or viewing key whose hash point equals its blinding point or
  the negative of it, or whose blinding point is the identity, as the pqzcash
  book's IronwoodJoinSplit statement does. Those circuits and their key digests
  changed, so earlier proofs no longer verify. The key switch authorization and
  Sapling withdrawal circuits are unchanged
  ([#1347](https://github.com/zakura-core/common/pull/1347)).
- The payment circuit checks its delegated PRFexpand hashes with temporary
  carries and no longer groups any of them. Both payment key digests change,
  and a payment proof made with an earlier key no longer verifies. A payment
  of 5 notes takes one first-level query fewer, and verifying a payment is
  about 11% faster for 2 notes and 5% faster for 5
  ([#1361](https://github.com/zakura-core/common/pull/1361)).
- Building a payment key takes less time on one core: the levels of the
  membership paths are built once and copied for each further note. Keys,
  key digests and proofs are unchanged
  ([#1373](https://github.com/zakura-core/common/pull/1373)).
- Payment, recovery and key-switch proofs use the new Hinoki opening
  transcript. Wallets and hardware provers need to upgrade with verifiers
  ([#1382](https://github.com/zakura-core/common/pull/1382)).
- Building a payment key takes less time: the signature check makes the wires
  of the signature where it reads them, and keeps the chains of a layer in one
  place. Keys, key digests and proofs are unchanged
  ([#1389](https://github.com/zakura-core/common/pull/1389)).
- Building a payment key or a key switch validity key takes less time with
  several workers: the generators that the circuit multiplies are got ready
  beside its synthesis, and the circuit is configured once. Keys, key digests
  and proofs are unchanged
  ([#1406](https://github.com/zakura-core/common/pull/1406)).
- Ironwood JoinSplit outputs now require exactly 1,952 bytes of opaque payload,
  including padding outputs ([#1421](https://github.com/zakura-core/common/pull/1421)).
- Updated witness masking for payment, recovery, and key-switch proofs.
  Upgrade wallet and device provers together with verifiers
  ([#1431](https://github.com/zakura-core/common/pull/1431)).
- `JoinSplitWitness::new` takes an optional `OneTimeKeyId`. With one, it spends
  Ironwood notes under that one-time key along with those at the account's
  external addresses, in a payment or a key switch. Pass `None` to spend as
  before ([#1434](https://github.com/zakura-core/common/pull/1434)).
- The payment and key switch validity circuits accept notes under one one-time
  key in the place of the internal key. Their key digests change, and a proof
  made with an earlier key no longer verifies
  ([#1434](https://github.com/zakura-core/common/pull/1434)).
- NU9 Ironwood JoinSplit outputs now carry exactly 1,690 opaque bytes.
  Rebuild and sign transactions made with the former 1,952-byte format
  ([#1456](https://github.com/zakura-core/common/pull/1456)).
- Changed the key of a payment of 5 notes: its first-level BEEP folds do 15
  bits of proof of work where they did 19, which makes proving faster. A
  proof made with the earlier key no longer verifies. The payment of 2 notes
  and the key switch keys are unchanged
  ([#1465](https://github.com/zakura-core/common/pull/1465)).
- Updated pinned Hinoki key digests, proof fixtures, and payment BEEP fold-work
  assertions for the tighter DKT26 schedule
  ([#1476](https://github.com/zakura-core/common/pull/1476)).
- Refresh the experimental Hinoki verifier key pins for the Pallas transcript
  upgrade and the proof fixtures for BEEP vector framing
  ([#1480](https://github.com/zakura-core/common/pull/1480)).
- Payment, recovery and key-switch proofs use the renamed Hinoki transcript
  labels. Wallets and hardware provers need to upgrade with verifiers
  ([#1482](https://github.com/zakura-core/common/pull/1482)).
- Updated payment, recovery, and key-switch proofs to Hinoki's v2 opening
  transcripts. Wallets and hardware provers need to upgrade with verifiers
  ([#1485](https://github.com/zakura-core/common/pull/1485)).

### Removed

- Removed the `mlkem1024` feature. `JoinSplitOutput::encrypt` is always
  available and no longer depends on ML-KEM
  ([#1424](https://github.com/zakura-core/common/pull/1424)).

### Fixed

- The debug output of `OrchardRecoveryPath` and `ClosedPoolPath` no longer
  shows the position, leaf and siblings of the note, which say which note of
  the pool a wallet holds
  ([#1281](https://github.com/zakura-core/common/pull/1281)).
- Fixed `JoinSplitOutput::encrypt` to fill the opaque payload with uniformly
  random bytes. It used a raw ML-KEM-1024 ciphertext, which can be told apart
  from random bytes and from a Kemeleon encoding
  ([#1424](https://github.com/zakura-core/common/pull/1424)).

## [8.0.0-alpha.10] - 2026-12-28

### Changed

- Verifying a five-note Bonsai payment now takes about 3% less time on
  Apple silicon and about 10% less in the default x86-64 build
  ([#1151](https://github.com/zakura-core/common/pull/1151)).
- Updated the keys for two-note and five-note Bonsai payments. The circuits
  commit to about 32,000 fewer witness bits. Regenerate pending proofs with
  the new keys. Old and new keys cannot verify each other's proofs
  ([#1176](https://github.com/zakura-core/common/pull/1176)).
- Sign Ironwood payments with the new `BONSAI_V2.context`,
  `Zcash Ironwood spend`. The signing context and the key derivation change
  below also affect both payment keys
  ([#1252](https://github.com/zakura-core/common/pull/1252)).

### Removed

- Removed the spending-key JoinSplit proof API. Use a key switch for legacy notes and a Bonsai signature for payments ([#1256](https://github.com/zakura-core/common/pull/1256)).

### Security

- `hardware_wallet::bonsai_viewing_key` now derives `rivk_ext` from a Bonsai key under
  a first byte of its own, `0x0E`, instead of the one that ZIP 2005 gives keys from
  `qsk`. The personalization of `qk` is now `ZcashBonsaiLt_qk`. Every shielded
  address that commits to a Bonsai Lite key changes
  ([#1252](https://github.com/zakura-core/common/pull/1252)).

## [8.0.0-alpha.9] - 2026-12-27

### Added

- Added an experimental ZKP behind the `recovery-proofs` feature, with which a
  key switch spends up to 10 notes of the closed Orchard pool from viewing keys
  that open its `KeyCommitment`. See `circuit::KeySwitchOrchardKey`, and
  `hardware_wallet::OrchardRecoveryNotes` for the device's side
  ([#1110](https://github.com/zakura-core/common/pull/1110)).

### Changed

- `circuit::KeySwitchValidityKey::verify` now also takes the
  `KeySwitchOrchardKey` and the key switch's proofs for Orchard notes, which may
  be none ([#1110](https://github.com/zakura-core/common/pull/1110)).
- `circuit::KeySwitchValidityKey::verify` now takes the authorization proof as
  bytes, so a caller that holds only the encoded transaction needs no copy
  ([#1140](https://github.com/zakura-core/common/pull/1140)).
- Fold the second BEEP commitment of the payment and key switch validity
  proofs by 16 instead of 8. The proofs shrink by about 0.6 kB and 3.7 kB for
  payments of 2 and 5 notes, and by 4.5 kB for the key switch. Their key
  digests change, and proofs made before this no longer verify
  ([#1148](https://github.com/zakura-core/common/pull/1148)).
- Changed the Hinoki keys of the Orchard recovery and Sapling recovery circuits: a proof made with an earlier key does not verify with the new one. The keys build 3% to 10% faster
  ([#1165](https://github.com/zakura-core/common/pull/1165)).
- Ironwood hardware wallet payments use Bonsai Lite with 17 FORS trees and
  8,954-byte signatures. Regenerate Lite keys and signatures made with the
  previous 18-tree layout ([#1186](https://github.com/zakura-core/common/pull/1186)).
- Changed the keys of Bonsai payments of 2 and of 5 notes, which now commit about
  98,000 fewer witness bits. A proof made with an earlier key does not verify with
  the new one, and the reverse
  ([#1201](https://github.com/zakura-core/common/pull/1201)).
- Building a payment key is faster: the distinct blocks of its binary circuit
  are built in parallel
  ([#1221](https://github.com/zakura-core/common/pull/1221)).

### Removed

- Removed the experimental `backend-sensei` feature and the Sensei backend it
  selected. The backend was experimental and unsupported, so removing it is
  not treated as a breaking change. Builds that use the default features or
  select `backend-halo2` explicitly are unaffected
  ([#1180](https://github.com/zakura-core/common/pull/1180)).

## [8.0.0-alpha.8] - 2026-12-26

### Added

- Prove and verify recovery of one or two funded Sapling or Orchard notes under a frozen
  root. A wallet with a single funded note pairs it with a filler without value.
  Sapling recovery rejects parent keys at the maximum derivation depth
  ([#1136](https://github.com/zakura-core/common/pull/1136)).

### Changed

- Moved Ironwood JoinSplit payment types into `circuit::ironwood_joinsplit`.
  Use `SpendingKeyJoinSplitKey` for spending-key proofs and `BonsaiJoinSplitKey`
  for payments authorized by a Bonsai signature
  ([#1097](https://github.com/zakura-core/common/pull/1097)).
- Reduced the time to build a join-split Recovery key by about a sixth when
  a second worker is free. The build peaks about 100 MB higher in memory.
  The key is unchanged
  ([#1099](https://github.com/zakura-core/common/pull/1099)).
- Reduced the time to build the payment key, both key switch keys and the
  Orchard recovery key when a second worker is free, by 5% to 27%. The keys
  are unchanged
  ([#1100](https://github.com/zakura-core/common/pull/1100)).
- Changed the key digests of the Ironwood Recovery, Payment and key switch
  circuits, and the shipped device key, to follow the new Hinoki digest
  ([#1109](https://github.com/zakura-core/common/pull/1109)).
- Changed the key digests of the Ironwood Recovery, Payment and key switch
  validity circuits, which now hold each distinct block once. These keys are
  built faster
  ([#1111](https://github.com/zakura-core/common/pull/1111)).
- Changed the key digests of the Ironwood Recovery, Payment and key switch
  circuits, and the shipped device key, to follow the new Hinoki digest
  ([#1112](https://github.com/zakura-core/common/pull/1112)).
- Changed the key digests of the Ironwood Recovery, Payment and key switch
  circuits, and the shipped device key, to follow the new Hinoki digest
  ([#1115](https://github.com/zakura-core/common/pull/1115)).
- Changed the key digests of the Ironwood Recovery, Payment and key switch
  validity circuits, whose hash compressions are now blocks of their own.
  These keys are built faster
  ([#1119](https://github.com/zakura-core/common/pull/1119)).

## [8.0.0-alpha.7] - 2026-12-26

### Added

- Added `note_encryption::JoinSplitOutput`, which encrypts, rebuilds and recovers the
  outputs of an IronwoodJoinSplit. Encryption and reconstruction reject non-V3 notes
  with `BuildError::InvalidNoteVersion`. The new `mlkem1024` feature enables encryption
  and generates a 1,600-byte opaque payload using a throwaway ML-KEM-1024 key.
  The note itself still uses ECDH
  ([#1039](https://github.com/zakura-core/common/pull/1039)).
- Added `NoteEncryptionDomain::for_rho`, for outputs that are not part of an Action, and
  made `bundle::commitments::hash_ironwood_opaque_payload` public. The new
  `bundle::commitments::hash_opaque_payload_hashes` computes the payloads digest from
  one 32-byte `OpaquePayloadHash` per output in transaction order
  ([#1039](https://github.com/zakura-core/common/pull/1039)).
- Added `JoinSplitRecoveryProof::into_bytes` and
  `JoinSplitRecoveryKey::verify_bytes` so callers can transfer or verify
  encoded recovery proofs without copying the proof buffer
  ([#1077](https://github.com/zakura-core/common/pull/1077)).

### Changed

- Experimental Ironwood Recovery now inlines eligible private arithmetic for
  both 2×2 and 5×5 JoinSplits. Regenerate keys and proofs for both sizes.
  Public inputs and the BEEP profile are unchanged
  ([#1038](https://github.com/zakura-core/common/pull/1038)).
- Updated the key switch device key and its pinned digest for the new
  Hinoki encoding. Replace stored copies of the old device key
  ([#1083](https://github.com/zakura-core/common/pull/1083)).

## [8.0.0-alpha.6] - 2026-12-25

### Added

- Added `circuit::{JoinSplitRecoveryKey, JoinSplitRecoveryWitness,
  JoinSplitRecoveryInput, JoinSplitRecoveryStatement, JoinSplitRecoveryProof,
  JoinSplitRecoveryWitnessError}` behind the `recovery-circuit` feature. A
  wallet uses them to build and prove the experimental IronwoodJoinSplit
  recovery statement for 2×2 or 5×5 JoinSplits from its spending key, notes
  and Merkle paths. A validator verifies the proof from its public statement
  and the transaction digest
  ([#1042](https://github.com/zakura-core/common/pull/1042)).
- Added `circuit::RecoveryPath::{new, root}` and `circuit::MissingLeftSibling`
  behind the `recovery-circuit` feature, so that a wallet can build a path from
  its siblings without the whole tree
  ([#1042](https://github.com/zakura-core/common/pull/1042)).

### Changed

- `JoinSplitKey<2>` is built over 8,192 rows instead of 65,536, which takes
  less memory. Its key digest changes, so provers and verifiers need the same
  version, and 2×2 payment proofs from earlier versions no longer verify
  ([#1068](https://github.com/zakura-core/common/pull/1068)).

### Fixed

- Restored construction of the experimental payment and key switch validity
  keys, which failed in 8.0.0-alpha.5. The pinned digests now match the
  circuits after the recovery tree hash changed
  ([#1055](https://github.com/zakura-core/common/pull/1055))

## [8.0.0-alpha.5] - 2026-12-25

### Added

- Added `circuit::JoinSplitKey` and `circuit::JoinSplitVerifier` behind the
  `recovery-circuit` feature. They prove and verify the experimental IronwoodJoinSplit
  payment ZKP for 2 or 5 notes at addresses that commit to a Bonsai Lite key.
  `circuit::BonsaiAuthorization`, that key and its signature, authorizes a payment and
  stays private. The hash that ties an address to the key and the transcript domain are
  placeholders until they are assigned
  ([#1000](https://github.com/zakura-core/common/pull/1000)).
- Added `hardware_wallet::bonsai_viewing_key`, which gives the viewing key of a wallet's
  addresses that commit to a Bonsai key
  ([#1000](https://github.com/zakura-core/common/pull/1000)).
- Added `circuit::OrchardRecoveryBenchmarkFixture` and
  `circuit::SaplingRecoveryBenchmarkFixture` behind `recovery-circuit`.
  They model spending notes from closed pools without creating Ironwood
  notes ([#1008](https://github.com/zakura-core/common/pull/1008),
  [#1013](https://github.com/zakura-core/common/pull/1013),
  [#1043](https://github.com/zakura-core/common/pull/1043)).
- Added `circuit::{KeySwitchAuthKey, KeySwitchAuthProof}` behind the
  `recovery-circuit` feature. They prove and verify the experimental key
  switch authorization ZKP that a hardware wallet makes: knowledge of a
  spending key whose full viewing key, with 36 caller-chosen bytes, opens a
  64-byte commitment, bound to a 32-byte message. A proof is about 60 KB
  ([#958](https://github.com/zakura-core/common/pull/958)).
- Added the `hardware-wallet` feature and its `hardware_wallet` module, which
  needs no prover and builds without `std`: `KeyCommitment`,
  `KeyCommitmentExtra` and `KeyCommitmentTrapdoor` (also re-exported from
  `circuit`), `TrapdoorSecret`, the secret a device shares with its phone,
  which derives each trapdoor from the committed bytes, `DeviceSecrets`, which
  derives a device's Bonsai secrets and that secret from its spending key, and
  `BonsaiProfile` with `BONSAI_V2`, whose public key the commitment binds.
  `KeyCommitmentTrapdoor`, `TrapdoorSecret` and `DeviceSecrets` overwrite their
  secrets when dropped. The domain bytes, the transcript domain and the payment
  signing context are placeholders until they are assigned
  ([#958](https://github.com/zakura-core/common/pull/958)).
- Added the `test-device-key` feature, which the key switch authorization tests
  need to write the device prover's data again
  ([#958](https://github.com/zakura-core/common/pull/958)).
- Added the `key-switch-device` feature and its `hardware_wallet::device`
  module, which builds without `std`: the key switch authorization prover a
  hardware wallet runs. `KeySwitchDeviceKey::decode` reads the statement's
  low-memory key, which `device::KEY` and `device::FRAMES` ship, and rejects
  any bytes but `device::KEY`'s by a pinned digest. `synthesize` builds the
  witness from the spending key, and `synthesize_for_key_switch` builds a key
  switch's, deriving the committed `extra` and its trapdoor from the
  transaction's first nullifier. `KeySwitchWitness::prove` proves it with
  Hinoki's low-memory prover. The proof's only randomness comes from the
  `device::Device` it is given, which lends that and cache memory. The prover
  reads the schedule frames from `device::FRAMES` itself, and
  `KeySwitchAuthKey::verify` checks the proof. The witness overwrites its copy
  of the BLAKE2b input bits, which hold the spending key, when it is dropped.
  `device::KEY` (267,330 bytes) and `device::FRAMES` (170,273 bytes) are
  read-only data that only this module reads
  ([#960](https://github.com/zakura-core/common/pull/960)).
- Added `circuit::KeySwitchValidityKey` behind the `recovery-circuit` feature. It
  proves and verifies the experimental key switch validity ZKP that a wallet makes
  from viewing keys: an IronwoodJoinSplit of 10 inputs and 2 outputs whose keys open
  a public `KeyCommitment`. `KeySwitchValidityKey::verify` checks any number of them
  against one key switch authorization ZKP. The transcript domain is a placeholder
  until it is assigned ([#979](https://github.com/zakura-core/common/pull/979)).
- Added `circuit::{JoinSplitWitness, JoinSplitInstance}`, which build a JoinSplit and
  hold its public values, and `circuit::{RecoveryTree, LegacyLeaf, RecoveryPath,
  RecoveryAnchor}`, the rehashed note commitment tree that it spends from, behind the
  `recovery-circuit` feature ([#979](https://github.com/zakura-core/common/pull/979)).
- Added `hardware_wallet::KeyCommitmentExtra::for_key_switch`, which gives each key
  switch its own `KeyCommitment` from the transaction's first nullifier, and
  `hardware_wallet::{KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS}`
  ([#979](https://github.com/zakura-core/common/pull/979)).
- Added `hardware_wallet::JoinSplitNotes` behind the `hardware-wallet` feature. It
  rebuilds the nullifiers, commitments and value balance of an IronwoodJoinSplit
  from its notes, without `std` or a prover, so a hardware wallet can check what it
  approves ([#997](https://github.com/zakura-core/common/pull/997)).

### Changed

- Each Ironwood variant 2 Action now carries exactly 1,600 bytes. Builders
  accept checked payloads without a separate length argument
  ([#1005](https://github.com/zakura-core/common/pull/1005)).
- Changed experimental recovery trees to BLAKE2s-256. Ironwood, Orchard and
  Sapling each use a distinct pool tag. The salt encodes the layer and
  leftmost leaf position. Nodes with no right child hash only the left child.
  The final public limb of the Ironwood anchor now holds 64 bits.
  Regenerate recovery trees, keys and proofs
  ([#983](https://github.com/zakura-core/common/pull/983),
  [#1023](https://github.com/zakura-core/common/pull/1023),
  [#1024](https://github.com/zakura-core/common/pull/1024),
  [#1047](https://github.com/zakura-core/common/pull/1047)).
- Reduced the cost of Ironwood recovery by sharing hash rounds and saving
  two active words per input. The experimental keys also reflect the new
  Hinoki transcript and commitments ([#981](https://github.com/zakura-core/common/pull/981),
  [#982](https://github.com/zakura-core/common/pull/982),
  [#993](https://github.com/zakura-core/common/pull/993),
  [#1049](https://github.com/zakura-core/common/pull/1049)).
- `circuit::RecoveryBenchmarkFixture` takes the number of notes as a const
  parameter, behind the `recovery-circuit` feature. It proves the experimental
  IronwoodJoinSplit statement with 2 or 5 inputs and as many outputs
  ([#978](https://github.com/zakura-core/common/pull/978)).
- `hardware_wallet::JoinSplitNotes` takes a second size, so that a JoinSplit can have
  fewer outputs than inputs ([#979](https://github.com/zakura-core/common/pull/979)).

## [8.0.0-alpha.4] - 2026-12-23

### Added

- Added the `recovery-circuit` feature, which gates an experimental model of
  the ZIP 2005 recovery circuit, the IronwoodJoinSplit statement, proved with
  the Hinoki backend. It also adds `circuit::RecoveryBenchmarkFixture` for
  the benchmark of that prover
  ([#952](https://github.com/zakura-core/common/pull/952)).

- Added the `test-rigidity` feature for the Recovery witness-replacement
  tests. Run them with `recovery-circuit,test-rigidity`
  ([#951](https://github.com/zakura-core/common/pull/951)).

## [8.0.0-alpha.3] - 2026-12-21

### Added

- Added `OpaquePayloads` to encode one equal-length payload per Ironwood
  Action and compute the variant 2 effects digest, including a hash per
  Action for empty payloads ([#943](https://github.com/zakura-core/common/pull/943)).
- Added reading and preserving Ironwood opaque payloads on bundles
  ([#945](https://github.com/zakura-core/common/pull/945)).
- The Ironwood builder keeps each opaque payload with its output when it
  shuffles actions and adds padding. Wallets can generate a fresh payload in
  their own format for each padding action ([#947](https://github.com/zakura-core/common/pull/947)).

## [7.0.0] - 2026-12-14

### Changed

- Pass a `bundle::SignatureDigests` to `pczt::Bundle::finalize_io` and
  `Bundle<pczt::Unbound, V>::apply_binding_signature`. For v7, use
  `SignatureDigests::per_signature_for_pool` when supplying raw digests. For v5
  and v6, wrap the shared digest with `SignatureDigests::shared`. Both roles
  reject a missing pool tag, the wrong pool, or an action-count mismatch for
  per-signature digests. Finalization checks these before consuming dummy keys.
  The binding step now returns `Result<_, pczt::BindingError>` and identifies
  the action if its signature fails to verify
  ([#817](https://github.com/zakura-core/common/pull/817)).

## [6.0.0-rc.1] - 2026-11-29

### Added

- Added the `batch_validation` benchmark target, which measures isolated and
  concurrent `BatchValidator` latency, and the first validation after setup,
  over a corpus of two-Action payments for whichever proof backend is
  compiled in ([#735](https://github.com/zakura-core/common/pull/735)).
- Added `bundle::TxVersion::V7` and its Orchard and Ironwood commitment formats
  for ZIP 248 v7 transactions. Their effects digests commit to the flags but
  not to the value balance, and their authorizing digests commit to the anchor
  first and include each signature's `sighashInfo`
  (`bundle::commitments::V7_SIGHASH_INFO_V0`). `hash_bundle_txid_empty` and
  `hash_bundle_auth_empty` return `CommitmentError::InvalidTransactionVersion`
  for v7, which omits absent bundles from its digests
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `bundle::commitments::hash_v7_bundle_effects` and
  `bundle::commitments::hash_v7_bundle_auth`, with
  `bundle::commitments::V7SignatureField`, which compute the v7 effects and
  authorizing digests of an Orchard or Ironwood bundle from its encoded fields,
  without a `Bundle`. They compute the same digests as `Bundle::commitment`
  and `Bundle::authorizing_commitment` for v7, hash the flag byte and each
  `sighashInfo` as given, and need no bundle version
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `bundle::SignatureDigests`, the digests that the signatures of a bundle
  sign. A `[u8; 32]` converts into it for bundles whose signatures share one
  digest. `SignatureDigests::per_signature` holds one digest per action and one
  for the binding signature, as a ZIP 248 v7 transaction needs.
  `SignatureDigests::per_signature_for_pool` also records the Orchard or
  Ironwood pool. Signing and batch verification reject a different pool even
  when the action count matches
  ([#753](https://github.com/zakura-core/common/pull/753)).

### Changed

- Changed `Bundle::prepare`, `Bundle::apply_signatures`, and
  `BatchValidator::add_bundle` to take anything that converts into
  `bundle::SignatureDigests` instead of a `[u8; 32]` sighash, and `Bundle::sign`
  and `Bundle::append_signatures` to use each action's own digest. Callers that
  pass a `[u8; 32]` keep their behaviour; a sighash produced with `.into()` now
  needs its type stated. `Bundle::prepare` now returns a `Result`.
  Per-signature digests must describe exactly as many actions as the bundle
  has: otherwise both signing entry points return the new
  `BuildError::SignatureDigestCount { expected, actual }`, and
  `BatchValidator::add_bundle` returns the new
  `BatchError::SignatureDigestCount { expected, actual }`. The PCZT roles still
  sign one shared digest, so they do not support v7 transactions yet
  ([#753](https://github.com/zakura-core/common/pull/753)).

## [5.4.0] - 2026-11-10

### Added

- Added `Action::batch_from_encodings`, with `ActionEncoding` and
  `ActionDecodeError`, which builds Actions from their wire encodings,
  decoding all of their points together and accepting exactly what
  `Action::from_parts` accepts after one-at-a-time decoding
  ([#731](https://github.com/zakura-core/common/pull/731)).

### Changed

- Batch validation with the Sensei backend now normalizes every bundle's value
  commitments together with the binding keys and encodes statements across the
  thread pool ([#725](https://github.com/zakura-core/common/pull/725)).

## [5.3.0] - 2026-11-06

### Changed

- Sped up `BatchValidator::validate` for large batches on multi-threaded
  verifiers by preparing queued bundles across the thread pool
  ([#708](https://github.com/zakura-core/common/pull/708)).
- Sped up `ValueCommitment::derive_public` and binding validating key
  derivation in the Halo 2 backend using precomputed multiples of the value
  commitment base
  ([#712](https://github.com/zakura-core/common/pull/712)).

## [5.2.0] - 2026-11-04

### Changed

- Sped up spend authorizing key derivation by about a third on average,
  Orchard bundle signing by about half per spend, `append_signatures` by one
  scalar multiplication per action, and nullifier derivation with the
  `backend-halo2` feature by about 7%
  ([#680](https://github.com/zakura-core/common/pull/680)).
- With the `backend-halo2` feature, `Note::nullifier` and spend
  authorization key randomization are now variable-time, making them about
  33% and 3.4× faster respectively
  ([#681](https://github.com/zakura-core/common/pull/681)).
- Sped up encoding proof public inputs for proving and verification by reusing
  the stored `rk` and `cv_net` points and normalizing them together, instead of
  decoding each `rk` from bytes
  ([#683](https://github.com/zakura-core/common/pull/683)).

## [5.1.0] - 2026-11-03

### Added

- Added `ValueCommitment::derive_public`, the commitment to a public value with
  a zero trapdoor. It runs in variable time with respect to the value, so it
  must only be given public values such as a bundle's value balance
  ([#672](https://github.com/zakura-core/common/pull/672)).

### Changed

- `Bundle::binding_validating_key` and the builder and PCZT IO finalizer
  binding keys derive the value-balance commitment with
  `ValueCommitment::derive_public`. This drops a multiplication by the zero
  trapdoor and, on the halo2 backend, multiplies only over the value's
  significant bits ([#672](https://github.com/zakura-core/common/pull/672)).
- On the halo2 backend, `ValueCommitment::derive` reads the value-commitment
  generators from precomputed constants instead of hashing to the curve on
  every call ([#672](https://github.com/zakura-core/common/pull/672)).
- The legacy/Halo2 backend retains computed binding-key points and already
  decoded binding and spend authorization keys through signature batching,
  avoiding redundant point decoding for Orchard and Ironwood
  ([#676](https://github.com/zakura-core/common/pull/676)).

## [5.0.0] - 2026-11-02

### Added

- Added the `backend-sensei` feature selecting the Sensei cryptographic
  implementation; select exactly one of `backend-halo2` (the default) and
  `backend-sensei`
  ([#624](https://github.com/zakura-core/common/pull/624)).

### Changed

- Removed the `bitvec` dependency ([#626](https://github.com/zakura-core/common/pull/626)).

### Security

- `keys::FullViewingKey`, `keys::IncomingViewingKey` and
  `keys::OutgoingViewingKey` overwrite their secret components when dropped:
  `nk` and `rivk`, `dk` and `ivk`, and `ovk`. Previously their memory was freed
  without being overwritten, and their private fields left no way to wipe them
  ([#651](https://github.com/zakura-core/common/pull/651)).

## [4.0.0] - 2026-10-20

### Added

- Added the default-enabled `backend-halo2` feature selecting the
  cryptographic implementation; builds with `--no-default-features` must
  enable it explicitly
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added the `prover` and `verifier` features, which independently enable
  proof creation and proof verification; `circuit` now enables both
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added `circuit::ProofError`, returned by public proof operations in place
  of `halo2_proofs::plonk::Error`
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added `primitives::redpallas::SpendAuthRandomizer` with canonical byte and
  stream encodings, used by the builder, key, and PCZT APIs
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added the `aarch64-asm` feature selecting the aarch64 assembly
  implementation in the proving dependencies
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added the default-enabled `wallet` feature gating the ZIP 32 wallet
  derivation APIs; builds with `--no-default-features` keep the
  verification and direct-address APIs without the derivation dependency
  ([#587](https://github.com/zakura-core/common/pull/587)).
- Added the default-off `circuit-composition` feature and a curated
  `circuit::composition` interface for composing external proofs from the existing
  Halo2 address-ownership, note-commitment, and nullifier gadgets. Typed witness
  adapters in `circuit::composition::witness` keep derivations and canonical
  encodings owned by Orchard while the
  payment circuit and unrelated implementation details remain private
  ([#613](https://github.com/zakura-core/common/pull/613)).

### Changed

- Updated the indexed-address derivation backend to AES 0.9 and FPE 0.7,
  sharing cipher 0.5 with note encryption while preserving address formats
  and public interfaces
  ([#565](https://github.com/zakura-core/common/pull/565)).
- `primitives::redpallas` now defines Orchard-owned signature domain, key,
  signature, and error types instead of reexporting `reddsa` types
  ([#591](https://github.com/zakura-core/common/pull/591)).
- `circuit::ProvingKey` and `circuit::VerifyingKey` are now opaque; circuit
  synthesis, raw arithmetic conversions, and scalar generators are private
  implementation details
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Proof creation now compiles the halo2 prover once inside `zakura-orchard`
  instead of in every crate that creates proofs, once per RNG type. Public
  signatures and proof bytes are unchanged; a downstream caller's LLVM IR for
  proof creation drops from about 1M lines to about 8k
  ([#596](https://github.com/zakura-core/common/pull/596)).

### Removed

- Removed `memuse::DynamicUsage` implementations for bundles, actions, proofs, nullifiers, rho values, note-encryption domains and prepared incoming viewing keys, together with the `memuse` dependency. Code that measured these types with `dynamic_usage()` or required `T: DynamicUsage` no longer compiles and must estimate sizes itself
  ([#589](https://github.com/zakura-core/common/pull/589)).
- Removed the `unstable-voting-circuits` feature and the public visibility
  of the circuit, gadget, constant, and specification internals it exposed
  ([#591](https://github.com/zakura-core/common/pull/591)).

## [3.0.0] - 2026-10-13

### Added

- Added `circuit::VerifyingKey::capture_verifier_fingerprint` behind the
  `verifier-fingerprint` feature, assembling the verifier equation for a proof
  as an MSM without deciding validity so it can be compared against an
  independent verifier's equation
  ([#559](https://github.com/zakura-core/common/pull/559)).

### Changed

- Changed note-encryption aliases, byte-wrapper signatures, and Domain,
  BatchDomain, and ShieldedOutput implementations to use
  `zakura-note-encryption`. Existing import spelling is preserved, but
  upstream and fork traits and types are not interchangeable
  ([#540](https://github.com/zakura-core/common/pull/540)).
- Generate dummy note addresses without indexed ZIP 32 derivation. Seeded dummy
  generation consumes additional randomness
  ([#551](https://github.com/zakura-core/common/pull/551)).
- Gate indexed ZIP 32 address generation and diversifier-index recovery behind
  the default-enabled `zip32-addresses` feature. Consumers disabling default
  features must opt in to retain these APIs; direct address construction and
  note decryption remain available without FF1
  ([#552](https://github.com/zakura-core/common/pull/552)).
- `circuit::ProvingKey::build` and `circuit::Circuit::from_action_context` are
  now fallible, rejecting every circuit version except
  `OrchardCircuitVersion::PostNu6_3`
  ([#553](https://github.com/zakura-core/common/pull/553)).
- Bundle construction and PCZT proving reject historical bundle versions with
  the new `builder::BuildError::UnsupportedProtocolVersion` and
  `pczt::ProverError::UnsupportedProtocolVersion` errors
  ([#553](https://github.com/zakura-core/common/pull/553)).
- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

### Removed

- Removed support for creating proofs under the historical (pre-NU6.3) circuit
  versions, including through raw Halo2 witness synthesis. Verification of
  historical proofs and reconstruction of their verifying keys are unchanged
  ([#553](https://github.com/zakura-core/common/pull/553)).

### Fixed

- Fixed the `unstable-frost` feature failing to compile unless
  `unstable-voting-circuits` was also enabled; it now activates its
  `visibility` dependency itself
  ([#546](https://github.com/zakura-core/common/pull/546)).
- Fixed generated test bundles so their value balances fit the builder's
  signed range ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.1.0] - 2026-09-29

### Added

- Added the `portable` feature to forward portable Pasta field arithmetic
  selection through the proving dependencies
  ([#505](https://github.com/zakura-core/common/pull/505)).

## [2.0.0] - 2026-09-23

### Added

- Added the `prover-fingerprint` feature with complete synthetic prover Lean fixture
  drivers isolated in test tooling, independently of `verifier-fingerprint` and
  without changing `Proof::create`. The tests pin complete proof bytes and input
  RNG tapes for one- and two-Action executions
  ([#415](https://github.com/zakura-core/common/pull/415)).
- Added the opt-in `circuit-fixtures` feature for regenerating Ironwood Action
  circuit and key-generation layout fixtures
  ([#423](https://github.com/zakura-core/common/pull/423)).
- Added an opt-in `x86_64-asm` Cargo feature that forwards through the direct
  Pasta dependency and, when enabled, the optional Halo 2 dependency. Enabling
  it on an x86-64 CPU without BMI2 and ADX support can fault; generic binaries
  should leave it disabled
  ([#432](https://github.com/zakura-core/common/pull/432)).

### Changed

- Updated `verifier-fingerprint` exports to include the validated proof bytes
  and pinned verifying-key description
  ([#423](https://github.com/zakura-core/common/pull/423)).

## [1.2.0] - 2026-09-08

### Added

- Added `circuit::VerifyingKey::pinned_description` and
  `circuit::VerifyingKey::fingerprint`: the pinned circuit description of a
  verifying key as text, and a BLAKE2b-256 digest of it, so consumers can pin
  the verifying key they were built against
  ([#362](https://github.com/zakura-core/common/pull/362)).

## [1.1.0] - 2026-09-04

### Changed

- Prepared proving remains enabled through ten effective threads on AArch64
  macOS for Orchard's `k = 11` SRS, retaining the faster prepared route in
  end-to-end Apple M4 measurements while wider pools continue to use the
  planned multiexp
  ([#234](https://github.com/zakura-core/common/pull/234)).
- `ProvingKey::prepare_proving` now prepares prover commitments under the
  default multicore feature set, without requiring orbit MSMs
  ([#270](https://github.com/zakura-core/common/pull/270)).
- Default no-orbits prepared proving now retains an additional approximately
  0.5 MiB fixed-base blind table to reduce repeated proof time
  ([#271](https://github.com/zakura-core/common/pull/271)).
- Improved Orchard proof-creation latency by preparing Merkle-path arithmetic
  concurrently with independent circuit witness assignment
  ([#340](https://github.com/zakura-core/common/pull/340)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Added

- Added `ProvingKey::verifying_key`, which returns the `VerifyingKey`
  corresponding to a proving key by cloning the key material it already contains
  instead of rerunning key generation.
- Added `ProvingKey::prepare_proving` and
  `VerifyingKey::prepare_batch_validation`, which build and cache
  precomputations over the key's parameters: the former speeds up subsequent
  proof creation and the latter subsequent proof verification (including
  `bundle::BatchValidator`), on thread pools of up to eight effective threads,
  with wider pools automatically keeping the unprepared paths. Both return
  whether the precomputation was actually built, and are no-ops returning
  `false` unless the opt-in `orbits` feature is enabled.
- Added `MerkleHashOrchard::combine_batch`, which combines many same-level
  Merkle node pairs in one call, producing the same digests as repeated
  `Hashable::combine` at a lower per-pair cost for large batches.
- Added `tree::testing::arb_merkle_hash`, a proptest strategy producing
  arbitrary Orchard note-commitment tree nodes, to the `test-dependencies`
  testing utilities.
- Added an opt-in `orbits` cargo feature that enables the halo2 backend
  precomputation used by `ProvingKey::prepare_proving` and
  `VerifyingKey::prepare_batch_validation`; without it those methods keep the
  unprepared proving and verification paths.
- Added a `weighted-merkle` cargo feature that computes the Orchard Merkle CRH
  through fixed-length Sinsemilla word hashing, producing identical digests; it
  also exposes `MerkleHashBatchWorkspace` and
  `MerkleHashOrchard::combine_batch_with_workspace`, which reuse allocations
  across batched Merkle hashing calls.

### Changed

- Renamed the package from `orchard` to `zakura-orchard`; the library target
  keeps its original name, so existing `use` paths compile unchanged.
- Updated `ff` and `group` from 0.13 to 0.14 and `rand`/`rand_core` from 0.8/0.6
  to 0.10; every public function that takes an RNG now bounds it by rand 0.10's
  `Rng` trait (plus `CryptoRng` where already required) in place of the old
  `RngCore`, and `MerkleHashOrchard` sampling now implements `Distribution` for
  rand's `StandardUniform`.
- Replaced the `halo2_proofs` dependency with `zakura-halo2-proofs` 1.0.0,
  whose types appear in this crate's API.
- Replaced the `halo2_gadgets` dependency with `zakura-halo2-gadgets` 1.0.0,
  whose types appear in this crate's API.
- Replaced the `pasta_curves` dependency with `zakura-pasta-curves` 1.0.0,
  whose types appear in this crate's API.
- Replaced the `reddsa` dependency with `zakura-reddsa` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `sinsemilla` dependency with `zakura-sinsemilla` 1.0.0.
- Replaced the `halo2_poseidon` dependency with `zakura-halo2-poseidon` 1.0.0.
- Sped up `ProvingKey::build` and `VerifyingKey::build`, which now load
  precomputed parameters and fixed-base tables embedded in the crate instead of
  regenerating them on every call.
- Sped up batched trial decryption of Orchard notes through the
  `zcash_note_encryption` batch interfaces.
- Sped up note commitment computation and Merkle tree hashing.
- Raised the minimum supported Rust version to 1.91 and migrated the crate to
  the 2024 edition.

## Record of Fork

`zakura-orchard` began as a fork of the `orchard` crate and has been developed
independently in this repository since. This changelog starts at the fork
point: history up to that point is documented in the repository the code was
forked from, and this crate's version lineage restarted at `1.0.0` rather than
continuing the original `0.15.5` numbering.

- Forked from: `orchard 0.15.5`, published from
  [zcash/orchard](https://github.com/zcash/orchard) at commit
  [`29d1d55d`](https://github.com/zcash/orchard/commit/29d1d55db62153dcaeef8ef631c8991c53ed1248).
- Imported into this repository in commit `16d18d2a43d0aecdfcf9e9d02469c16ebf20e50b`.
