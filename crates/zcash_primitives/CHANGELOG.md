# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.11] - 2026-12-31

### Added

- Bonsai payments can spend and pay legacy and vault coins. Use
  `Effects::with_transparent` with encrypted JoinSplits and
  `Transaction::verify_pq_shielded_with_coins` with the spent outputs.
  `UnsignedTransparent::payment_fee_inputs` estimates the combined Regtest
  fee before signing ([#1255](https://github.com/zakura-core/common/pull/1255)).
- Read the operation and participating bundles of a signed transaction with `Transaction::recovery()`. The existing verifier import remains available.
  ([#1274](https://github.com/zakura-core/common/pull/1274)).
- Use `JoinSplitShape` to identify supported sizes and `RecoveryFeeInputs` to quote Regtest fees before proving or from a signed transaction.
  ([#1276](https://github.com/zakura-core/common/pull/1276)).
- Iterate over Ironwood JoinSplit outputs together with their `rho` and opaque payload, or over all input nullifiers including padding.
  ([#1277](https://github.com/zakura-core/common/pull/1277)).
- Ordinary fee estimates can opt into the same PQ coin consolidation
  discount as Ironwood payments with `FeeRule::with_pq_consolidation_discount`.
  Standard ZIP 317 quotes are unchanged ([#1300](https://github.com/zakura-core/common/pull/1300)).
- Read the signed Orchard and Ironwood balances from transaction data and the
  net value of an unsigned payment's transparent coins before proving
  ([#1302](https://github.com/zakura-core/common/pull/1302)).
- Prepare a signed Bonsai payment against its spent coins once and reuse
  the result for PQ script checks and JoinSplit proof verification
  ([#1303](https://github.com/zakura-core/common/pull/1303)).
- Borrow the lock time, ordered legacy and PQ coins, scripts and authorization
  variant together from a signed v7 transaction
  ([#1304](https://github.com/zakura-core/common/pull/1304)).
- Validators can use `transaction::pq::check_transparent_delta` to check a V7 transaction's declared transparent balance against the values of its spent coins and created outputs ([#1331](https://github.com/zakura-core/common/pull/1331)).
- Nodes can use `Transaction::pq_shielded_heap_bytes` to count heap allocations
  retained by a signed payment, key switch or Sapling withdrawal
  ([#1344](https://github.com/zakura-core/common/pull/1344)).

### Changed

- `Operation::Payment` now exposes the legacy and PQ parts. Exhaustive
  matches on `FeeInputs` must handle `PaymentWithTransparent` for the
  combined quote ([#1255](https://github.com/zakura-core/common/pull/1255)).
- `JoinSplit::encrypt` takes the witness by value and returns it as the new
  `EncryptedWitness`, which proves like the witness it holds and cannot be
  encrypted again. A second memo for the same output notes would reuse their
  encryption key and nonce, and it no longer compiles. Pass the witness instead
  of a reference and prove with the returned one
  ([#1275](https://github.com/zakura-core/common/pull/1275)).
- Pass `Vec<EncryptedJoinSplit>` to `Effects::new` instead of separate JoinSplit and payload vectors. `JoinSplit::encrypt` returns the paired data and the single-use witness wrapper for proving, with failures reported as `Error::Encryption`. External builders can use `EncryptedJoinSplit::new`.
  ([#1280](https://github.com/zakura-core/common/pull/1280)).
- Use `v7::pq_shielded` to identify, quote and verify a Sapling withdrawal, key switch or Ironwood payment. The Sapling bundle now lives in `v7::sapling_withdrawal`
  ([#1288](https://github.com/zakura-core/common/pull/1288)).
- Find Orchard key switch spends in `v7::orchard_key_switch` and select an Ironwood payment or key switch with `JoinSplitKind`. Existing JoinSplit imports still work
  ([#1289](https://github.com/zakura-core/common/pull/1289)).
- Select the proof verifier once per PQ shielded operation and check each bundle against its own proof count
  ([#1290](https://github.com/zakura-core/common/pull/1290)).
- Use `pq-shielded-verification` for checking proofs or `pq-shielded-transaction` to construct transactions. Both former feature names remain available
  ([#1292](https://github.com/zakura-core/common/pull/1292)).
- `ironwood_joinsplit::Error` is non-exhaustive. It has a variant that exists
  only with the `recovery-transaction` feature, so a match on every variant
  stopped compiling when another crate in the same build enabled the feature.
  Match it with a wildcard arm
  ([#1293](https://github.com/zakura-core/common/pull/1293)).
- `v7::pq_shielded::Verifier::SaplingWithdrawal` has a new required field,
  `pre_quantum_spend_limit`, an `orchard::PreQuantumSpendLimit`. The caller
  supplies the limit that consensus sets, and at zero every Sapling withdrawal
  has to derive its spending key
  ([#1296](https://github.com/zakura-core/common/pull/1296)).
- Transaction verification now checks each Bonsai payment proof at the position of its first Ironwood input
  ([#1299](https://github.com/zakura-core/common/pull/1299)).
- Renamed `Verifier::BonsaiPayment` to `Verifier::IronwoodPayment`. The
  `two` and `five` fields still take the same Bonsai verification keys
  ([#1305](https://github.com/zakura-core/common/pull/1305)).
- Ironwood payments that a spending key authorizes now verify, alone or beside ones with a Bonsai signature
  ([#1329](https://github.com/zakura-core/common/pull/1329)).
- Decoding a v7 bundle now allocates only the bytes present for scripts and
  PQ shielded proofs and trims the lists retained by signed transactions
  ([#1344](https://github.com/zakura-core/common/pull/1344)).
- NU9 wallets must rebuild and sign payments and key switches that used the
  previous 1,600-byte payloads ([#1421](https://github.com/zakura-core/common/pull/1421)).
- Regenerated the signed Sapling withdrawal PQ fixture (`sapling-pq.bin`) and
  its pinned `auth_commitment` for the updated BEEP schedule while preserving
  its `txid` and `sighash`
  ([#1476](https://github.com/zakura-core/common/pull/1476)).

### Removed

- Removed the names that the PQ shielded rename in #1288 replaced without an alias. Use `v7::pq_shielded::{Operation, FeeInputs, Verifier}` in place of `v7::recovery::{Recovery, RecoveryFeeInputs, RecoveryVerifier}`, `Transaction::pq_shielded` in place of `Transaction::recovery`, the `Payment` variant of `Operation` and `FeeInputs` in place of `BonsaiPayment`, `v7::sapling_withdrawal` in place of `v7::sapling_recovery`, `BundleId::SAPLING_WITHDRAWAL` and `BundleId::is_pq_shielded` in place of `SAPLING_RECOVERY` and `is_recovery`, and `BundleRuleError::MixedPqShielded` in place of `MixedRecovery`
  ([#1298](https://github.com/zakura-core/common/pull/1298)).

### Fixed

- `Transaction::verify_recovery` returns `false` for a recovery bundle whose
  proofs do not match its JoinSplits and Orchard spends one for one. Reading
  and authorizing a transaction already made the counts match, so no
  transaction that a node reads verifies differently
  ([#1278](https://github.com/zakura-core/common/pull/1278)).
- Quote 56,000 zatoshis for a Sapling withdrawal on Regtest to match Zakura's relay policy.
  ([#1287](https://github.com/zakura-core/common/pull/1287)).
- `Transaction::verify_pq_shielded_with_coins` now returns false when the
  transparent value pool delta is not the value of the supplied coins less
  that of the outputs. The proofs of a Bonsai payment sign the delta and the
  coins as separate values, so a caller that relied on this check alone
  accepted a payment whose notes held value that no coin paid for
  ([#1308](https://github.com/zakura-core/common/pull/1308)).

## [8.0.0-alpha.10] - 2026-12-28

### Added

- Withdraw Sapling notes into one PQ transparent output with a recovery proof
  checked against the frozen Sapling root supplied by the node
  ([#1247](https://github.com/zakura-core/common/pull/1247)).

### Changed

- Key switches and Bonsai payments now share the experimental Ironwood
  JoinSplit identifier `(4, 1)` and the `ironwood_joinsplit` API. Wallets
  must rebuild and sign pending transactions that used `(4, 4)`. The retired
  spending-key format is no longer hashable as a registered bundle
  ([#1265](https://github.com/zakura-core/common/pull/1265)).
- `TransactionDigest` has a new required method, `digest_sapling_withdrawal`,
  which digests a Sapling withdrawal to a PQ transparent output. Implementations
  outside this crate must add it ([#1269](https://github.com/zakura-core/common/pull/1269)).
- The experimental Orchard key switch (`BundleId::ORCHARD_KEY_SWITCH`) now
  uses `(3, 1)`. Wallets must rebuild and sign pending key switches that used
  `(3, 4)`. The retired Orchard withdrawal identifier `BundleId::ORCHARD_RECOVERY`
  was removed ([#1270](https://github.com/zakura-core/common/pull/1270)).

### Removed

- NU9 transactions can no longer withdraw Orchard notes with a standalone
  OrchardRecovery proof. Use an Orchard key switch instead. Archived withdrawals
  still round-trip as envelopes, but the current transaction ID and authorization
  digest functions reject their Orchard payloads
  ([#1254](https://github.com/zakura-core/common/pull/1254)).
- Retired standalone spending-key JoinSplits and the Sapling withdrawals that
  used them. Archived envelopes remain readable, but the current digest
  functions reject their retired JoinSplit layout
  ([#1256](https://github.com/zakura-core/common/pull/1256)).

## [8.0.0-alpha.9] - 2026-12-27

### Added

- `transaction::v7::bonsai_joinsplit`, an experimental format for a wallet's key switch and
  for the payments that its Bonsai key signs, with their construction behind
  `recovery-transaction`. `Transaction::from_v7_envelope_with_recovery` reads them on NU9,
  and `Transaction::verify_recovery` verifies them. The builder rejects effects and
  authorizations that exceed the v7 bundle size limit. No network accepts these transactions
  ([#1140](https://github.com/zakura-core/common/pull/1140)).
- Added borrowed access to checked withdrawal statements and Ironwood
  outputs in tree order ([#1192](https://github.com/zakura-core/common/pull/1192)).
- Read and verify standalone NU9 Ironwood JoinSplits as V7 transactions and
  inspect their inline encrypted payloads in output order
  ([#1206](https://github.com/zakura-core/common/pull/1206)).
- Decode a Sapling or Orchard withdrawal into Ironwood as a V7 transaction
  and verify both proofs against the same payment
  ([#1207](https://github.com/zakura-core/common/pull/1207)).

### Changed

- `transaction::TransactionDigest` has a new method, `digest_bonsai`, for the bundles of
  key switches and Bonsai payments ([#1140](https://github.com/zakura-core/common/pull/1140)).
- Ordinary actions reject opaque payloads during construction and before
  signing, including after a caller replaces a bundle
  ([#1189](https://github.com/zakura-core/common/pull/1189)).
- Sapling withdrawals, Orchard withdrawals and Ironwood JoinSplits use
  variant 1. Rebuild variant 3 recovery transactions with fresh proofs
  before submitting them ([#1190](https://github.com/zakura-core/common/pull/1190)).
- Registered variant 1 for Sapling withdrawals, Orchard withdrawals and
  Ironwood JoinSplits. V7 envelopes now compute their commitments directly
  and ordinary transaction readers continue to refuse recovery ([#1191](https://github.com/zakura-core/common/pull/1191)).
- Typed recovery readers and constructors require NU9. Handle
  `ironwood_joinsplit::Error::Branch` for other branch IDs ([#1192](https://github.com/zakura-core/common/pull/1192)).
- Implement `digest_recovery` in custom `TransactionDigest` implementations.
  Use `JoinSplit::effects()` for transaction IDs and `JoinSplit::proof()` for
  authorization commitments
  ([#1206](https://github.com/zakura-core/common/pull/1206)).
- Replace `ironwood-joinsplit-verification` and `closed-pool-verification` with
  `recovery-verification` to verify both payments and withdrawals. Replace
  `ironwood-joinsplit-transaction` and `closed-pool-transaction` with
  `recovery-transaction` to construct and verify both kinds of transaction
  ([#1208](https://github.com/zakura-core/common/pull/1208)).
- NU9 Ironwood JoinSplits now place one mandatory payload per pair after all
  pair records, replacing the inline layout in [#1206](https://github.com/zakura-core/common/pull/1206).
  The transaction ID commits separately to compact scanning
  data, encrypted memos, remaining ciphertexts and opaque payloads. Rebuild
  and sign prototype payments and withdrawals again. NU8 is unchanged
  ([#1226](https://github.com/zakura-core/common/pull/1226)).

### Removed

- Removed the experimental `backend-sensei` feature, which forwarded the
  Sensei backend selection to `zakura-orchard`. The backend was experimental
  and unsupported, so removing it is not treated as a breaking change. Builds
  that use the default features or select `backend-halo2` explicitly are
  unaffected ([#1180](https://github.com/zakura-core/common/pull/1180)).
- Removed Ironwood action variant (4,2), its builder option, its error
  variants and the branch-only bundle activation query. Use the registry
  to identify known formats ([#1189](https://github.com/zakura-core/common/pull/1189)).

### Fixed

- The transaction builder stores local PQ transparent signing keys separately so
  externally signed inputs no longer reserve space for a full signing key
  ([#1196](https://github.com/zakura-core/common/pull/1196)).

## [8.0.0-alpha.8] - 2026-12-26

### Added

- Build and verify experimental v7 transfers from a closed pool to Ironwood without memos.
  Existing Ironwood notes may also fund the outputs. Indexers can read the source
  root, nullifiers and withdrawal without enabling verification. Verification no
  longer requires wallet features or the Orchard prover feature
  ([#1136](https://github.com/zakura-core/common/pull/1136)).

### Changed

- Renamed `transaction::v7::recovery` to `transaction::v7::ironwood_joinsplit`
  and its bundle identifier to `IRONWOOD_JOINSPLIT`. Use the features
  `ironwood-joinsplit-verification` and `ironwood-joinsplit-transaction`.
  Transaction bytes and digests are unchanged
  ([#1097](https://github.com/zakura-core/common/pull/1097)).

## [8.0.0-alpha.7] - 2026-12-26

### Added

- Added experimental encoding and structural decoding for standalone v7
  Ironwood recovery JoinSplits. The variant remains unregistered
  ([#1076](https://github.com/zakura-core/common/pull/1076)).
- Added `recovery-verification` for checking standalone Ironwood recovery
  transactions without wallet or ML-KEM dependencies when defaults are disabled.
  The `recovery-transaction` feature also enables construction. Proving consumes
  the prepared witness to prevent reuse of output randomness across memos
  ([#1077](https://github.com/zakura-core/common/pull/1077)).
- Added provisional fee quotes for standalone Ironwood recovery transactions on Regtest
  ([#1080](https://github.com/zakura-core/common/pull/1080)).

## [8.0.0-alpha.5] - 2026-12-25

### Changed

- Updated v7 Ironwood variant 2 transactions and signing digests to omit the
  payload length. Fee callers now indicate whether payloads are present.
  Each Action with a payload counts as five logical actions
  ([#1005](https://github.com/zakura-core/common/pull/1005)).

## [8.0.0-alpha.4] - 2026-12-23

### Added

- Added `Builder::enable_ironwood_opaque_payloads` for version 7 transactions.
  The builder includes payload fees and requires ordinary note encryption
  for coinbase rewards ([#948](https://github.com/zakura-core/common/pull/948)).

## [8.0.0-alpha.3] - 2026-12-21

### Added

- Added `fees::zip317::ironwood_logical_actions` to count one extra logical
  action per started 500 bytes of each Ironwood payload
  ([#944](https://github.com/zakura-core/common/pull/944)).
- Added version 7 Ironwood variant 2, including payload commitments,
  signature digests and ordinary coinbase checks on local NU9 networks
  ([#945](https://github.com/zakura-core/common/pull/945)).

### Changed

- `FeeRule` callers and implementations now use `fees::IronwoodFeeInputs`
  for the Action count and optional payload length. ZIP 317 calculates the
  payload charge ([#944](https://github.com/zakura-core/common/pull/944)).
- Changed `TransactionData::from_parts_v6` to return `Result<Self, v7::BundleRuleError>`.
  Handle or propagate the error when a bundle carries opaque payloads. Use
  `from_parts_v7` for those bundles ([#945](https://github.com/zakura-core/common/pull/945)).
- Added `ironwood_bundle: Option<v7::BundleId>` as the last argument to
  `TransactionDigest::digest_v7` and as a field of `V7TxIdDigests`. Update custom
  implementations and struct literals to preserve the bundle variant. Use
  `None` when there is no Ironwood bundle ([#945](https://github.com/zakura-core/common/pull/945)).
- Changed the `V7Digest` associated type of `BlockTxCommitmentDigester` from
  `Option<Blake2bHash>` to `V7AuthDigests` to retain the Ironwood bundle
  identifier alongside the PQ authorization digest ([#945](https://github.com/zakura-core/common/pull/945)).

### Fixed

- Block parsing now rejects transactions that use a different consensus
  branch from the one active at the claimed block height, including Ironwood
  payloads before NU9 ([#945](https://github.com/zakura-core/common/pull/945)).

## [8.0.0-alpha.2] - 2026-12-19

### Added

- Added `v7::PqSighashVariant`, which is `#[non_exhaustive]`,
  `PqParts::with_sighash_variant` and `PqParts::sighash_variant` to choose and
  read how PQ inputs are authorized (parts without PQ inputs are always
  individual),
  the error `v7::SharedPqError` with
  `TransactionRuleError::SharedPqAuthorization` and
  `PqInputError::SharedAuthorization`, and
  `V7SignatureHashes::shared_pq_signature_hash` with
  `SighashError::NotSharedPqAuthorization`
  ([#926](https://github.com/zakura-core/common/pull/926)).
- `TransactionData::check_v7_transaction_rules` and
  `TransactionData::prepare_pq_inputs` check the conditions of a shared
  authorization. For authorized transactions, the rule check scans the first
  shared script before coin lookup and returns `SharedPqError::MalformedFirstScript`
  for malformed pushes or an oversized body. `PreparedPqInputs::verify` requires
  the first script to check at least one signature. With `std` it caches the
  verdict for all inputs.
  Without `std` each call evaluates the script again
  ([#926](https://github.com/zakura-core/common/pull/926)).
- Added `PreparedPqInputs::verify_all`, which checks every PQ input and
  evaluates a shared authorization once, with or without `std`
  ([#926](https://github.com/zakura-core/common/pull/926)).
- Call `Builder::share_pq_authorization` before computing the fee to request
  shared signing. Ineligible payments return the corresponding
  `v7::SharedPqError`. Check the selected mode with
  `Builder::shares_pq_authorization`. Only the first input carries signatures.
  Each later input has an empty script and occupies 43 bytes. Individual
  signing remains the default
  ([#927](https://github.com/zakura-core/common/pull/927)).
- Added `pq::shared_pq_inputs_size`, `pq::max_shared_pq_inputs` and
  `pq::zip317_shared_pq_inputs_fee`, the shared forms of the PQ size, capacity
  and fee helpers. On overflow the size helper returns `None` and the fee
  helper returns a balance overflow error
  ([#927](https://github.com/zakura-core/common/pull/927)).
- Added `fees::FeeRule::fee_required_with_shared_pq`, which takes the sizes of
  the later inputs of a shared authorization apart from the other PQ inputs.
  The ZIP 317 rule returns `FeeError::SharedPqInactive` for later shared inputs
  before NU9. This new error variant affects exhaustive matches. The ZIP 317 rule
  computes the transparent input term as `ceiling((5 T + P + 5 S) / 800)`,
  where `T` is the size of the legacy inputs, `P` that of the PQ inputs that
  carry an input script, and `S` that of the later shared inputs. Ten
  single-key inputs that share count 13 input actions, and 512 count 148.
  Shared builds and `pq::zip317_shared_pq_inputs_fee` use this rule.
  Individual and legacy input fees are unchanged
  ([#927](https://github.com/zakura-core/common/pull/927)).
- Added `pq::pczt::SHARED_AUTHORIZATION_KEY` and `SHARED_AUTHORIZATION_VALUE`,
  the proprietary entry that marks a shared PQ input in a PCZT,
  `pq::pczt::Bundle::sighash_variant`, which refuses inputs that disagree on
  the marker, and `pq::pczt::Bundle::check_shared_authorization`, which also
  checks the branch and legacy-input conditions the section cannot see
  ([#928](https://github.com/zakura-core/common/pull/928)).

### Changed

- Enabled v5, v6 and v7 transactions under NU9. Use
  `Transaction::read_for_branch` to require an exact branch match when reading
  a transaction. `Transaction::read` recognizes the NU9 ID in the header
  ([#925](https://github.com/zakura-core/common/pull/925)).
- Applied NU8 rules for transaction version selection, Sapling deposits,
  coinbase outputs and ZIP 317 fees when a local network skips straight to NU9
  ([#925](https://github.com/zakura-core/common/pull/925)).
- From NU9, the post-quantum inputs of a v7 transaction may share one
  authorization (sighash variant 1, provisional byte `01`): every transparent
  input is a post-quantum input, there are at least two of them spending coins with
  the same format, scheme and commitment, all have the same sequence number,
  only the first carries a script, and one signature digest covers the whole
  transaction. That digest hashes 67 bytes: the variant byte, the transaction
  identifier digest, the digest of the spent PQ coins and the transparent
  bundle's identifier, without the digests of legacy input amounts and scripts
  that variant 0 includes. Decoding accepts PQ inputs that all select variant 0 or all
  select variant 1, and rejects a mixture or any other `sighashInfo`
  ([#926](https://github.com/zakura-core/common/pull/926)).
- `V7SignatureHashes::pq_signature_hash` returns the shared digest, the same
  for every input, when the PQ inputs share one authorization. When they select
  sharing in a transaction that also has legacy transparent inputs, it returns
  `SighashError::NotSharedPqAuthorization`, since no shared digest exists
  ([#926](https://github.com/zakura-core/common/pull/926)).
- **Breaking:** `PqInputError` is now `Clone` and has the variant
  `SharedAuthorization`, which breaks exhaustive matches on it
  ([#926](https://github.com/zakura-core/common/pull/926)).
- The ZIP 317 fee rule returns a balance overflow error, rather than
  panicking in debug builds, when the action counts are too large to add
  ([#927](https://github.com/zakura-core/common/pull/927)).
- **Breaking:** The new `builder::Error::SharedPqAuthorization` variant affects
  exhaustive matches
  ([#927](https://github.com/zakura-core/common/pull/927)).
- **Breaking:** The new PQ PCZT error variants affect exhaustive matches.
  `ParseError` adds `SharedMarker`, `SharedAuthorization`, `SharedLaterInput`
  and `ReservedProprietaryKey`. `SignerError`, `SpendFinalizerError` and
  `TxExtractorError` add `SharedSection`
  ([#928](https://github.com/zakura-core/common/pull/928)).
- **Breaking:** `pq::pczt::Bundle::extract_effects` returns
  `Result<Option<PqParts<A>>, TxExtractorError>`, as the transparent section's
  does, and refuses with `TxExtractorError::SharedSection` a section that
  breaks a condition of shared authorization it decides, such as inputs that
  disagree on the marker, rather than reading it as individual
  ([#928](https://github.com/zakura-core/common/pull/928)).
- **Breaking:** `pq::pczt::Input::set_proprietary` returns
  `Result<(), ParseError>` and refuses the key `SHARED_AUTHORIZATION_KEY`, which only the Constructor sets
  ([#928](https://github.com/zakura-core/common/pull/928)).
- **Breaking:** `pq::pczt::Bundle::parse` and `Bundle::merge` now give
  meaning to the proprietary key `zcash:pq_sighash_variant`
  (`SHARED_AUTHORIZATION_KEY`): a PQ PCZT section in which every input carries
  it is shared, and one in which only some inputs carry it is refused. Parsing,
  and every role before it acts (the Signer, the Combiner on both sections and
  its result, the Spend Finalizer and the Transaction Extractor), checks the
  marker on all inputs or none, and for a shared section the input count,
  sequence numbers, coins, and that no input after the first has a signature or
  a non-empty script. The Combiner also refuses to merge a shared section with
  an individual one. The Signer asks only for the first input's signatures, over
  the shared digest, for single-key and threshold coins. The Spend Finalizer
  writes the first input's script and an empty script for every later input,
  and the Transaction Extractor produces a transaction that selects variant 1.
  Removing every marker from an unsigned proposal makes it look like an
  individual spend with the same effects. The fee may be too low for relay.
  Combine replies with the original proposal to detect a changed signing mode
  ([#928](https://github.com/zakura-core/common/pull/928)).

## [7.0.1-rc.3] - 2026-12-16

### Added

- Added `TransactionData::from_parts_on_branch` so wallets can preserve the exact
  signing branch ID when assembling V5 and V6 transactions
  ([#920](https://github.com/zakura-core/common/pull/920)).

## [7.0.1-rc.2] - 2026-12-15

### Changed

- PCZT updaters and signers now accept ZIP 48 key origins on both the external
  and internal branches ([#918](https://github.com/zakura-core/common/pull/918)).

## [7.0.1-rc.1] - 2026-12-15

### Added

- Added `TransactionBranch` and explicit wallet APIs to read and sign compatible transactions with a new branch ID under the existing NU8 rules ([#906](https://github.com/zakura-core/common/pull/906)).

### Changed

- Custom `TransactionDigest` implementations receive the transaction branch in `digest_header`. Use its `raw()` value for commitments and `rules()` for transaction rules ([#906](https://github.com/zakura-core/common/pull/906)).

## [7.0.0] - 2026-12-14

### Added

- v7 transactions carry post-quantum (PQ) inputs and outputs in the
  transparent bundle: `v7::PqParts`, `v7::PqTxIn`, `v7::PqTxOut`,
  `v7::pq_outpoint`, `v7::pq_output_index`, `v7::pq_parameters` and
  `v7::PQ_FORMAT_0`, with `TransactionData::from_parts_v7_with_pq` and
  `TransactionData::pq_parts`
  ([#796](https://github.com/zakura-core/common/pull/796)).
- Post-quantum (PQ) inputs can be signed and verified:
  `sighash::V7SignatureHashes::pq_signature_hash`,
  `TransactionData::prepare_pq_inputs`, and `transaction::pq` with
  `PreparedPqInputs` and `PqInputError`. `v7::PqTxOut` gains `pq_output`
  ([#797](https://github.com/zakura-core/common/pull/797)).
- The transaction builder can build post-quantum (PQ) transparent parts:
  `Builder::add_transparent_pq_output` pays a PQ output and
  `Builder::add_transparent_pq_input` spends a single-key Bonsai PQ coin.
  `v7::PqTxOut::SERIALIZED_SIZE` gives an encoded PQ output's size
  ([#798](https://github.com/zakura-core/common/pull/798)).
- The transaction builder can leave post-quantum (PQ) inputs for an outside
  signer, such as a hardware wallet. `Builder::add_transparent_pq_input_external`
  adds a PQ input by public key, and `Builder::build_for_pq_signing` proves and
  signs everything else, then returns a `builder::PqUnsignedTransaction` whose
  `pq_signing_requests` lists one `builder::PqSigningRequest` (with a
  `builder::PqSigningRequestId`) per missing signature.
  `PqUnsignedTransaction::apply_pq_signatures` takes bare signatures by request
  id, and `PqUnsignedTransaction::finish` writes each input script and returns
  the `BuildResult`. `builder::PqSignatureError` says why a signature was
  refused ([#800](https://github.com/zakura-core/common/pull/800)).
- `transaction::pq::pczt`, behind the `pczt` feature: the PCZT section for the
  post-quantum (PQ) inputs and outputs of a v7 transaction, with the roles that
  parse, sign, merge, finalize and extract it
  ([#805](https://github.com/zakura-core/common/pull/805)).
- Added `transaction::v7::LockboxId` and `transaction::v7::LockboxDeposit` for
  the per-lockbox deposits of a ZIP 248 coinbase bundle, and
  `v7::TransactionRuleError::UnassignedLockbox`
  ([#807](https://github.com/zakura-core/common/pull/807)).
- Added `v7::TransactionRuleError::SaplingBalanceNegative` and
  `v7::TransactionRuleError::CoinbaseSaplingOutputs`, which
  `TransactionData::check_v7_transaction_rules` returns for a v7 transaction
  that moves value into the Sapling pool or pays a Sapling output in a
  coinbase transaction, as ZIP 219 forbids from NU8
  ([#809](https://github.com/zakura-core/common/pull/809)).
- Convert `orchard::ValuePool` into `v7::ShieldedBundleType`
  ([#817](https://github.com/zakura-core/common/pull/817)).
- Added `v7::ValueDeltas::nsm`, the ZIP 233 NSM bundle's value pool delta: the
  negated value a v7 transaction removes from circulation. Decoding a v7
  transaction now reads an NSM delta instead of rejecting it
  ([#811](https://github.com/zakura-core/common/pull/811)).
- Added `v7::TransactionRuleError::NsmDeltaPositive`, which
  `TransactionData::check_v7_transaction_rules` returns for a positive NSM
  delta. The rules also count a removal from circulation as an output
  ([#811](https://github.com/zakura-core/common/pull/811)).
- Added `Builder::set_zip233_amount`, which sets the value a v7 transaction
  removes from circulation. The builder selects v7 for a removal, and
  `Builder::build_for_pczt` refuses one with `Error::PcztUnsupported`
  ([#811](https://github.com/zakura-core/common/pull/811)).
- Added `v7::MAX_V7_INPUT_COUNT` and `v7::TransactionRuleError::TooManyInputs`,
  which `TransactionData::check_v7_transaction_rules` returns when the legacy
  or the post-quantum input list of a v7 transaction has more than 65,536
  entries, so that every input's position fits the two bytes of its signature
  digest ([#824](https://github.com/zakura-core/common/pull/824)).
- Added `v7::TransactionRuleError::TransparentOutputTotalTooLarge`, which
  `TransactionData::check_v7_transaction_rules` returns when the legacy and
  post-quantum transparent outputs of a v7 transaction are worth more than
  `MAX_MONEY` together. The rules sum the values with checked arithmetic, so
  no number of outputs can wrap the total. This is a consensus change
  ([#825](https://github.com/zakura-core/common/pull/825)).
- Added `v7::TransactionRuleError::DuplicatePrevout`, which
  `TransactionData::check_v7_transaction_rules` returns when one previous
  output appears twice among the legacy and post-quantum inputs of a v7
  transaction, within either list or across the two. This is a consensus
  change ([#827](https://github.com/zakura-core/common/pull/827)).
- `pq::pczt::Bundle::prepare_signing` validates the transaction before a wallet
  reviews it. Both this method and `Bundle::sign` check v7 transaction rules,
  repeated outpoints, transparent coin values, and existing signatures before
  the first signing callback.
- `pq::pczt::Output::is_single_key_output_of` recomputes an output's commitment
  from a public key ([#828](https://github.com/zakura-core/common/pull/828)).
- Added `TransactionRuleError::PqInputScriptTooLarge`. `TransactionData::check_v7_transaction_rules` returns it for an authorized v7 transaction with a post-quantum input script longer than 174,080 bytes, which until now was rejected only when the spend was verified ([#870](https://github.com/zakura-core/common/pull/870)).
- Added `transaction::builder::pq_signing_encoding`, a versioned byte format
  for post-quantum signing requests and their signatures that a signer outside
  Rust can parse: `PqUnsignedTransaction::encode_signing_requests`,
  `encode_signing_requests`, `decode_signing_requests`, `encode_signatures`
  and `decode_signatures`, whose output `apply_pq_signatures` takes, with the
  `PqEncodingError` they return and the layout's `REQUESTS_MAGIC`,
  `SIGNATURES_MAGIC` and `VERSION`. Decoding refuses a wrong magic or version,
  truncated input, trailing bytes, an unknown scheme, a foreign signing
  context and a repeated request identifier
  ([#882](https://github.com/zakura-core/common/pull/882)).
- Added `transaction::pq::pczt::PaymentSummary`, `PaymentOutput` and
  `PaymentOutputKind`, and `PreparedSigner::payment_summary`, which lists
  what a PQ PCZT's transaction pays (each legacy, post-quantum and net
  shielded output with its value, the input total, the fee and any value
  removed from circulation) once the signer has checked the transaction
  against the section, for an HSM policy layer to review before signing.
  `PaymentOutput::pays_single_key` tells whether a post-quantum output pays a
  given single-key public key, and `PaymentSummary::shielded_activity` lists
  each shielded pool the transaction spends from or pays into whatever its net
  balance, so a policy can refuse shielded payments it cannot review
  ([#883](https://github.com/zakura-core/common/pull/883)).
- Added `transaction::pq::pq_input_size`, the serialized size of a
  post-quantum input as ZIP 317 counts it, `max_pq_inputs`, the most such
  inputs that fit a caller-given transaction size limit using the fixed byte
  counts in `PqSweepOverhead` to account for both v7 payload length prefixes, and
  `zip317_pq_inputs_fee`, the ZIP 317 fee of a number of identical
  post-quantum inputs with given outputs, for planning sweeps. The builder's
  own fee computation uses the same input size
  ([#884](https://github.com/zakura-core/common/pull/884)).
- Made `transaction::pq::single_key_script_sig_len`, the size of the
  `scriptSig` that spends a single-key output, public
  ([#884](https://github.com/zakura-core/common/pull/884)).
- Added `Builder::add_transparent_pq_threshold_input`, which spends a
  coin locked to a threshold body. Such inputs are signed by their
  cosigners in a PCZT; `build` and `build_for_pq_signing` refuse them
  with `Error::PqThresholdInputNeedsPczt`
  ([#880](https://github.com/zakura-core/common/pull/880)).
- Added `transaction::pq::pczt::Bundle::output_is_change_to`, which tells
  a cosigner whether an output returns funds to an address of its own
  threshold policy that the transaction spends from
  ([#880](https://github.com/zakura-core/common/pull/880)).
- Added `transaction::pq::pczt::KeyTree`, the key tree of a PQ PCZT key
  origin: a ZIP 333 single key with its scope, or a ZIP 48 threshold
  cosigner key with its script type, whose provisional value is
  `PQ_THRESHOLD_SCRIPT_TYPE`
  ([#881](https://github.com/zakura-core/common/pull/881)).
- Added `Bundle::sign_by_origin` and `PreparedSigner::sign_by_origin`,
  which ask a seed-holding signer only for keys whose origin carries its
  seed fingerprint, so a threshold cosigner can find and derive its own
  key ([#881](https://github.com/zakura-core/common/pull/881)).
- `builder::PcztParts` gains `fee` and `zip233_amount`, and
  `Builder::build_for_pczt` now accepts v7 transactions with non-zero
  ZIP 233 removals from circulation
  ([#894](https://github.com/zakura-core/common/pull/894)).
- `transaction::pq::pczt::Input` gains `required_time_lock_time`,
  `required_height_lock_time`, Updater setters
  (`set_required_time_lock_time`, `set_required_height_lock_time`,
  `set_body`), and Redactor helpers (`clear_body`, `remove_key_origin`,
  `clear_key_origins`)
  ([#894](https://github.com/zakura-core/common/pull/894)).
- `transaction::pq::pczt::Output` gains `body`, `user_address`, Updater
  setters (`set_body`, `set_user_address`), and Redactor helpers
  (`clear_body`, `remove_key_origin`, `clear_key_origins`,
  `clear_user_address`)
  ([#894](https://github.com/zakura-core/common/pull/894)).
- Added `transaction::pq::pczt::Bundle::finalize_input_with_script`,
  which verifies a caller-assembled `input_script` against ZIP 273
  before storing it on a custom-body PQ input and clearing its signing
  metadata ([#894](https://github.com/zakura-core/common/pull/894)).
- Expose separate PQ input sizes to fee rules and allow changing the marginal fee without overriding network input sizes ([#910](https://github.com/zakura-core/common/pull/910)).

### Changed

- v7 transactions follow the latest ZIP 248 revision. `lock_time` is no longer
  a common field: it is encoded at the end of the transparent bundle's
  effecting data when the bundle has inputs, and is 0 otherwise.
  `v7::Header` loses its `lock_time` field, `TransactionData::from_parts_v7`
  sets the lock time to 0 without transparent inputs, and the header and
  transparent effects digests use the personalizations `ZTxIdHeadersH_v7` and
  `ZTxIdTranspaH_v7`. Every v7 transaction identifier and signature digest
  changes ([#765](https://github.com/zakura-core/common/pull/765)).
- `TransactionDigest::digest_transparent` takes the transaction's lock time,
  and `TransparentDigests` gains a `lock_time` field
  ([#765](https://github.com/zakura-core/common/pull/765)).
- A v7 coinbase bundle's `blockHeight` may be any nonzero `u32`, and a v7
  coinbase transaction's expiry height is no longer limited to 499,999,999.
  ZIP 203's limit still applies to other v7 transactions, including in the
  transaction builder ([#765](https://github.com/zakura-core/common/pull/765)).
- Renamed `transaction::builder::NU7_1_DEFAULT_TX_EXPIRY_DELTA` to
  `NU8_DEFAULT_TX_EXPIRY_DELTA`
  ([#787](https://github.com/zakura-core/common/pull/787)).
- Changed the consensus branch ID that NU8 transactions commit to, following
  `BranchId::Nu8`. This changes the identifiers and signature digests of v7
  transactions, and the signature digests of v5 and v6 transactions built for
  NU8 ([#787](https://github.com/zakura-core/common/pull/787)).
- Every v7 transparent bundle encodes and digests a PQ input list and a PQ
  output list after the legacy ones, as two zero counts when it has neither.
  The lock time follows them and is present when the bundle has a legacy or PQ
  input. The identifier and signature digests of every v7 transaction with a
  transparent bundle change, and so does the authorizing data commitment of
  every one with a transparent input. A PQ output with an undefined format or
  scheme doesn't decode, and the v7 transaction rules count PQ inputs and
  outputs under the transparent delta. `TransactionData::transparent_bundle`
  holds only the legacy entries, so it is `None` for a transaction whose
  transparent bundle has only PQ entries; read those with
  `TransactionData::pq_parts`
  ([#796](https://github.com/zakura-core/common/pull/796)).
- `TransactionData::map_bundles` and `TransactionData::try_map_bundles` take
  a closure that maps the PQ parts
  ([#796](https://github.com/zakura-core/common/pull/796)).
- `TransactionDigest::digest_transparent` no longer takes the lock time, and
  `TransparentDigests` no longer has a `lock_time` field.
  `TransactionDigest::digest_v7` takes the lock time and the PQ parts instead,
  and `V7TxIdDigests` gains `transparent_lock_time` and `pq_effects_digest`.
  `txid::BlockTxCommitmentDigester`'s `TransparentDigest` is now a hash state
  and its `V7Digest` the PQ auth digest
  ([#796](https://github.com/zakura-core/common/pull/796)).
- `builder::Error` has the new variants `PqRequiresV7`, `PqInputKeyMismatch`
  and `PqSigning` ([#798](https://github.com/zakura-core/common/pull/798)).
- A builder with a PQ input or output selects v7, and refuses another proposed
  version with `Error::PqRequiresV7`
  ([#798](https://github.com/zakura-core/common/pull/798)).
- `builder::Error` has the new variant `PqSignature`, which `Builder::build`
  returns before building anything if a PQ input was added by public key
  ([#800](https://github.com/zakura-core/common/pull/800)).
- **Breaking:** `builder::PcztParts` has a new field, `pq_transparent`, that
  holds the PQ section. Code that constructs or exhaustively destructures
  `PcztParts` must name it
  ([#805](https://github.com/zakura-core/common/pull/805)).
- `Builder::build_for_pczt` now builds a v7 PCZT for a standard transaction
  without shielded spends, outputs or actions, where it returned
  `Error::PcztUnsupported` for every v7 transaction
  ([#805](https://github.com/zakura-core/common/pull/805)).
- The v7 coinbase bundle encodes its lockbox deposits as ZIP 248's
  `mLockboxDeposits` map instead of one `lockboxValue`.
  `v7::CoinbaseBundle::new` and `builder::V7CoinbaseConfig::new` take a
  `Vec<LockboxDeposit>`, `CoinbaseBundle::lockbox_value` is replaced by
  `lockbox_deposits`, the `V7CoinbaseConfig::lockbox_value` field by
  `lockbox_deposits`, and `v7::CoinbaseError` gains `UnorderedLockboxDeposits`
  and `ZeroLockboxDeposit`
  ([#807](https://github.com/zakura-core/common/pull/807)).
- **Breaking:** `builder::Error` gains `SaplingDeposit`, which `Builder::build`
  and `Builder::build_for_pczt` return from NU8 when the Sapling outputs are
  worth more than the Sapling spends (ZIP 219)
  ([#809](https://github.com/zakura-core/common/pull/809)).
- From NU8 a coinbase `Builder` has no Sapling builder, so
  `Builder::add_sapling_output` returns `Error::SaplingBuilderNotAvailable`
  (ZIP 219) ([#809](https://github.com/zakura-core/common/pull/809)).
- Build v7 PCZTs with Sapling, Orchard and Ironwood bundles alongside the legacy
  and post-quantum transparent parts using `Builder::build_for_pczt`. Empty
  shielded pools are omitted and v7 coinbase PCZTs remain unsupported
  ([#817](https://github.com/zakura-core/common/pull/817)).
- Convert `V7ShieldedSighashes` with `into_sapling_digests()` or
  `into_orchard_digests(pool)`. A pool mismatch reports the expected and actual
  bundle in `SighashError::IncompatibleShieldedPool`
  ([#817](https://github.com/zakura-core/common/pull/817)).
- `PreparedPqInputs::verify` now takes only the network and input index.
  Preparing the verifier copies the PQ inputs and lock time so the cached
  digests cannot be used with another transaction. Prepare again after
  changing the transaction or its input scripts
  ([#820](https://github.com/zakura-core/common/pull/820)).
- **Breaking:** `builder::Error` gains `Zip233RequiresV7`, which the builder
  returns when a transaction removes value from circulation and the proposed
  version is not v7 ([#811](https://github.com/zakura-core/common/pull/811)).
- `Transaction::read`, `Envelope::txid` and `Envelope::auth_digest` reject a v7
  transaction whose legacy or post-quantum input list has more than 65,536
  entries. This is a consensus change
  ([#824](https://github.com/zakura-core/common/pull/824)).
- `Builder::build`, `Builder::build_for_pq_signing` and
  `Builder::build_for_pczt` return `Error::V7Transaction` with
  `TransactionRuleError::DuplicatePrevout`, before making any signature, for
  a v7 transaction that spends one outpoint twice
  ([#827](https://github.com/zakura-core/common/pull/827)).
- `pq::pczt::Bundle::sign` checks every input and computes every digest before
  it calls the signer callback, so a refused section releases no signature. It
  verifies an input's existing signature or `scriptSig` instead of skipping the
  input, and returns the new `SignerError::InvalidExistingSignature`
  ([#828](https://github.com/zakura-core/common/pull/828)).
- `pq::pczt::Input::parse` refuses the null outpoint, a `scriptSig` that does not
  push the input's body last, and a key origin whose account or key index is
  2^31 or more. `pq::pczt::Output::parse` refuses such a key origin, and
  `pq::pczt::Bundle::parse` refuses two inputs that spend one outpoint.
  `ParseError` gains `NullPrevout`, `InvalidScriptSig`, `InvalidKeyOrigin` and
  `DuplicatePrevout` ([#828](https://github.com/zakura-core/common/pull/828)).
- `Builder::add_transparent_pq_input` and
  `Builder::add_transparent_pq_input_external` refuse the null outpoint and an
  outpoint that a legacy or PQ input added before already spends, with the new
  `builder::Error::PqInputNullPrevout` and
  `builder::Error::PqInputDuplicatePrevout`
  ([#828](https://github.com/zakura-core/common/pull/828)).
- **Breaking:** every v7 signature digest commits to the post-quantum (PQ)
  coins that the transaction's PQ inputs spend, through a new
  `pq_spent_outputs_digest` (S.4b) after `scriptpubkeys_sig_digest` (S.4).
  Legacy transparent, PQ, Sapling, Orchard and Ironwood signatures all commit
  to it. The PQ signature context no longer carries that digest, so it enters
  a PQ signature digest once. Every v7 signature digest changes;
  transaction identifiers and authorizing data commitments do not
  ([#829](https://github.com/zakura-core/common/pull/829)).
- **Breaking:** `sighash::V7SignatureHashes::new` takes the PQ coins that the
  transaction's PQ inputs spend, one per PQ input in input order (empty
  without PQ inputs), and returns `SighashError::SpentOutputMismatch` for any
  other number. `V7SignatureHashes::pq_signature_hash` takes only the input
  index and uses those coins
  ([#829](https://github.com/zakura-core/common/pull/829)).
- `sighash::signature_hash` returns `SighashError::SpentOutputMismatch` for a
  v7 transaction with PQ inputs, since it has no PQ coins to commit to. Use
  `V7SignatureHashes::new` for those transactions
  ([#829](https://github.com/zakura-core/common/pull/829)).
- A PQ transparent signing request's key origin now carries the key's scope,
  the hardened path level between the account and the key index (0, the
  external scope, is the only one defined so far):
  `transaction::pq::pczt::KeyOrigin::new` takes the scope after the account,
  and `KeyOrigin::scope` reads it back
  ([#850](https://github.com/zakura-core/common/pull/850)).
- Wallet builders keep NU7's 120-block default expiry and NU7's shielded action
  limits from NU8, in place of ZIP 223's 150 blocks and lower limits.
  `NU8_DEFAULT_TX_EXPIRY_DELTA` is now 120
  ([#853](https://github.com/zakura-core/common/pull/853)).
- The transaction builder checks a PQ input's key against the spent coin's
  BLAKE2b-256 commitment instead of a SHA-256 one
  ([#862](https://github.com/zakura-core/common/pull/862)).
- The builder and PCZT finalizer push raw PQ signatures. The fee estimator counts one fewer byte per signature ([#865](https://github.com/zakura-core/common/pull/865)).
- `PqSigningRequest::signing_context` now returns `ZcashT` for every
  request. External signers pass it to Bonsai alongside the input digest
  ([#871](https://github.com/zakura-core/common/pull/871)).
- Removed the network argument from `transaction::pq::PreparedPqInputs::verify`
  and the PCZT methods `transaction::pq::pczt::Bundle::sign` and
  `Bundle::prepare_signing`
  ([#871](https://github.com/zakura-core/common/pull/871)).
- External PQ signers pass `PqSigningRequest::digest` and
  `PqSigningRequest::signing_context` to Bonsai's `sign(message, context)`
  separately instead of prefixing the context to the digest
  ([#872](https://github.com/zakura-core/common/pull/872)).
- **Breaking:** `transaction::pq::pczt::SignerError` gains `Unsummarizable`,
  which `Bundle::prepare_signing` and `Bundle::sign` return for a coinbase
  transaction or one whose value totals are out of range
  ([#883](https://github.com/zakura-core/common/pull/883)).
- `pq::pczt::Input::set_key_origin` and `pq::pczt::Output::set_key_origin` return
  `Result<(), pq::pczt::ParseError>`. They refuse a key origin whose account or key
  index is 2^31 or more with `ParseError::InvalidKeyOrigin`, as the parsers do, and
  keep the current origin. Previously the updater stored origins that the parser rejects
  ([#890](https://github.com/zakura-core/common/pull/890)).
- Use a v7-specific BLAKE2b personalization for transparent authorization. This changes the authorizing commitment of v7 transactions that spend a legacy or post-quantum transparent input ([#892](https://github.com/zakura-core/common/pull/892)).
- PQ PCZT inputs hold one signature and one key origin per public key
  (`Input::partial_signatures`, `Input::key_origins`) in place of a single
  `signature` and `key_origin`. `Input::set_key_origin` now takes the
  public key and refuses a key the input's body does not name. The
  Signer, Combiner and Spend Finalizer handle threshold inputs, and
  parsing rejects signatures or origins for keys the body does not name
  ([#880](https://github.com/zakura-core/common/pull/880)).
- The PQ PCZT Spend Finalizer, `transaction::pq::pczt::Bundle::finalize_spends`,
  now takes the transaction's effects, as the Signer does. It writes each
  `scriptSig` only from signatures that verify against the input's digest,
  so a forged signature merged in by a Combiner cannot take the place of a
  valid one. It returns the new `SpendFinalizerError::EffectsMismatch` and
  `SpendFinalizerError::Sighash` errors, and `MissingSignature` when fewer
  valid signatures remain than the input requires
  ([#880](https://github.com/zakura-core/common/pull/880)).
- The PQ PCZT `KeyOrigin` now names its key tree (`KeyOrigin::tree`) in
  place of a bare scope, and `KeyOrigin::new` takes the tree in place of
  the scope. Parsing and `Input::set_key_origin` refuse an input origin
  in the other tree from the input's body, or a ZIP 48 origin with
  another script type. Parsing and `Output::set_key_origin` refuse an
  output origin that is not a ZIP 333 key. Parsing reports a wrong tree
  as the new `ParseError::KeyTreeMismatch`, and a wrong script type as
  `ParseError::InvalidKeyOrigin`. `Input::set_key_origin` returns
  `ParseError::UnknownKey` for a key the body does not name, and both
  `set_key_origin` methods return `ParseError::KeyTreeMismatch` for a
  wrong tree
  ([#881](https://github.com/zakura-core/common/pull/881)).
- From the NU8 activation height, standard wallet fees cover 160 aggregate transparent input bytes per action in every transaction version. Legacy input estimates include room for the v7 sighash record
  ([#898](https://github.com/zakura-core/common/pull/898)).
- Aligned `transaction::pq::pczt` with ZIP 374 PCZT v3:
  - Renamed `Input::script_sig` to `Input::input_script`,
    `ParseError::{ScriptSigTooLarge, InvalidScriptSig}` to
    `ParseError::{InputScriptTooLarge, InvalidInputScript}`, and
    `TxExtractorError::MissingScriptSig` to
    `TxExtractorError::MissingInputScript`; aligned `Input::parse` and
    `Output::parse` parameter orders with ZIP 374.
  - Automatic PQ threshold finalization requires ascending public-key order.
    Signers can still contribute signatures for caller-assembled scripts that
    use another key order. Caller-supplied scripts are reserved for custom bodies,
    including when the separate body field was redacted.
  - Both PQ finalizers check the transaction-local v7 rules, including duplicate
    outpoints across legacy and PQ inputs, before updating the bundle.
  - Combining PQ inputs requires equal lock-time requirements, including
    whether each requirement is present.
  - Made `Input::body` optional (`Option<&[u8]>`); the Signer and Spend
    Finalizer enforce each PQ input's `required_time_lock_time` and
    `required_height_lock_time` against `tx.lock_time()`, and the Spend
    Finalizer verifies every existing or assembled `input_script`
    against ZIP 273 before clearing `body`, `partial_signatures`, and
    `key_origins` while preserving `sequence`,
    `required_time_lock_time`, and `required_height_lock_time`.
  - Changed `Output::key_origin` (`Option<KeyOrigin>`) to a per-key map
    `Output::key_origins` (`BTreeMap<Vec<u8>, KeyOrigin>`), and updated
    `Output::set_key_origin` to take the public key.
  - Preserve each key’s derivation ZIP and branch independently of the spending
    script. Parsing and combining retain unusable origins. Signing by origin skips them.
  - For PQ-only inputs with lock-time requirements, signing and finalization
    require the exact ZIP 374 lock time, preferring height when all inputs allow it.
  - Updated `Bundle::sign_by_origin` / `PreparedSigner::sign_by_origin` to
    take `coin_type` and skip origins whose coin type differs.
  - Added `ParseError::{InvalidRequiredTimeLockTime, InvalidRequiredHeightLockTime}`
    and `SpendFinalizerError::{TransactionRule, InvalidIndex, MissingBody,
    StandardBody, InvalidInputScript}`
    ([#894](https://github.com/zakura-core/common/pull/894)).
- The external transaction builder and PCZT signer now refuse Bonsai signatures that
  skip a qualifying counter. Handle the new `PqSignatureError::NonCanonical` variant
  when matching errors. The PCZT finalizer ignores such partial signatures. Consensus
  verification is unchanged ([#905](https://github.com/zakura-core/common/pull/905)).
- `transaction::pq::pczt::KeyOrigin::new` now takes a ZIP number and the full
  path after it. Read them with `zip_number()` and `path()` in place of
  `KeyTree` and the individual path fields. ZIP 48 callers must include the
  zero change element between the script type and the key index exactly once
  ([#907](https://github.com/zakura-core/common/pull/907)).
- Apply ZIP 317 revision 3 input weights to NU8 transaction and sweep fees ([#910](https://github.com/zakura-core/common/pull/910)).

### Removed

- **Breaking:** Removed `v7::BundleRuleError::InactiveBundle`. The ZIP 233 NSM
  bundle was its only use
  ([#811](https://github.com/zakura-core/common/pull/811)).
- Removed `KeyOrigin::scope`; read the scope from `KeyOrigin::tree`
  ([#881](https://github.com/zakura-core/common/pull/881)).
- Removed `ParseError::ScriptSigMismatch` and the single-key
  signature-to-`input_script` equality check on parse/combine so
  finalized copies combine cleanly with partially signed copies
  ([#894](https://github.com/zakura-core/common/pull/894)).
- Removed `KeyTree`, `ParseError::KeyTreeMismatch`, and the `KeyOrigin`
  accessors `account`, `tree`, `key_index`, `profile`, and
  `derivation_version`. Use `zip_number()`, `path()`, `scheme()`, and
  `mode()` instead ([#894](https://github.com/zakura-core/common/pull/894),
  [#907](https://github.com/zakura-core/common/pull/907)).

### Fixed

- Transactions before v7 no longer expose mapped PQ inputs or outputs through
  `pq_parts`. Freezing rejects these entries because the transaction format
  cannot encode them or include them in the transaction ID
  ([#820](https://github.com/zakura-core/common/pull/820)).
- `pq::pczt::PreparedSigner::sign` and `pq::pczt::Bundle::sign` now store
  signatures only after the entire batch succeeds. If the callback or signature
  check fails, the caller can retry with the original bundle
  ([#889](https://github.com/zakura-core/common/pull/889)).
- `Builder::add_transparent_p2pkh_input` and `Builder::add_transparent_p2sh_input`
  refuse an outpoint that a PQ input added before already spends, with
  `transparent::builder::Error::DuplicatePrevout`. `Builder::build` and
  `Builder::build_for_pczt` refuse a transaction in which a PQ input and another
  input spend one outpoint, with `Error::PqInputDuplicatePrevout`, before they
  sign anything. The builder signed such a transaction, which no block can
  include, when the legacy input came after the PQ input
  ([#890](https://github.com/zakura-core/common/pull/890)).
- `Transaction::read` refuses a v6 transaction that has an Orchard bundle and whose
  consensus branch predates NU6.3. `Transaction::write` already refused such a
  transaction, so every v6 transaction that decodes now encodes again
  ([#891](https://github.com/zakura-core/common/pull/891)).

## [6.0.0-rc.1] - 2026-11-29

### Added

- Added `transaction::v7`, the bundle-agnostic layer of the ZIP 248 v7
  transaction format: the bundle registry (`BundleType`, `BundleVariant`,
  `BundleId`, `Registration`), and the `Envelope` encoding with opaque bundle
  payloads, the ZIP 248 parsing rules, and a nonzero consensus branch ID
  (`EnvelopeError`). `Registration` and `EnvelopeError` are non-exhaustive,
  since the registry and the rules may grow while ZIP 248 is a draft.
  `Envelope::txid` and `Envelope::auth_digest` compute the transaction
  identifier and authorizing data commitment from per-bundle digests, which a
  caller can supply for bundles it does not understand
  ([#751](https://github.com/zakura-core/common/pull/751)).
- Added `TxVersion::V7`, the ZIP 248 v7 transaction format, which is valid
  only under `BranchId::Nu7_1`. `Transaction::read`, `Transaction::write`, the
  transaction identifier, the authorizing data commitment, and `Block::read`
  support it. `TxVersion` is exhaustive, so the new variant breaks exhaustive
  matches ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `TransactionData::from_parts_v7`, `TransactionData::v7_fields`,
  `TransactionData::coinbase_bundle`, `TransactionData::value_pool_deltas`, and
  `TransactionData::is_coinbase`, with the types `v7::V7Fields`,
  `v7::ValueDeltas`, `v7::CoinbaseBundle`, `v7::MinerPoll`, `v7::MinerSignal`,
  `v7::CoinbaseError`, `v7::BundleRuleError`, `v7::MAX_COINBASE_DATA_LEN`, and
  `v7::SIGHASH_INFO_V0`. `V7Fields`, `ValueDeltas`, `CoinbaseError`, and
  `BundleRuleError` are non-exhaustive while ZIP 248 is a draft, so
  `V7Fields` and `ValueDeltas` are built from their `Default` values.
  `from_parts_v7` returns a `v7::BundleRuleError` for parts that break a
  ZIP 248 bundle-local rule, specify an unsupported branch, or set an expiry
  height above 499,999,999.
  Rejected bundles include Sapling spends with different anchors, a transparent or coinbase value pool delta without
  its bundle, a coinbase transaction with transparent inputs, Sapling spends,
  or Orchard or Ironwood spends enabled, or an Orchard or Ironwood bundle whose
  version is not that of its pool in the transaction's consensus branch.
  `TransactionData::freeze` checks the same rules again for v7 data, whose
  bundles `map_bundles` and `try_map_bundles` can replace. The rule that
  transparent signatures use `SIGHASH_ALL` is checked by script verification
  under `zcash_script`'s `Flags::SigHashAllOnly` instead. Decoding a v7
  transaction into `TransactionData` enforces the same rules, and rejects
  bundles that are not registered or that the registry does not permit in
  their map, missing authorizing data, and signatures that do not use sighash
  variant 0; `v7::Envelope` still parses such transactions. Full validators
  still check the rules that relate the values of bundles to each other or to
  the chain, such as the balance of the value pool deltas and the sign of the
  fee ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `sighash::V7SignatureHashes` to prepare the transaction ID and previous-output
  commitments once when computing multiple v7 signature hashes.
- Added the ZIP 248 sighash variant 0 signature digest:
  `sighash::SignableInput::V7Shielded`, `v7::ShieldedBundleType`,
  `v7::ShieldedSignature`, and `sighash::SighashError`. `SignableInput` is
  exhaustive, so the new variant breaks exhaustive matches; `SighashError` is
  non-exhaustive ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `v7::Envelope::txid` and `v7::Envelope::auth_digest`, which compute
  the digest of each bundle whose pair the registry gives an encoding in that
  map from its payloads alone, and take from the caller, through a
  `Fn(BundleId) -> Option<[u8; 32]>`, the digests of the others. The
  identifier reads only the effecting payloads, and the authorizing digest
  each authorizing payload with its effecting payload, which gives its counts.
  Unlike `Transaction::read`, neither needs a known consensus branch, the
  authorizing data, sighash variant 0, or the bundle-local rules that relate
  bundles; each `sighashInfo` is hashed as its field encoding. The payloads
  are decoded with the typed field decoders, so they must still pass checks
  beyond the ZIP 248 parsing rules that only consensus-invalid transactions
  fail: transparent output values at most `MAX_MONEY`, canonical
  Sapling `cmu`, `rk` and anchor, and canonical Orchard and Ironwood
  `nullifier`, `cmx`, `cv`, `rk` and anchor. They return the new
  `v7::DigestError`: `MissingDigest` if a needed digest is not supplied, and
  `InvalidPayload`, naming the bundle and map, if a registered payload does
  not decode
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Added `TxDigests::v7_digests` and the non-exhaustive `V7TxIdDigests`. The
  new public field breaks `TxDigests` struct literals
  ([#752](https://github.com/zakura-core/common/pull/752)).

- Added `TransactionData::check_v7_transaction_rules` and the non-exhaustive
  `v7::TransactionRuleError`. The check covers these consensus rules, each
  of which one v7 transaction decides by itself: the fee delta is not
  negative in a coinbase transaction and not positive otherwise, the value
  pool deltas sum to zero, the transaction has an input and an output, an
  Orchard or Ironwood bundle has spends or outputs enabled, the Orchard pool
  balance is not negative, no transparent input has a null previous output,
  the transparent delta is at least the negated total of the transparent
  outputs and equal to it without transparent inputs, and a coinbase
  transaction has no Orchard actions, expires at its block height, and has a
  coinbase delta equal to the block subsidy less the lockbox deposit and the
  ZIP 235 fee contribution, which is 60% of its fee delta, rounded down. That
  delta has no term for the value ZIP 271 pays out of the lockbox, which
  ZIP 248 leaves out. The check does not verify proofs or signatures, or any
  rule on the contents of a shielded bundle, and it does not check the limit
  of 65,535 Sapling spends, Sapling outputs, and Orchard or Ironwood actions,
  a previous output or nullifier that the transaction repeats, or the total
  value of the transparent outputs of a transaction with transparent inputs.
  Decoding does not run it, because a transaction that breaks one of these
  rules is well-formed. Full validators still check the rules that need the
  block or the spent outputs
  ([#757](https://github.com/zakura-core/common/pull/757)).
- Added `sighash::V7ShieldedSighashes`, the signature digests of one Sapling,
  Orchard, or Ironwood bundle of a v7 transaction. It converts into that
  bundle's `SignatureDigests`, to pass to its builder or batch validator, and
  preserves the pool when converting Orchard or Ironwood digests. Its
  `spend_auth` and `binding` methods read the digests. Prepare the
  transaction once with `V7SignatureHashes::new`, then call
  `shielded_sighashes` for each pool. The method returns
  `SighashError::MissingBundle` if the transaction has no such bundle, and
  `SighashError::IndexOutOfRange` if the bundle has more spends or actions than
  a two-byte position can number
  ([#753](https://github.com/zakura-core/common/pull/753)).
- Added ZIP 248 v7 transaction construction to `builder::Builder`. A standard
  transaction is built as v7 after `Builder::propose_version(TxVersion::V7)`,
  which is valid from NU7.1; its fee is stated in the fee bundle, and each
  Sapling, Orchard, and Ironwood signature signs its own digest
  ([#754](https://github.com/zakura-core/common/pull/754)).
- Added `builder::BuildConfig::V7Coinbase` and `builder::V7CoinbaseConfig` for
  building a v7 coinbase transaction. The builder derives its coinbase bundle
  and value pool deltas from the block subsidy, lockbox deposit, and gross fees.
  It calculates the rounded ZIP 235 contribution and requires the outputs to pay exactly the
  subsidy less the lockbox deposit, plus the fees less the ZIP 235
  contribution. `BuildConfig` is exhaustive, so the new variant breaks
  exhaustive matches ([#754](https://github.com/zakura-core/common/pull/754)).
- Added the `builder::Error` variants `CoinbaseVersionMismatch`,
  `InvalidExpiryHeight`, `V7Coinbase`, `V7Bundle`, `V7Transaction`,
  `Sighash`, and `PcztUnsupported`. `InvalidExpiryHeight` rejects a v7
  transaction whose expiry height is above ZIP 203's limit of 499999999.
  `V7Bundle` reports bundle-local errors, including mismatched Sapling spend anchors.
  `V7Transaction` reports a transaction-wide consensus error before signing.
  Transparent inputs and shielded bundles share one prepared v7 signing context.
  `Error` is exhaustive, so they break exhaustive matches
  ([#754](https://github.com/zakura-core/common/pull/754)).

### Changed

- Changed `TxVersion::valid_in_branch` and `TxVersion::suggested_for_branch` to
  treat `BranchId::Nu7_1` like `BranchId::Nu7`
  ([#751](https://github.com/zakura-core/common/pull/751)).
- On local networks that activate NU7.1 directly, the transaction builder applies
  the NU7 expiry and shielded action limits, and ZIP 318 uses NU7 block spacing
  from that height ([#751](https://github.com/zakura-core/common/pull/751)).
- Decoding a v7 transaction into `TransactionData` now rejects a value pool
  delta for the ZIP 233 bundle with the new
  `v7::BundleRuleError::InactiveBundle`, on the assumption that NU7.1 does
  not activate that bundle. `v7::ValueDeltas` no longer has the `nsm` field,
  so typed v7 data cannot carry that delta. `v7::Envelope` still parses and
  identifies such a transaction
  ([#757](https://github.com/zakura-core/common/pull/757)).

- The v4, v5 and v6 transaction writers return `InvalidInput` before writing
  any bytes for a v7 transaction. Use `Transaction::write` for automatic
  format selection.

- At NU7.1 the standard wallet builder selects v5 for a transaction that can use
  it and v6 when Ironwood is required. Explicit version requests are preserved.
- Renamed `v7::Envelope::txid` and `v7::Envelope::auth_digest`, which take
  the digest of every bundle from the caller and so identify any well-formed
  envelope, to `txid_with_bundle_digests` and `auth_digest_with_bundle_digests`
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Changed `sighash::signature_hash` to return
  `Result<SignatureHash, SighashError>`. It rejects a v7 transparent signature
  that does not use `SIGHASH_ALL`, a signer that belongs to another
  transaction version, and spent outputs that do not match the transparent
  inputs ([#752](https://github.com/zakura-core/common/pull/752)).
- Changed `TransactionData::from_parts` to panic for `TxVersion::V7`, whose
  data is constructed with `from_parts_v7`
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Changed `TransactionDigest`: `digest_transparent` and `digest_ironwood` take
  the transaction version, `combine` takes the digest of the v7-only parts,
  and implementations provide `V7Digest` and `digest_v7`. The bundle digests
  of `BlockTxCommitmentDigester` are now `None` for a bundle without
  authorizing data ([#752](https://github.com/zakura-core/common/pull/752)).
- Changed `TransactionData::fee_paid` to return the explicit fee of a v7
  transaction without looking up previous outputs, and zero for a v7 coinbase
  transaction ([#752](https://github.com/zakura-core/common/pull/752)).
- Changed `txid::to_txid` to support `TxVersion::V7`. It panics for v7
  digests that lack `TxDigests::v7_digests`, which `txid::TxIdDigester`
  computes for every v7 transaction
  ([#752](https://github.com/zakura-core/common/pull/752)).
- Documented that `sighash_v4::v4_signature_hash` panics for a
  `SignableInput::V7Shielded` signature, which exists only in v7 transactions;
  `sighash::signature_hash` returns `SighashError::SignerVersionMismatch` for
  it instead ([#752](https://github.com/zakura-core/common/pull/752)).
- The transaction builder uses the all-zero outgoing viewing key for Sapling and
  Ironwood coinbase payouts so that anyone can recover them as required by ZIP 213.
  Pre-v7 transactions compute the shared shielded signing digest once across pools
  ([#754](https://github.com/zakura-core/common/pull/754)).
- The transaction builder returns an error, for every transaction version, when the
  Sapling net balance fits in an `i64` but is outside the range of a Zcash amount.
  It used to panic ([#754](https://github.com/zakura-core/common/pull/754)).

- Changed `Builder::build_for_pczt` to return `Error::PcztUnsupported` for a
  v7 transaction, which PCZTs cannot represent yet
  ([#754](https://github.com/zakura-core/common/pull/754)).
- Wallet builders use a 150-block default expiry and the ZIP 223 shielded action
  limits from the configured NU7.1 target height
  ([#755](https://github.com/zakura-core/common/pull/755)).

### Removed

- Removed the public `sighash_v5` and `sighash_v6` modules. Use
  `sighash::signature_hash`, which computes the same digests and rejects the
  signers of other transaction versions
  ([#752](https://github.com/zakura-core/common/pull/752)).

## [5.4.0] - 2026-11-10

### Changed

- Sped up reading Orchard bundles by decoding all of a bundle's Action points
  together; when a bundle has several errors, the one reported may differ
  ([#731](https://github.com/zakura-core/common/pull/731)).

## [5.0.0] - 2026-11-02

### Added

- Added the `backend-sensei` feature forwarding the Orchard backend selection
  ([#624](https://github.com/zakura-core/common/pull/624)).
- Added the default-enabled `equihash` feature, which controls the
  `zakura-equihash` dependency and the `block::equihash` re-export. Wallets
  can disable it with `default-features = false`; block header parsing,
  serialization, hashing and the Equihash solution bytes are unchanged
  ([#654](https://github.com/zakura-core/common/pull/654)).

- Added `TransactionData::<Authorized>::read`, which parses a transaction without computing its transaction ID
  ([#665](https://github.com/zakura-core/common/pull/665)).

### Changed

- Sped up transaction and block header parsing by reading Orchard-family
  proof bytes and Equihash solutions in bulk
  ([#631](https://github.com/zakura-core/common/pull/631)).
- `block::equihash` now requires the `equihash` feature, and `std` no longer
  enables `zakura-equihash`. Consumers that disable default features and use
  the re-export must enable `equihash`
  ([#654](https://github.com/zakura-core/common/pull/654)).
- Sapling bundle parsing no longer decompresses value commitments;
  `Transaction::read` is about twice as fast on Sapling-heavy transactions.
  A transaction whose Sapling `cv` is not a valid, non-small-order point now
  parses, and Sapling verification rejects it
  ([#638](https://github.com/zakura-core/common/pull/638)).

## [4.0.0] - 2026-10-20

### Added

- Added the default `pczt` feature, which gates
  `transaction::builder::DeferredPcztBuilder`, `Builder::build_for_pczt`,
  `PcztResult` and `PcztParts`, and is implied by `transparent-inputs`. Builds
  without default features that use these APIs must enable it
  ([#580](https://github.com/zakura-core/common/pull/580)).
- Added `transaction::builder::Builder::build_coinbase`, which builds a
  coinbase transaction without wallet spending keys or a fee rule through
  the existing validation and construction path; a standard transaction
  configuration fails with
  `Error::Coinbase(transparent::coinbase::Error::InvalidBuilderConfiguration)`
  ([#587](https://github.com/zakura-core/common/pull/587)).
- Added the default-enabled `backend-halo2` feature forwarding the Orchard
  backend selection; builds with `--no-default-features` must enable it
  ([#591](https://github.com/zakura-core/common/pull/591)).
- Added the default-enabled `wallet` feature gating wallet derivation and
  PCZT construction; `pczt`, `transparent-inputs`, and `test-dependencies`
  select it automatically
  ([#587](https://github.com/zakura-core/common/pull/587)).
- Added height-aware default expiry and padded shielded budget helpers for downstream wallets ([#598](https://github.com/zakura-core/common/pull/598)).

### Changed

- Renamed `DEFAULT_TX_EXPIRY_DELTA` to `PRE_NU7_DEFAULT_TX_EXPIRY_DELTA`; use `default_tx_expiry_delta` for height-aware construction ([#598](https://github.com/zakura-core/common/pull/598)).
- Default ordinary and deferred PCZT expiry to 120 blocks from the target height at NU7, preserving explicit overrides and coinbase expiry ([#598](https://github.com/zakura-core/common/pull/598)).
- Reject ordinary, PCZT, and deferred construction when padded shielded bundles exceed the NU7 per-pool or combined block budget ([#598](https://github.com/zakura-core/common/pull/598)).

### Removed

- Removed the `memuse::DynamicUsage` implementation for `BlockHash`, together with the `memuse` dependency. Code that measured it with `dynamic_usage()` no longer compiles
  ([#589](https://github.com/zakura-core/common/pull/589)).

## [3.0.0] - 2026-10-13

### Changed

- Changed the note-encryption dependency family exposed through Sapling and
  Orchard transaction/builder types to `zakura-note-encryption`, retaining
  allocation and pre-ZIP-212 support
  ([#540](https://github.com/zakura-core/common/pull/540)).
- Updated transparent dependency types to `secp256k1` 0.33 and `zcash_script`
  0.6, removing obsolete prerelease `block-buffer` and `crypto-common` pins
  ([#545](https://github.com/zakura-core/common/pull/545)).
- `transaction::builder::cached_orchard_proving_key` now returns a `Result`,
  rejecting historical circuit versions
  ([#553](https://github.com/zakura-core/common/pull/553)).
- The transaction builder no longer supports Orchard spends or outputs for
  target heights before NU6.3 activation, and coinbase transactions no longer
  include an Orchard-pool bundle
  ([#553](https://github.com/zakura-core/common/pull/553)).
- Raised the minimum supported Rust version from 1.91 to 1.97
  ([#567](https://github.com/zakura-core/common/pull/567)).

## [2.1.0] - 2026-09-29

### Changed

- Switched Equihash verification to the maintained `zakura-equihash` package
  ([#44](https://github.com/zakura-core/common/pull/44)).

## [2.0.0] - 2026-09-23

### Changed

- Replaced the `zcash_protocol 0.10` and `zcash_transparent 0.10` dependencies
  with `zakura-protocol` and `zakura-transparent` 2.0.0, whose types appear in
  this crate's API ([#471](https://github.com/zakura-core/common/pull/471)).
- Made NU7 select and validate V6 transactions without requiring the
  `zcash_unstable="nu7"` configuration flag
  ([#474](https://github.com/zakura-core/common/pull/474)).

### Removed

- Removed the obsolete `zip-233` Cargo feature and its V6 transaction-field
  encoding; V6 headers remain 20 bytes
  ([#458](https://github.com/zakura-core/common/pull/458)).
- Removed the gated `TxVersion::has_zip233`, `TransactionData::zip233_amount`,
  and `Builder::set_zip233_amount` APIs, plus the amount arguments on
  `TransactionData::from_parts`, `TransactionData::from_parts_v6`, and
  `TransactionDigest::digest_header`. Consumers of the old opt-in API must
  remove those calls and arguments
  ([#458](https://github.com/zakura-core/common/pull/458)).

## [1.0.1] - 2026-08-29

### Changed

- Moved the repository from zakura-core/libraries to zakura-core/common;
  crate metadata and the packaged README now point at the new URL
  ([#266](https://github.com/zakura-core/common/pull/266)).

## [1.0.0] - 2026-08-28

### Changed

- Renamed the package from `zcash_primitives` to `zakura-primitives`; the
  library target keeps its original name, so existing `use` paths compile
  unchanged.
- Updated `ff` from 0.13 to 0.14 and `rand_core` from 0.6 to 0.10; RNG type
  parameters on the transaction builder's `build`, `build_for_pczt`, and
  `mock_build` methods now take the `Rng` trait bound in place of `RngCore`.
- Replaced the `jubjub` dependency with `zakura-jubjub` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `orchard` dependency with `zakura-orchard` 1.0.0, whose types
  appear in this crate's API.
- Replaced the `redjubjub` dependency with `zakura-redjubjub` 1.0.0.
- Replaced the `sapling-crypto` dependency with `zakura-sapling-crypto` 1.0.0,
  whose types appear in this crate's API.
- Raised the minimum supported Rust version from 1.88 to 1.91.

## Record of Fork

`zakura-primitives` began as a fork of the `zcash_primitives` crate and has
been developed independently in this repository since. This changelog starts
at the fork point: history up to that point is documented in the repository
the code was forked from, and this crate's version lineage restarted at
`1.0.0` rather than continuing the original `0.30.0` numbering.

- Forked from: `zcash_primitives 0.30.0`, published from
  [zcash/librustzcash](https://github.com/zcash/librustzcash) at commit
  [`57b844dc`](https://github.com/zcash/librustzcash/commit/57b844dc00bf1f25254b5859b8d5faa8e5730f98).
- Imported into this repository in commit `16d18d2a43d0aecdfcf9e9d02469c16ebf20e50b`.
