//! Utility functions for computing bundle commitments

use blake2b_simd::{Hash as Blake2bHash, Params, State};

use crate::{
    Action, Anchor, ValuePool,
    bundle::{
        Authorization, Authorized, Bundle, CommitmentError, TxVersion,
        opaque_payloads::OpaquePayloads,
    },
};

const ZCASH_ORCHARD_V5_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrchardHash";
const ZCASH_ORCHARD_V6_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrchardH_v6";
const ZCASH_ORCHARD_ACTIONS_COMPACT_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrcActCHash";
const ZCASH_ORCHARD_ACTIONS_MEMOS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrcActMHash";
const ZCASH_ORCHARD_ACTIONS_NONCOMPACT_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrcActNHash";
const ZCASH_ORCHARD_V5_SIGS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthOrchaHash";
const ZCASH_ORCHARD_V6_SIGS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthOrchaH_v6";
const ZCASH_IRONWOOD_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIronwd_H_v6";
const ZCASH_IRONWOOD_ACTIONS_COMPACT_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIrnActCH_v6";
const ZCASH_IRONWOOD_ACTIONS_MEMOS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIrnActMH_v6";
const ZCASH_IRONWOOD_ACTIONS_NONCOMPACT_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIrnActNH_v6";
const ZCASH_IRONWOOD_SIGS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthIrnwdH_v6";
const ZCASH_ORCHARD_V7_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdOrchardH_v7";
const ZCASH_ORCHARD_V7_SIGS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthOrchaH_v7";
const ZCASH_IRONWOOD_V7_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIronwd_Hash";
const ZCASH_IRONWOOD_V7_SIGS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxAuthIrnwdHash";
/// The personalization of `ironwood_opaque_payloads_digest`, the digest of the opaque payloads of
/// an Ironwood bundle of the v7 opaque payload variant.
const ZCASH_IRONWOOD_OPAQUE_PAYLOADS_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIrnPaylList";
/// The personalization of the digest of one opaque payload, which
/// `ironwood_opaque_payloads_digest` hashes in place of the entry itself.
const ZCASH_IRONWOOD_OPAQUE_PAYLOAD_HASH_PERSONALIZATION: &[u8; 16] = b"ZTxIdIrnPaylLeaf";

/// The field encoding of a v7 `sighashInfo` selecting sighash variant 0, which has no
/// associated data: `sizeSighashInfo = 1` followed by `sighashVariant = 0`.
///
/// ZIP 248 defines only variant 0 for the Orchard and Ironwood bundles, so every v7
/// `OrchardSignature` starts with these bytes.
pub const V7_SIGHASH_INFO_V0: [u8; 2] = [0x01, 0x00];

#[derive(Clone, Copy, Debug)]
struct BundleCommitmentPersonalizations {
    bundle: &'static [u8; 16],
    actions_compact: &'static [u8; 16],
    actions_memos: &'static [u8; 16],
    actions_noncompact: &'static [u8; 16],
    auth: &'static [u8; 16],
}

const ORCHARD_V5_PERSONALIZATIONS: BundleCommitmentPersonalizations =
    BundleCommitmentPersonalizations {
        bundle: ZCASH_ORCHARD_V5_HASH_PERSONALIZATION,
        actions_compact: ZCASH_ORCHARD_ACTIONS_COMPACT_HASH_PERSONALIZATION,
        actions_memos: ZCASH_ORCHARD_ACTIONS_MEMOS_HASH_PERSONALIZATION,
        actions_noncompact: ZCASH_ORCHARD_ACTIONS_NONCOMPACT_HASH_PERSONALIZATION,
        auth: ZCASH_ORCHARD_V5_SIGS_HASH_PERSONALIZATION,
    };

// Orchard v6 deliberately reuses the v5 action-level personalizations
// (compact/memos/noncompact); only the top-level `bundle` and `auth` strings gain `_v6`.
// Ironwood instead uses fresh `_v6` strings throughout. Either way the top-level digest is
// domain-separated by its `bundle`/`auth` personalization, so reusing the action-level ones
// cannot collide across formats.
const ORCHARD_V6_PERSONALIZATIONS: BundleCommitmentPersonalizations =
    BundleCommitmentPersonalizations {
        bundle: ZCASH_ORCHARD_V6_HASH_PERSONALIZATION,
        actions_compact: ZCASH_ORCHARD_ACTIONS_COMPACT_HASH_PERSONALIZATION,
        actions_memos: ZCASH_ORCHARD_ACTIONS_MEMOS_HASH_PERSONALIZATION,
        actions_noncompact: ZCASH_ORCHARD_ACTIONS_NONCOMPACT_HASH_PERSONALIZATION,
        auth: ZCASH_ORCHARD_V6_SIGS_HASH_PERSONALIZATION,
    };

// ZIP 248 keeps each pool's v6 action-level personalizations and changes only the
// bundle and authorizing roots, because the v7 roots commit to different data.
const ORCHARD_V7_PERSONALIZATIONS: BundleCommitmentPersonalizations =
    BundleCommitmentPersonalizations {
        bundle: ZCASH_ORCHARD_V7_HASH_PERSONALIZATION,
        auth: ZCASH_ORCHARD_V7_SIGS_HASH_PERSONALIZATION,
        ..ORCHARD_V6_PERSONALIZATIONS
    };

const IRONWOOD_V7_PERSONALIZATIONS: BundleCommitmentPersonalizations =
    BundleCommitmentPersonalizations {
        bundle: ZCASH_IRONWOOD_V7_HASH_PERSONALIZATION,
        auth: ZCASH_IRONWOOD_V7_SIGS_HASH_PERSONALIZATION,
        ..IRONWOOD_V6_PERSONALIZATIONS
    };

const IRONWOOD_V6_PERSONALIZATIONS: BundleCommitmentPersonalizations =
    BundleCommitmentPersonalizations {
        bundle: ZCASH_IRONWOOD_HASH_PERSONALIZATION,
        actions_compact: ZCASH_IRONWOOD_ACTIONS_COMPACT_HASH_PERSONALIZATION,
        actions_memos: ZCASH_IRONWOOD_ACTIONS_MEMOS_HASH_PERSONALIZATION,
        actions_noncompact: ZCASH_IRONWOOD_ACTIONS_NONCOMPACT_HASH_PERSONALIZATION,
        auth: ZCASH_IRONWOOD_SIGS_HASH_PERSONALIZATION,
    };

/// The hash format used to compute a bundle's transaction-ID and authorizing digests,
/// selected from the bundle's pool and the version of the transaction it is encoded in.
/// Orchard bundles use the v5, v6, or v7 format according to the transaction; Ironwood
/// bundles exist only in v6 and v7 transactions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BundleCommitmentFormat {
    OrchardV5,
    OrchardV6,
    IronwoodV6,
    OrchardV7,
    IronwoodV7,
}

impl ValuePool {
    pub(crate) fn commitment_format(
        self,
        tx_version: TxVersion,
    ) -> Result<BundleCommitmentFormat, CommitmentError> {
        match (self, tx_version) {
            (ValuePool::Orchard, TxVersion::V5) => Ok(BundleCommitmentFormat::OrchardV5),
            (ValuePool::Orchard, TxVersion::V6) => Ok(BundleCommitmentFormat::OrchardV6),
            (ValuePool::Ironwood, TxVersion::V5) => Err(CommitmentError::InvalidTransactionVersion),
            (ValuePool::Ironwood, TxVersion::V6) => Ok(BundleCommitmentFormat::IronwoodV6),
            (ValuePool::Orchard, TxVersion::V7) => Ok(BundleCommitmentFormat::OrchardV7),
            (ValuePool::Ironwood, TxVersion::V7) => Ok(BundleCommitmentFormat::IronwoodV7),
        }
    }
}

impl BundleCommitmentFormat {
    fn personalizations(self) -> BundleCommitmentPersonalizations {
        match self {
            BundleCommitmentFormat::OrchardV5 => ORCHARD_V5_PERSONALIZATIONS,
            BundleCommitmentFormat::OrchardV6 => ORCHARD_V6_PERSONALIZATIONS,
            BundleCommitmentFormat::IronwoodV6 => IRONWOOD_V6_PERSONALIZATIONS,
            BundleCommitmentFormat::OrchardV7 => ORCHARD_V7_PERSONALIZATIONS,
            BundleCommitmentFormat::IronwoodV7 => IRONWOOD_V7_PERSONALIZATIONS,
        }
    }

    fn is_v7(self) -> bool {
        matches!(
            self,
            BundleCommitmentFormat::OrchardV7 | BundleCommitmentFormat::IronwoodV7
        )
    }

    pub(crate) fn includes_anchor_in_txid_digest(self) -> bool {
        matches!(self, BundleCommitmentFormat::OrchardV5)
    }

    /// v7 commits to the value balance through the value pool delta map instead.
    fn includes_value_balance_in_txid_digest(self) -> bool {
        !self.is_v7()
    }
}

fn hasher(personal: &[u8; 16]) -> State {
    Params::new().hash_length(32).personal(personal).to_state()
}

/// Write disjoint parts of each bundle action as 3 separate hashes
/// as defined in [ZIP-244: Transaction Identifier Non-Malleability][zip244]:
/// * \[(nullifier, cmx, ephemeral_key, enc_ciphertext\[..52\])*\] personalized
///   with the format's compact-action personalization string
/// * \[enc_ciphertext\[52..564\]*\] (memo ciphertexts) personalized
///   with the format's action-memos personalization string
/// * \[(cv, rk, enc_ciphertext\[564..\], out_ciphertext)*\] personalized
///   with the format's non-compact-action personalization string
///
/// Then, hash these together along with (flags, value_balance_orchard, and — for the v5
/// transaction format only — anchor_orchard), personalized with the format's bundle
/// personalization string. In the v6 format the anchor is included by
/// `hash_bundle_auth_data` instead. The v7 format ([ZIP 248] T.3.3 and T.3.4) commits to
/// the flags and, for Ironwood variant 2, the payload digest. The value pool delta
/// map commits to the balance. The anchor is authorizing data.
///
/// [ZIP 248]: https://zips.z.cash/zip-0248
///
/// Returns [`CommitmentError::InvalidTransactionVersion`] if `tx_version` is not valid for the
/// bundle's [`BundleVersion`].
///
/// [zip244]: https://zips.z.cash/zip-0244
/// [`BundleVersion`]: crate::bundle::BundleVersion
pub(crate) fn hash_bundle_txid_data<A: Authorization, V: Copy + Into<i64>>(
    bundle: &Bundle<A, V>,
    tx_version: TxVersion,
) -> Result<Blake2bHash, CommitmentError> {
    let format = bundle
        .bundle_version()
        .value_pool()
        .commitment_format(tx_version)?;
    if let Some(opaque_payloads) = bundle.opaque_payloads() {
        // Only the v7 Ironwood format has an opaque payload variant; constructing the bundle
        // already ruled out the Orchard pool.
        if format != BundleCommitmentFormat::IronwoodV7 {
            return Err(CommitmentError::InvalidTransactionVersion);
        }
        return Ok(hash_v7_ironwood_effects_with_opaque_payloads(
            bundle.actions(),
            bundle.flag_byte(),
            opaque_payloads,
        ));
    }
    let mut h = hash_actions_and_flags(
        format.personalizations(),
        bundle.actions(),
        bundle.flag_byte(),
    );
    if format.includes_value_balance_in_txid_digest() {
        h.update(&(*bundle.value_balance()).into().to_le_bytes());
    }
    if format.includes_anchor_in_txid_digest() {
        h.update(&bundle.anchor().to_bytes());
    }
    Ok(h.finalize())
}

/// [ZIP 248] T.3.3 `orchard_effects_digest` or T.3.4 `ironwood_effects_digest`: the
/// effects digest of a v7 bundle of `value_pool`, from its Actions and its encoded
/// `flagsOrchard` byte.
///
/// This is the digest that [`Bundle::commitment`] computes for a v7 bundle, and it
/// needs neither the bundle's authorization nor its [`BundleVersion`]: it hashes
/// `flag_byte` as given, whether or not that version permits it.
///
/// [ZIP 248]: https://zips.z.cash/zip-0248
/// [`BundleVersion`]: crate::bundle::BundleVersion
pub fn hash_v7_bundle_effects<'a, S: 'a>(
    value_pool: ValuePool,
    actions: impl IntoIterator<Item = &'a Action<S>>,
    flag_byte: u8,
) -> Blake2bHash {
    hash_actions_and_flags(v7_format(value_pool).personalizations(), actions, flag_byte).finalize()
}

/// The effects digest of a v7 Ironwood bundle of the opaque payload variant, from its
/// Actions, its encoded `flagsOrchard` byte, and its opaque payloads.
///
/// The caller must supply at least one Action and exactly one payload per Action,
/// in Action order, even when the payload length is zero. This function does
/// not check that the counts match.
///
/// Variant 2 hashes the 129-byte T.3.4 preimage with `ZTxIdIrnV2Effect`.
/// The three action digests and flag byte are followed by
/// `ironwood_opaque_payloads_digest`, computed as follows.
///
/// ```text
/// payload_hash[i] = BLAKE2b-256("ZTxIdIrnPaylLeaf", vOpaquePayloads[i])
/// ironwood_opaque_payloads_digest = BLAKE2b-256("ZTxIdIrnPaylList",
///     compactSize(opaquePayloadLen) || payload_hash[0] || ... || payload_hash[nActions - 1])
/// ```
///
/// It is the digest that [`Bundle::commitment`] computes for a v7 bundle with
/// [`Bundle::opaque_payloads`] data, and like [`hash_v7_bundle_effects`] it hashes `flag_byte`
/// as given.
pub fn hash_v7_ironwood_effects_with_opaque_payloads<'a, S: 'a>(
    actions: impl IntoIterator<Item = &'a Action<S>>,
    flag_byte: u8,
    opaque_payloads: &OpaquePayloads,
) -> Blake2bHash {
    // Variant 2 keeps the three Action hashes of variant 0 and changes only the root.
    let personalizations = BundleCommitmentPersonalizations {
        bundle: b"ZTxIdIrnV2Effect",
        ..IRONWOOD_V7_PERSONALIZATIONS
    };
    let mut h = hash_actions_and_flags(personalizations, actions, flag_byte);
    h.update(hash_ironwood_opaque_payloads(opaque_payloads).as_bytes());
    h.finalize()
}

/// `ironwood_opaque_payloads_digest`: the digest of the length of every entry, then the digest
/// of each entry in action order.
fn hash_ironwood_opaque_payloads(opaque_payloads: &OpaquePayloads) -> Blake2bHash {
    let mut h = hasher(ZCASH_IRONWOOD_OPAQUE_PAYLOADS_HASH_PERSONALIZATION);
    opaque_payloads
        .payload_len()
        .write(HashWriter(&mut h))
        .expect("writing to a hash state cannot fail");
    // Even when the wire holds only a zero length, hash one empty payload per Action.
    for entry in opaque_payloads.payloads() {
        h.update(hash_ironwood_opaque_payload(entry).as_bytes());
    }
    h.finalize()
}

/// `payload_hash`: the digest of one opaque payload.
pub(crate) fn hash_ironwood_opaque_payload(entry: &[u8]) -> Blake2bHash {
    hasher(ZCASH_IRONWOOD_OPAQUE_PAYLOAD_HASH_PERSONALIZATION)
        .update(entry)
        .finalize()
}

/// Feeds what is written to it to a BLAKE2b state.
struct HashWriter<'a>(&'a mut State);

impl corez::io::Write for HashWriter<'_> {
    fn write(&mut self, buf: &[u8]) -> corez::io::Result<usize> {
        self.0.update(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> corez::io::Result<()> {
        Ok(())
    }
}

fn v7_format(value_pool: ValuePool) -> BundleCommitmentFormat {
    value_pool
        .commitment_format(TxVersion::V7)
        .expect("both value pools have a v7 commitment format")
}

/// Hashes the Actions and flags of a bundle, the part of its effects digest that every
/// format shares.
fn hash_actions_and_flags<'a, S: 'a>(
    personalizations: BundleCommitmentPersonalizations,
    actions: impl IntoIterator<Item = &'a Action<S>>,
    flag_byte: u8,
) -> State {
    let mut h = hasher(personalizations.bundle);
    let mut ch = hasher(personalizations.actions_compact);
    let mut mh = hasher(personalizations.actions_memos);
    let mut nh = hasher(personalizations.actions_noncompact);

    for action in actions {
        ch.update(&action.nullifier().to_bytes());
        ch.update(&action.cmx().to_bytes());
        ch.update(&action.encrypted_note().epk_bytes);
        ch.update(&action.encrypted_note().enc_ciphertext[..52]);

        mh.update(&action.encrypted_note().enc_ciphertext[52..564]);

        nh.update(&action.cv_net().to_bytes());
        nh.update(&<[u8; 32]>::from(action.rk()));
        nh.update(&action.encrypted_note().enc_ciphertext[564..]);
        nh.update(&action.encrypted_note().out_ciphertext);
    }

    h.update(ch.finalize().as_bytes());
    h.update(mh.finalize().as_bytes());
    h.update(nh.finalize().as_bytes());
    h.update(&[flag_byte]);
    h
}

/// Construct the commitment for the absent bundle as defined in
/// [ZIP-244: Transaction Identifier Non-Malleability][zip244]
///
/// Returns [`CommitmentError::InvalidTransactionVersion`] for a v7 transaction, which
/// omits an absent bundle from its digests instead of committing to it.
///
/// [zip244]: https://zips.z.cash/zip-0244
pub fn hash_bundle_txid_empty(
    value_pool: ValuePool,
    tx_version: TxVersion,
) -> Result<Blake2bHash, CommitmentError> {
    Ok(hasher(
        empty_bundle_format(value_pool, tx_version)?
            .personalizations()
            .bundle,
    )
    .finalize())
}

/// The commitment format of an absent bundle, which only transactions before v7 have.
fn empty_bundle_format(
    value_pool: ValuePool,
    tx_version: TxVersion,
) -> Result<BundleCommitmentFormat, CommitmentError> {
    match value_pool.commitment_format(tx_version)? {
        BundleCommitmentFormat::OrchardV7 | BundleCommitmentFormat::IronwoodV7 => {
            Err(CommitmentError::InvalidTransactionVersion)
        }
        format => Ok(format),
    }
}

/// Construct the commitment to the authorizing data of an
/// authorized bundle as defined in [ZIP-244: Transaction
/// Identifier Non-Malleability][zip244]
///
/// [zip244]: https://zips.z.cash/zip-0244
pub(crate) fn hash_bundle_auth_data<V>(
    bundle: &Bundle<Authorized, V>,
    tx_version: TxVersion,
) -> Result<Blake2bHash, CommitmentError> {
    let format = bundle
        .bundle_version()
        .value_pool()
        .commitment_format(tx_version)?;
    if format.is_v7() {
        let v0 = |signature: [u8; 64]| V7SignatureField {
            sighash_info: &V7_SIGHASH_INFO_V0,
            signature,
        };
        return Ok(hash_v7_auth(
            format,
            bundle.anchor(),
            bundle.authorization().proof().as_ref(),
            bundle
                .actions()
                .iter()
                .map(|action| v0(action.authorization().into())),
            v0(bundle.authorization().binding_signature().into()),
        ));
    }
    let mut h = hasher(format.personalizations().auth);
    h.update(bundle.authorization().proof().as_ref());
    for action in bundle.actions().iter() {
        h.update(&<[u8; 64]>::from(action.authorization()));
    }
    h.update(&<[u8; 64]>::from(
        bundle.authorization().binding_signature(),
    ));
    if !matches!(format, BundleCommitmentFormat::OrchardV5) {
        // v6 commits to the anchor after the signatures.
        h.update(&bundle.anchor().to_bytes());
    }
    Ok(h.finalize())
}

/// A v7 `OrchardSignature` field, as the authorizing digest hashes it.
#[derive(Clone, Copy, Debug)]
pub struct V7SignatureField<'a> {
    /// The field encoding of the signature's `sighashInfo`: `sizeSighashInfo`, then
    /// `sighashInfo`. It is [`V7_SIGHASH_INFO_V0`] for sighash variant 0.
    pub sighash_info: &'a [u8],
    /// The encoded signature.
    pub signature: [u8; 64],
}

/// [ZIP 248] A.1.3 `orchard_auth_digest` or A.1.4 `ironwood_auth_digest`: the
/// authorizing digest of a v7 bundle of `value_pool`, from the fields of its authorizing
/// data.
///
/// This is the digest that [`Bundle::authorizing_commitment`] computes for a v7 bundle,
/// whose signatures all use sighash variant 0. It hashes each `sighashInfo` as given, so
/// it also commits to signatures of other variants, and it does not check the proof
/// length.
///
/// [ZIP 248]: https://zips.z.cash/zip-0248
pub fn hash_v7_bundle_auth<'a>(
    value_pool: ValuePool,
    anchor: &Anchor,
    proof: &[u8],
    spend_auth_sigs: impl IntoIterator<Item = V7SignatureField<'a>>,
    binding_sig: V7SignatureField<'a>,
) -> Blake2bHash {
    hash_v7_auth(
        v7_format(value_pool),
        anchor,
        proof,
        spend_auth_sigs,
        binding_sig,
    )
}

/// ZIP 248 A.1.3: the anchor first, then the proof bytes without their length prefix (as
/// in ZIP 244), then each signature in its `OrchardSignature` field encoding, which
/// includes `sighashInfo`.
fn hash_v7_auth<'a>(
    format: BundleCommitmentFormat,
    anchor: &Anchor,
    proof: &[u8],
    spend_auth_sigs: impl IntoIterator<Item = V7SignatureField<'a>>,
    binding_sig: V7SignatureField<'a>,
) -> Blake2bHash {
    let mut h = hasher(format.personalizations().auth);
    h.update(&anchor.to_bytes());
    h.update(proof);
    for field in spend_auth_sigs.into_iter().chain([binding_sig]) {
        h.update(field.sighash_info);
        h.update(&field.signature);
    }
    h.finalize()
}

/// Construct the commitment for an absent bundle as defined in
/// [ZIP-244: Transaction Identifier Non-Malleability][zip244]
///
/// Returns [`CommitmentError::InvalidTransactionVersion`] for a v7 transaction, which
/// omits an absent bundle from its digests instead of committing to it.
///
/// [zip244]: https://zips.z.cash/zip-0244
pub fn hash_bundle_auth_empty(
    value_pool: ValuePool,
    tx_version: TxVersion,
) -> Result<Blake2bHash, CommitmentError> {
    Ok(hasher(
        empty_bundle_format(value_pool, tx_version)?
            .personalizations()
            .auth,
    )
    .finalize())
}

#[cfg(test)]
mod tests {
    use alloc::{vec, vec::Vec};

    use nonempty::{NonEmpty, nonempty};

    use super::{hash_ironwood_opaque_payload, hash_ironwood_opaque_payloads};
    use crate::bundle::opaque_payloads::{OpaquePayload, OpaquePayloads};

    /// Length of each payload in the third known answer.
    const LONG_PAYLOAD_LEN: usize = 1088;
    /// The byte that fills the first entry of the third known answer.
    const FIRST_FILL: u8 = 0x01;
    /// The byte that fills the second entry of the third known answer.
    const SECOND_FILL: u8 = 0x02;

    fn opaque_payloads(entries: Vec<Vec<u8>>) -> OpaquePayloads {
        OpaquePayloads::from_payloads(
            NonEmpty::from_vec(
                entries
                    .into_iter()
                    .map(|bytes| OpaquePayload::from_bytes(bytes).unwrap())
                    .collect(),
            )
            .unwrap(),
        )
        .unwrap()
    }

    fn hex_of(hash: blake2b_simd::Hash) -> alloc::string::String {
        hex::encode(hash.as_bytes())
    }

    /// The entry and opaque payload digests reproduce answers computed independently of this
    /// implementation.
    #[test]
    fn opaque_payloads_digests_match_known_answers() {
        assert_eq!(
            hex_of(hash_ironwood_opaque_payloads(&opaque_payloads(vec![
                vec![]
            ]))),
            "3332c73ec9a9a670f3790d5d0339362df480cdebc1edae64c3c7e769131f1866"
        );
        assert_eq!(
            hex_of(hash_ironwood_opaque_payloads(&opaque_payloads(vec![
                vec![],
                vec![]
            ]))),
            "81fce9976a3f733d0afe234659e924feb918443ef2f3147566144dfe7a95fd98"
        );
        let one = opaque_payloads(vec![vec![0xab]]);
        assert_eq!(
            hex_of(hash_ironwood_opaque_payload(one.payload(0).unwrap())),
            "3e3aeb819e5e96c1140f1490d52aa82e04bb388ec2158af3dfe540d8c5de944e"
        );
        assert_eq!(
            hex_of(hash_ironwood_opaque_payloads(&one)),
            "6e62d9b371e04dc4a195df6ada5712ed3264459e39dea9b0522f6b1fd57bd9ae"
        );

        let two_short = opaque_payloads(vec![vec![0x00, 0x01, 0x02], vec![0x03, 0x04, 0x05]]);
        assert_eq!(
            hex_of(hash_ironwood_opaque_payloads(&two_short)),
            "ef007728c251d63cf3e1592afaecf6f652879d9cec4df154a06c208fbd1cb90c"
        );

        let two_long = opaque_payloads(vec![
            vec![FIRST_FILL; LONG_PAYLOAD_LEN],
            vec![SECOND_FILL; LONG_PAYLOAD_LEN],
        ]);
        assert_eq!(
            hex_of(hash_ironwood_opaque_payloads(&two_long)),
            "452a7c7621d1e8e19a164875e51b07cd5105b9d586dd402e8b4e785884a22bb5"
        );
    }

    /// The opaque payloads digest commits to the order of the entries and to their length, so
    /// the same bytes split into entries another way have another digest.
    #[test]
    fn opaque_payloads_digest_commits_to_order_and_length() {
        let forward = opaque_payloads(vec![vec![0x00, 0x01], vec![0x02, 0x03]]);
        let backward = opaque_payloads(vec![vec![0x02, 0x03], vec![0x00, 0x01]]);
        let joined = OpaquePayloads::from_payloads(nonempty![
            OpaquePayload::from_bytes(vec![0x00, 0x01, 0x02, 0x03]).unwrap()
        ])
        .unwrap();
        let forward_digest = hash_ironwood_opaque_payloads(&forward);
        assert_ne!(forward_digest, hash_ironwood_opaque_payloads(&backward));
        assert_ne!(forward_digest, hash_ironwood_opaque_payloads(&joined));
    }
}
