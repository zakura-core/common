use blake2b_simd::Hash as Blake2bHash;

use ::transparent::sighash::TransparentAuthorizingContext;

use crate::transaction::{
    Authorization, TransactionData, TxDigests, sighash::SignableInput,
    sighash_v5::transparent_sig_digest, txid::to_hash_v6,
};

#[cfg(all(test, feature = "std"))]
std::thread_local! {
    pub(super) static SHIELDED_DIGESTS_COMPUTED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// Computes the signature digest of a v6 transaction.
///
/// [`signature_hash`](super::sighash::signature_hash) is the public entry point; it
/// rejects the signers of other transaction versions before calling this.
pub(crate) fn v6_signature_hash<
    TA: TransparentAuthorizingContext,
    A: Authorization<TransparentAuth = TA>,
>(
    tx: &TransactionData<A>,
    signable_input: &SignableInput<'_>,
    txid_parts: &TxDigests<Blake2bHash>,
) -> Blake2bHash {
    #[cfg(all(test, feature = "std"))]
    if matches!(signable_input, SignableInput::Shielded) {
        SHIELDED_DIGESTS_COMPUTED.set(SHIELDED_DIGESTS_COMPUTED.get() + 1);
    }

    v6_signature_hash_with_context(tx, signable_input, txid_parts, |bundle| {
        &bundle.authorization
    })
}

/// Computes the same digest when verifying a decoded transaction against supplied UTXOs.
pub(super) fn v6_signature_hash_with_context<
    'a,
    A: Authorization,
    C: TransparentAuthorizingContext + 'a,
>(
    tx: &'a TransactionData<A>,
    signable_input: &SignableInput<'_>,
    txid_parts: &TxDigests<Blake2bHash>,
    spent: impl FnOnce(&'a ::transparent::bundle::Bundle<A::TransparentAuth>) -> &'a C,
) -> Blake2bHash {
    // The caller must provide the transparent digests if and only if the
    // transaction has a transparent component.
    assert_eq!(
        tx.transparent_bundle.is_some(),
        txid_parts.transparent_digests.is_some()
    );

    to_hash_v6(
        tx.consensus_branch_id,
        txid_parts.header_digest,
        transparent_sig_digest(
            tx.transparent_bundle
                .as_ref()
                .zip(txid_parts.transparent_digests.as_ref())
                .map(|(bundle, digests)| (bundle, digests, spent(bundle))),
            signable_input,
        ),
        txid_parts.sapling_digest,
        txid_parts.orchard_digest,
        txid_parts.ironwood_digest,
    )
}
