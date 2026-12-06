//! The digests that the signatures of a bundle sign.

use alloc::{vec, vec::Vec};

use crate::ValuePool;

/// The digests that the signatures of a bundle sign.
///
/// In v5 and v6 transactions every signature of a bundle signs one transaction-wide
/// digest, which [`SignatureDigests::shared`] holds. In a v7 transaction ([ZIP 248]) each
/// signature signs a digest that commits to its position in the bundle, which
/// [`SignatureDigests::per_signature`] holds.
///
/// Builders and verifiers accept per-signature digests only for a bundle with exactly as
/// many actions as there are spend authorization digests. When the digests carry a
/// pool, that pool must also match the bundle. PCZT roles require every per-signature
/// digest set to carry its pool.
///
/// [ZIP 248]: https://zips.z.cash/zip-0248
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureDigests(Repr);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Repr {
    /// One digest that every signature of the bundle signs.
    Shared([u8; 32]),
    /// One digest per spend authorization signature, in action order, and one for the
    /// binding signature.
    PerSignature {
        pool: Option<ValuePool>,
        spend_auth: Vec<[u8; 32]>,
        binding: [u8; 32],
    },
}

impl SignatureDigests {
    /// Returns the digests of a bundle whose signatures all sign `sighash`, as in a v5 or
    /// v6 transaction.
    pub fn shared(sighash: [u8; 32]) -> Self {
        Self(Repr::Shared(sighash))
    }

    /// Returns the digests of a bundle whose signatures each sign their own digest.
    ///
    /// `spend_auth` holds the digest that the spend authorization signature of each
    /// action signs, in action order. `binding` is the digest the binding signature
    /// signs. Use [`Self::per_signature_for_pool`] if the digests commit to a known pool.
    pub fn per_signature(spend_auth: Vec<[u8; 32]>, binding: [u8; 32]) -> Self {
        Self(Repr::PerSignature {
            pool: None,
            spend_auth,
            binding,
        })
    }

    /// Returns per-signature digests that commit to `pool`.
    /// Supply the spend authorization digests in action order and the binding digest separately.
    pub fn per_signature_for_pool(
        pool: ValuePool,
        spend_auth: Vec<[u8; 32]>,
        binding: [u8; 32],
    ) -> Self {
        Self(Repr::PerSignature {
            pool: Some(pool),
            spend_auth,
            binding,
        })
    }

    #[cfg(feature = "wallet")]
    pub(crate) fn is_untagged_per_signature(&self) -> bool {
        matches!(self.0, Repr::PerSignature { pool: None, .. })
    }

    /// Checks the pool and action count before the bundle uses these digests.
    pub(crate) fn for_bundle(
        self,
        pool: ValuePool,
        actions: usize,
    ) -> Result<BundleDigests, DigestMismatch> {
        match self.0 {
            Repr::Shared(sighash) => Ok(BundleDigests {
                spend_auth: vec![sighash; actions],
                binding: sighash,
            }),
            Repr::PerSignature {
                pool: Some(actual), ..
            } if actual != pool => Err(DigestMismatch::Pool {
                expected: pool,
                actual,
            }),
            Repr::PerSignature {
                spend_auth,
                binding,
                ..
            } if spend_auth.len() == actions => Ok(BundleDigests {
                spend_auth,
                binding,
            }),
            Repr::PerSignature { spend_auth, .. } => Err(DigestMismatch::Count {
                expected: actions,
                actual: spend_auth.len(),
            }),
        }
    }
}

impl From<[u8; 32]> for SignatureDigests {
    /// Returns [`SignatureDigests::shared`]`(sighash)`.
    fn from(sighash: [u8; 32]) -> Self {
        Self::shared(sighash)
    }
}

/// The digests of one bundle's signatures, matched to that bundle.
pub(crate) struct BundleDigests {
    /// The digest each action's spend authorization signature signs: one per action, in
    /// action order.
    pub(crate) spend_auth: Vec<[u8; 32]>,
    /// The digest the binding signature signs.
    pub(crate) binding: [u8; 32],
}

/// The digests describe a different pool or number of actions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DigestMismatch {
    Pool {
        expected: ValuePool,
        actual: ValuePool,
    },
    Count {
        expected: usize,
        actual: usize,
    },
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::{DigestMismatch, SignatureDigests, ValuePool};

    #[test]
    fn a_shared_digest_fits_a_bundle_of_any_size() {
        let digests = SignatureDigests::shared([7; 32])
            .for_bundle(ValuePool::Orchard, 3)
            .unwrap();
        assert_eq!(digests.spend_auth, vec![[7; 32]; 3]);
        assert_eq!(digests.binding, [7; 32]);
    }

    #[test]
    fn per_signature_digests_fit_only_a_bundle_of_their_size() {
        let source = SignatureDigests::per_signature(vec![[1; 32], [2; 32]], [3; 32]);

        let digests = source.clone().for_bundle(ValuePool::Orchard, 2).unwrap();
        assert_eq!(digests.spend_auth, vec![[1; 32], [2; 32]]);
        assert_eq!(digests.binding, [3; 32]);

        for actions in [1, 3] {
            assert_eq!(
                source.clone().for_bundle(ValuePool::Orchard, actions).err(),
                Some(DigestMismatch::Count {
                    expected: actions,
                    actual: 2,
                })
            );
        }
    }

    #[test]
    fn tagged_digests_reject_the_other_pool_even_with_the_same_action_count() {
        for (actual, expected) in [
            (ValuePool::Orchard, ValuePool::Ironwood),
            (ValuePool::Ironwood, ValuePool::Orchard),
        ] {
            let digests = SignatureDigests::per_signature_for_pool(actual, vec![[1; 32]], [2; 32]);
            assert!(digests.clone().for_bundle(actual, 1).is_ok());
            assert_eq!(
                digests.for_bundle(expected, 1).err(),
                Some(DigestMismatch::Pool { expected, actual })
            );
        }
    }
}
