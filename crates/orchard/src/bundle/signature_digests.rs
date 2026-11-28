//! The digests that the signatures of a bundle sign.

use alloc::{vec, vec::Vec};

/// The digests that the signatures of a bundle sign.
///
/// In v5 and v6 transactions every signature of a bundle signs one transaction-wide
/// digest: a `[u8; 32]` converts into that. In a v7 transaction ([ZIP 248]) each
/// signature signs a digest that commits to its position in the bundle, which
/// [`SignatureDigests::per_signature`] holds.
///
/// Builders and verifiers accept per-signature digests only for a bundle with exactly as
/// many actions as there are spend authorization digests, so the digests of another
/// bundle are rejected unless it has the same number of actions.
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
        spend_auth: Vec<[u8; 32]>,
        binding: [u8; 32],
    },
}

impl SignatureDigests {
    /// Returns the digests of a bundle whose signatures each sign their own digest.
    ///
    /// `spend_auth` holds the digest that the spend authorization signature of each
    /// action signs, in action order. `binding` is the digest the binding signature
    /// signs.
    pub fn per_signature(spend_auth: Vec<[u8; 32]>, binding: [u8; 32]) -> Self {
        Self(Repr::PerSignature {
            spend_auth,
            binding,
        })
    }

    /// Matches these digests to a bundle with `actions` actions.
    ///
    /// This is the one place that pairs digests with a bundle. One shared digest fits a
    /// bundle of any size. Per-signature digests fit only a bundle with exactly as many
    /// actions as there are spend authorization digests.
    pub(crate) fn for_bundle(self, actions: usize) -> Result<BundleDigests, DigestCountMismatch> {
        match self.0 {
            Repr::Shared(sighash) => Ok(BundleDigests {
                spend_auth: vec![sighash; actions],
                binding: sighash,
            }),
            Repr::PerSignature {
                spend_auth,
                binding,
            } if spend_auth.len() == actions => Ok(BundleDigests {
                spend_auth,
                binding,
            }),
            Repr::PerSignature { spend_auth, .. } => Err(DigestCountMismatch {
                expected: actions,
                actual: spend_auth.len(),
            }),
        }
    }
}

impl From<[u8; 32]> for SignatureDigests {
    /// Returns the digests of a bundle whose signatures all sign `sighash`.
    fn from(sighash: [u8; 32]) -> Self {
        Self(Repr::Shared(sighash))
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

/// Per-signature digests that describe a bundle with another number of actions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DigestCountMismatch {
    /// The number of actions in the bundle.
    pub(crate) expected: usize,
    /// The number of spend authorization digests supplied.
    pub(crate) actual: usize,
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::{DigestCountMismatch, SignatureDigests};

    #[test]
    fn a_shared_digest_fits_a_bundle_of_any_size() {
        let digests = SignatureDigests::from([7; 32]).for_bundle(3).unwrap();
        assert_eq!(digests.spend_auth, vec![[7; 32]; 3]);
        assert_eq!(digests.binding, [7; 32]);
    }

    #[test]
    fn per_signature_digests_fit_only_a_bundle_of_their_size() {
        let source = SignatureDigests::per_signature(vec![[1; 32], [2; 32]], [3; 32]);

        let digests = source.clone().for_bundle(2).unwrap();
        assert_eq!(digests.spend_auth, vec![[1; 32], [2; 32]]);
        assert_eq!(digests.binding, [3; 32]);

        for actions in [1, 3] {
            assert_eq!(
                source.clone().for_bundle(actions).err(),
                Some(DigestCountMismatch {
                    expected: actions,
                    actual: 2,
                })
            );
        }
    }
}
