//! The digests that the signatures of a bundle sign.

use alloc::vec;
use alloc::vec::Vec;

use crate::ValuePool;

/// The per-signature digests for one Orchard or Ironwood bundle in a v7 transaction.
///
/// Supply one digest per action and one for the binding signature.
/// Shared pre-v7 digests cannot be passed through the v7 signing or verification API.
///
/// ```compile_fail
/// use orchard::bundle::SignatureDigests;
/// let _: SignatureDigests = [0u8; 32].into();
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureDigests {
    pool: ValuePool,
    spend_auth: Vec<[u8; 32]>,
    binding: [u8; 32],
}

impl SignatureDigests {
    /// Returns the v7 signature digests in action order, with the binding digest separate.
    /// `pool` identifies the Orchard or Ironwood pool committed to by the digests.
    pub fn per_signature(pool: ValuePool, spend_auth: Vec<[u8; 32]>, binding: [u8; 32]) -> Self {
        Self {
            pool,
            spend_auth,
            binding,
        }
    }

    /// Checks the digests against the bundle before any signatures are made or queued.
    pub(crate) fn for_bundle(
        self,
        pool: ValuePool,
        actions: usize,
    ) -> Result<BundleDigests, DigestMismatch> {
        if self.pool != pool {
            return Err(DigestMismatch::Pool {
                expected: pool,
                actual: self.pool,
            });
        }
        if self.spend_auth.len() != actions {
            return Err(DigestMismatch::Count {
                expected: actions,
                actual: self.spend_auth.len(),
            });
        }
        Ok(BundleDigests {
            spend_auth: self.spend_auth,
            binding: self.binding,
        })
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

impl BundleDigests {
    pub(crate) fn shared(sighash: [u8; 32], actions: usize) -> Self {
        Self {
            spend_auth: vec![sighash; actions],
            binding: sighash,
        }
    }
}

/// The v7 digests do not describe the given bundle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DigestMismatch {
    /// The digests commit to a different value pool.
    Pool {
        expected: ValuePool,
        actual: ValuePool,
    },
    /// The number of spend authorization digests differs from the action count.
    Count { expected: usize, actual: usize },
}
