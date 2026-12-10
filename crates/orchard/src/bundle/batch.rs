#[allow(unused_imports)]
use crate::backend::prelude::*;
use alloc::vec::Vec;
use core::fmt;

use rand::{CryptoRng, Rng};
use tracing::debug;

use super::{Authorized, Bundle, DigestMismatch, SignatureDigests};
use crate::{
    Proof, ValuePool,
    backend::pallas,
    circuit::{Instance, VerifyingKey},
    primitives::redpallas::{self, Binding, SpendAuth},
    value::{ValueCommitment, ValueSum},
};

/// Batches of fewer bundles than this are prepared on the calling thread, where
/// the work is too small to pay for distributing it across the pool.
#[cfg(feature = "multicore")]
const MIN_PARALLEL_BUNDLES: usize = 4;

/// An authorized bundle queued for batch validation.
///
/// [`BatchValidator::add_bundle`] records only what validation consumes. The
/// point arithmetic (binding validating keys, affine instance points) and the
/// signature challenges are deferred to [`BatchValidator::validate`], which runs
/// them across the thread pool and normalizes every bundle's points to affine
/// form with one shared inversion.
#[derive(Debug)]
struct QueuedBundle {
    /// One circuit instance per Action, in Action order.
    instances: Vec<Instance>,
    /// One spend authorization signature per Action, in Action order.
    spend_auth_signatures: Vec<redpallas::Signature<SpendAuth>>,
    binding_signature: redpallas::Signature<Binding>,
    value_balance: i64,
    /// The digest each spend authorization signature signs, in Action order.
    spend_auth_sighashes: Vec<[u8; 32]>,
    binding_sighash: [u8; 32],
    proof: Proof,
}

impl QueuedBundle {
    /// The binding validating key's point; equal to the point of
    /// [`Bundle::binding_validating_key`].
    fn binding_validating_key_point(&self) -> pallas::Point {
        // https://p.z.cash/TCR:bad-txns-orchard-binding-signature-invalid?partial
        (self
            .instances
            .iter()
            .map(Instance::cv_net)
            .sum::<ValueCommitment>()
            - ValueCommitment::derive_public(ValueSum::from_raw(self.value_balance)))
        .point()
    }

    /// The number of points this bundle contributes to the shared normalization:
    /// its binding validating key, each Action's `cv_net`, and, for Halo 2
    /// instances, each Action's `rk` (Sensei already holds `rk` in affine form).
    fn normalized_points(&self) -> usize {
        #[cfg(feature = "backend-halo2")]
        {
            1 + 2 * self.instances.len()
        }
        #[cfg(feature = "backend-sensei")]
        {
            1 + self.instances.len()
        }
    }
}

/// Maps `f` over `items`, across the thread pool when the batch is large enough.
fn map_bundles<T: Send, U: Send>(items: Vec<T>, f: impl Fn(T) -> U + Send + Sync) -> Vec<U> {
    #[cfg(feature = "multicore")]
    if items.len() >= MIN_PARALLEL_BUNDLES {
        use maybe_rayon::prelude::*;
        return items.into_par_iter().map(f).collect();
    }
    items.into_iter().map(f).collect()
}

/// Normalizes `points` to affine form, splitting them into one contiguous chunk
/// (and one inversion) per worker.
fn normalize(points: &[pallas::Point], bundles: usize) -> Vec<pallas::Affine> {
    let mut affine = alloc::vec![pallas::Affine::default(); points.len()];
    #[cfg(feature = "multicore")]
    if bundles >= MIN_PARALLEL_BUNDLES {
        use maybe_rayon::prelude::*;
        let chunk = points
            .len()
            .div_ceil(maybe_rayon::current_num_threads())
            .max(1);
        points
            .par_chunks(chunk)
            .zip(affine.par_chunks_mut(chunk))
            .for_each(|(points, affine)| pallas::Point::batch_normalize(points, affine));
        return affine;
    }
    let _ = bundles;
    pallas::Point::batch_normalize(points, &mut affine);
    affine
}

/// Error returned by [`BatchValidator::add_bundle`] when it cannot add a bundle to the
/// batch.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum BatchError {
    /// The bundle disables cross-address transfers, but the validator's verifying key's
    /// circuit version does not constrain the cross-address restriction (see
    /// [`OrchardCircuitVersion::supports_cross_address_restriction`]).
    ///
    /// [`OrchardCircuitVersion::supports_cross_address_restriction`]: crate::circuit::OrchardCircuitVersion::supports_cross_address_restriction
    RestrictionUnsupportedByKey,
    /// The per-signature digests describe a bundle with another number of actions, as
    /// when they belong to another bundle.
    SignatureDigestCount {
        /// The number of actions in the bundle.
        expected: usize,
        /// The number of spend authorization digests supplied.
        actual: usize,
    },
    /// The per-signature digests commit to a different value pool.
    SignatureDigestPool {
        /// The bundle's value pool.
        expected: ValuePool,
        /// The pool committed to by the digests.
        actual: ValuePool,
    },
}

impl fmt::Display for BatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BatchError::SignatureDigestPool { expected, actual } => write!(
                f,
                "the bundle is in {expected:?}, but the signature digests are for {actual:?}"
            ),
            BatchError::SignatureDigestCount { expected, actual } => write!(
                f,
                "the bundle has {expected} actions, but {actual} spend authorization digests \
                 were supplied"
            ),
            BatchError::RestrictionUnsupportedByKey => write!(
                f,
                "bundle disables cross-address transfers, but the verifying key's circuit \
                 version does not constrain the cross-address restriction",
            ),
        }
    }
}

impl core::error::Error for BatchError {}

/// Batch validation context for Orchard.
///
/// This batch-validates proofs and RedPallas signatures. The verifying key is bound at
/// construction: every bundle added to the batch is validated against it, and
/// [`Self::add_bundle`] rejects up front any bundle whose flags the key's circuit version
/// cannot enforce.
#[derive(Debug)]
pub struct BatchValidator<'a> {
    bundles: Vec<QueuedBundle>,
    /// The verifying key every queued bundle is validated against, and which
    /// [`Self::validate`] finalizes the proof batch with.
    vk: &'a VerifyingKey,
}

/// Batches of at most this many bundles per worker verify their RedPallas
/// signatures on the pool alongside the proofs. On Zen 4 this keeps the gains
/// up to 16 bundles at 4 workers (-2.5%) and 32 at 8, while overlapping larger
/// batches measured +2% (2 workers, 128-512 bundles; 8 workers, 512).
#[cfg(all(feature = "backend-halo2", feature = "multicore"))]
const OVERLAP_BUNDLES_PER_WORKER: usize = 4;

/// Verifies `signatures` as a pool task while this thread runs
/// `verify_proofs`.
#[cfg(feature = "backend-halo2")]
fn verify_overlapped(
    signatures: &[redpallas::BatchItem],
    rng: &mut impl rand::CryptoRng,
    verify_proofs: impl FnOnce() -> bool,
) -> (Result<(), redpallas::Error>, bool) {
    #[cfg(feature = "multicore")]
    {
        use rand::SeedableRng;
        let mut signature_rng = rand::rngs::StdRng::from_rng(rng);
        let mut signatures_valid = Ok(());
        let proofs_valid = maybe_rayon::in_place_scope(|scope| {
            scope.spawn(|_| {
                signatures_valid = redpallas::verify_batch(signatures, &mut signature_rng)
            });
            verify_proofs()
        });
        (signatures_valid, proofs_valid)
    }
    #[cfg(not(feature = "multicore"))]
    {
        let signatures_valid = redpallas::verify_batch(signatures, rng);
        (
            signatures_valid,
            signatures_valid.is_ok() && verify_proofs(),
        )
    }
}

impl<'a> BatchValidator<'a> {
    /// Constructs a new batch validation context that validates against `vk`.
    pub fn new(vk: &'a VerifyingKey) -> Self {
        BatchValidator {
            bundles: Vec::new(),
            vk,
        }
    }

    /// Adds the proof and RedPallas signatures from the given bundle to the validator.
    ///
    /// `sighashes` supplies the digest each signature signs: a `[u8; 32]` for a bundle
    /// of a v5 or v6 transaction, whose signatures share one digest, or
    /// [`SignatureDigests::per_signature`] for a bundle of a v7 transaction.
    ///
    /// Returns [`BatchError::SignatureDigestPool`] for digests tagged with a different pool.
    /// Returns [`BatchError::SignatureDigestCount`] if per-signature digests describe a
    /// bundle with another number of actions; in that case the bundle is not added to the
    /// batch.
    ///
    /// Returns [`BatchError::RestrictionUnsupportedByKey`] if the bundle disables cross-address
    /// transfers but the validator's verifying key's circuit version does not support the
    /// cross-address restriction; in that case the bundle is not added to the batch.
    pub fn add_bundle<V: Copy + Into<i64>>(
        &mut self,
        bundle: &Bundle<Authorized, V>,
        sighashes: impl Into<SignatureDigests>,
    ) -> Result<(), BatchError> {
        if !bundle.flags().cross_address_enabled() && !self.vk.supports_cross_address_restriction()
        {
            return Err(BatchError::RestrictionUnsupportedByKey);
        }

        let digests = sighashes
            .into()
            .for_bundle(bundle.bundle_version().value_pool(), bundle.actions().len())
            .map_err(|e| match e {
                DigestMismatch::Count { expected, actual } => {
                    BatchError::SignatureDigestCount { expected, actual }
                }
                DigestMismatch::Pool { expected, actual } => {
                    BatchError::SignatureDigestPool { expected, actual }
                }
            })?;
        self.bundles.push(QueuedBundle {
            instances: bundle.to_instances(),
            spend_auth_signatures: bundle
                .actions()
                .iter()
                .map(|action| action.authorization().clone())
                .collect(),
            binding_signature: bundle.authorization().binding_signature().clone(),
            value_balance: (*bundle.value_balance()).into(),
            spend_auth_sighashes: digests.spend_auth,
            binding_sighash: digests.binding,
            proof: bundle.authorization().proof().clone(),
        });
        Ok(())
    }

    /// Batch-validates the accumulated bundles.
    ///
    /// Returns `true` if every proof and signature in every bundle added to the batch
    /// validator is valid. Returns `false` if one or more proofs or signatures are
    /// invalid. No attempt is made to figure out which of the accumulated bundles might
    /// be invalid; if that information is desired, construct separate [`BatchValidator`]s
    /// for sub-batches of the bundles.
    ///
    /// The cross-address-restriction capability is enforced when bundles are added (see
    /// [`Self::add_bundle`]), so it is already guaranteed here.
    pub fn validate<R: Rng + CryptoRng>(self, mut rng: R) -> bool {
        // https://p.z.cash/TCR:bad-txns-orchard-binding-signature-invalid?partial

        if self.bundles.is_empty() {
            // An empty batch is always valid, but is not free to run; skip it.
            // Note that a transaction has at least a binding signature, so if
            // there are no signatures, there are also no proofs.
            return true;
        }
        let bundles = self.bundles;
        let count = bundles.len();

        // Every bundle's binding validating key, then one shared normalization of
        // those keys, each Action's `cv_net`, and (for Halo 2) each Action's `rk`.
        // Each bundle owns a contiguous run: its key, then its `cv_net`s, then
        // its `rk`s.
        let bvks = map_bundles(
            bundles.iter().collect(),
            QueuedBundle::binding_validating_key_point,
        );
        let mut points =
            Vec::with_capacity(bundles.iter().map(QueuedBundle::normalized_points).sum());
        let mut starts = Vec::with_capacity(count);
        for (bundle, bvk) in bundles.iter().zip(bvks) {
            starts.push(points.len());
            points.push(bvk);
            points.extend(bundle.instances.iter().map(|i| i.cv_net().point()));
            #[cfg(feature = "backend-halo2")]
            points.extend(bundle.instances.iter().map(|i| i.rk().point()));
        }
        let affine = normalize(&points, count);
        drop(points);

        let prepared = map_bundles(
            bundles.into_iter().zip(starts).collect(),
            |(bundle, start)| {
                let QueuedBundle {
                    instances,
                    spend_auth_signatures,
                    binding_signature,
                    spend_auth_sighashes,
                    binding_sighash,
                    proof,
                    ..
                } = bundle;
                let mut signatures = Vec::with_capacity(instances.len() + 1);
                signatures.extend(
                    instances
                        .iter()
                        .zip(spend_auth_signatures)
                        .zip(&spend_auth_sighashes)
                        .map(|((instance, sig), sighash)| {
                            instance.rk().create_batch_item(sig, sighash)
                        }),
                );
                signatures.push(
                    redpallas::VerificationKey::<Binding>::from_affine(affine[start])
                        .create_batch_item(binding_signature, &binding_sighash),
                );

                #[cfg(feature = "backend-halo2")]
                let proof = {
                    let n = instances.len();
                    let cv_nets = &affine[start + 1..start + 1 + n];
                    let rks = &affine[start + 1 + n..start + 1 + 2 * n];
                    proof.into_batch_input(Instance::to_halo2_instances_with_affine(
                        &instances, cv_nets, rks,
                    ))
                };
                #[cfg(feature = "backend-sensei")]
                let proof = {
                    let cv_nets = &affine[start + 1..start + 1 + instances.len()];
                    (proof, Instance::natives_with_affine(&instances, cv_nets))
                };
                (signatures, proof)
            },
        );

        let mut signatures = Vec::with_capacity(prepared.iter().map(|(s, _)| s.len()).sum());
        let mut proofs = Vec::with_capacity(count);
        for (bundle_signatures, proof) in prepared {
            signatures.extend(bundle_signatures);
            proofs.push(proof);
        }

        #[cfg(feature = "backend-halo2")]
        {
            let vk = self.vk;
            let verify_proofs = move || {
                let mut batch = crate::backend::halo2_proofs::plonk::BatchVerifier::new();
                for (instances, proof) in proofs {
                    batch.add_proof(instances, proof);
                }
                batch.finalize(&vk.params, &vk.vk)
            };
            // The signatures and the proofs are independent checks. A batch of
            // a few bundles leaves most of the pool idle during either one, so
            // it checks the signatures as a pool task, with a generator seeded
            // from `rng`, while this thread verifies the proofs (whose final
            // MSM reuses this thread's scratch). Larger batches keep the pool
            // busy already, and their signature MSM is itself parallel, so
            // overlapping only interleaves the two.
            #[cfg(feature = "multicore")]
            let overlap = count <= OVERLAP_BUNDLES_PER_WORKER * maybe_rayon::current_num_threads();
            #[cfg(not(feature = "multicore"))]
            let overlap = false;
            let (signatures_valid, proofs_valid) = if overlap {
                verify_overlapped(&signatures, &mut rng, verify_proofs)
            } else {
                let signatures_valid = redpallas::verify_batch(&signatures, &mut rng);
                (
                    signatures_valid,
                    signatures_valid.is_ok() && verify_proofs(),
                )
            };
            if let Err(e) = signatures_valid {
                debug!("RedPallas batch validation failed: {}", e);
                return false;
            }
            proofs_valid
        }
        #[cfg(feature = "backend-sensei")]
        if let Err(e) = redpallas::verify_batch(&signatures, &mut rng) {
            debug!("RedPallas batch validation failed: {}", e);
            return false;
        }
        #[cfg(feature = "backend-sensei")]
        {
            let requests = proofs
                .iter()
                .map(|(proof, statements)| {
                    sensei::VerificationRequest::new(
                        self.vk.circuit_version().native(),
                        statements,
                        proof
                            .verification_bytes(statements.len())
                            .map_err(|_| sensei::Error::InvalidProof)?,
                    )
                })
                .collect::<Result<Vec<_>, _>>();
            match requests {
                Ok(requests) => {
                    sensei::verify_proofs(&requests, &mut || Ok(rng.next_u64())).is_ok()
                }
                Err(_) => false,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use crate::rng_compat::OsRng;

    use super::{BatchError, BatchValidator};
    use crate::{
        bundle::tests::{sample_authorized_bundle, with_cross_address_disabled},
        circuit::OrchardCircuitVersion,
    };

    #[test]
    fn add_bundle_rejects_unsupported_cross_address_restriction() {
        let bundle = with_cross_address_disabled(sample_authorized_bundle(1))
            .try_map_value_balance(i64::try_from)
            .expect("generated bundle value balance fits in i64");

        // Keys whose circuit version cannot constrain the cross-address restriction reject
        // the bundle at insertion, so it never enters the batch.
        for circuit_version in [
            OrchardCircuitVersion::InsecurePreNu6_2,
            OrchardCircuitVersion::FixedPostNu6_2,
        ] {
            let vk = crate::cached_test_keys(circuit_version).verifying_key();
            let mut validator = BatchValidator::new(vk);
            assert_eq!(
                validator.add_bundle(&bundle, [0; 32]),
                Err(BatchError::RestrictionUnsupportedByKey)
            );
        }

        // The post-NU 6.3 key supports the restriction, so the bundle is accepted.
        let vk = crate::cached_test_keys(OrchardCircuitVersion::PostNu6_3).verifying_key();
        let mut validator = BatchValidator::new(vk);
        assert_eq!(validator.add_bundle(&bundle, [0; 32]), Ok(()));
    }

    #[test]
    fn empty_batch_validates() {
        for circuit_version in [
            OrchardCircuitVersion::InsecurePreNu6_2,
            OrchardCircuitVersion::FixedPostNu6_2,
            OrchardCircuitVersion::PostNu6_3,
        ] {
            let vk = crate::cached_test_keys(circuit_version).verifying_key();
            assert!(BatchValidator::new(vk).validate(OsRng));
        }
    }
}
