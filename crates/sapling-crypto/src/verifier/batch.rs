use alloc::vec::Vec;
use bellman::groth16;
use bls12_381::Bls12;
use group::GroupEncoding;
use rand_core::{CryptoRng, Rng};

use super::SaplingVerificationContextInner;
use crate::{
    bundle::{Authorized, Bundle, BundleDigests, SignatureDigests},
    circuit::{OutputVerifyingKey, SpendVerifyingKey},
};

#[cfg(feature = "multicore")]
const MAX_JOINT_PROOFS_PER_KIND: usize = 1;

/// Borrowed Sapling verifying keys for repeated [`BatchValidator`]s.
///
/// Each key retains its fixed G2 terms after first use. This wrapper keeps
/// the existing prepared validation API for callers with both keys.
pub struct PreparedBatchVerifyingKeys<'a> {
    spend_vk: &'a SpendVerifyingKey,
    output_vk: &'a OutputVerifyingKey,
}

impl<'a> PreparedBatchVerifyingKeys<'a> {
    /// Borrows the Spend and Output verifying keys for batch validation.
    pub fn new(spend_vk: &'a SpendVerifyingKey, output_vk: &'a OutputVerifyingKey) -> Self {
        Self {
            spend_vk,
            output_vk,
        }
    }

    fn spend(
        &self,
    ) -> Result<groth16::batch::PreparedBatchVerifyingKey<'_, Bls12>, bellman::VerificationError>
    {
        self.spend_vk.prepared_batch()
    }

    fn output(
        &self,
    ) -> Result<groth16::batch::PreparedBatchVerifyingKey<'_, Bls12>, bellman::VerificationError>
    {
        self.output_vk.prepared_batch()
    }
}

/// Batch validation context for Sapling.
///
/// This batch-validates Spend and Output proofs, and RedJubjub signatures.
///
/// Signatures are verified assuming ZIP 216 is active.
pub struct BatchValidator {
    bundles_added: bool,
    spend_proof_count: usize,
    output_proof_count: usize,
    spend_proofs: groth16::batch::Verifier<Bls12>,
    output_proofs: groth16::batch::Verifier<Bls12>,
    signatures: redjubjub::batch::Verifier,
}

impl Default for BatchValidator {
    fn default() -> Self {
        Self::new()
    }
}

impl BatchValidator {
    /// Constructs a new batch validation context.
    pub fn new() -> Self {
        BatchValidator {
            bundles_added: false,
            spend_proof_count: 0,
            output_proof_count: 0,
            spend_proofs: groth16::batch::Verifier::new(),
            output_proofs: groth16::batch::Verifier::new(),
            signatures: redjubjub::batch::Verifier::new(),
        }
    }

    /// Checks the bundle against Sapling-specific consensus rules, and adds its proof and
    /// signatures to the validator.
    ///
    /// Returns `false` if the bundle doesn't satisfy all of the consensus rules. This
    /// `BatchValidator` can continue to be used regardless, but some or all of the proofs
    /// and signatures from this bundle may have already been added to the batch even if
    /// it fails other consensus rules.
    ///
    /// This entry point uses the shared pre-v7 signature digest. Use
    /// [`Self::check_bundle_v7`] for ZIP 248 transactions.
    pub fn check_bundle<V: Copy + Into<i64>>(
        &mut self,
        bundle: Bundle<Authorized, V>,
        sighash: [u8; 32],
    ) -> bool {
        let count = bundle.shielded_spends().len();
        self.check_bundle_with_digests(bundle, BundleDigests::shared(sighash, count))
    }

    /// Checks and queues a v7 bundle using its per-signature digests.
    ///
    /// A spend count mismatch returns `false` before changing the batch. For other
    /// failures, see [`Self::check_bundle`].
    pub fn check_bundle_v7<V: Copy + Into<i64>>(
        &mut self,
        bundle: Bundle<Authorized, V>,
        sighashes: SignatureDigests,
    ) -> bool {
        let Ok(digests) = sighashes.for_bundle(bundle.shielded_spends().len()) else {
            return false;
        };
        self.check_bundle_with_digests(bundle, digests)
    }

    fn check_bundle_with_digests<V: Copy + Into<i64>>(
        &mut self,
        bundle: Bundle<Authorized, V>,
        digests: BundleDigests,
    ) -> bool {
        self.bundles_added = true;

        let mut ctx = SaplingVerificationContextInner::new();

        // Proof parsing decompresses and subgroup-checks curve points, which dominates bundle
        // preparation, so parse large bundles' proofs in parallel before the ordered checks.
        let spend_proofs = read_proofs(bundle.shielded_spends().iter().map(|s| s.zkproof()));
        let output_proofs = read_proofs(bundle.shielded_outputs().iter().map(|o| o.zkproof()));

        for ((spend, zkproof), sighash) in bundle
            .shielded_spends()
            .iter()
            .zip(spend_proofs)
            .zip(&digests.spend_auth)
        {
            let zkproof = match zkproof {
                Some(p) => p,
                None => return false,
            };

            // Check the Spend consensus rules, and batch its proof and spend
            // authorization signature.
            let consensus_rules_passed = ctx.check_spend(
                spend.cv(),
                *spend.anchor(),
                &spend.nullifier().0,
                spend.rk(),
                zkproof,
                self,
                |this, rk| {
                    this.signatures
                        .queue(redjubjub::batch::Item::from_spendauth_key(
                            *rk,
                            *spend.spend_auth_sig(),
                            sighash,
                        ));
                    true
                },
                |this, proof, public_inputs| {
                    this.spend_proofs.queue((proof, public_inputs.to_vec()));
                    this.spend_proof_count += 1;
                    true
                },
            );
            if !consensus_rules_passed {
                return false;
            }
        }

        for (output, zkproof) in bundle.shielded_outputs().iter().zip(output_proofs) {
            // Deserialize the ephemeral key
            let epk = match jubjub::ExtendedPoint::from_bytes(&output.ephemeral_key().0).into() {
                Some(p) => p,
                None => return false,
            };

            let zkproof = match zkproof {
                Some(p) => p,
                None => return false,
            };

            // Check the Output consensus rules, and batch its proof.
            let consensus_rules_passed = ctx.check_output(
                output.cv(),
                *output.cmu(),
                epk,
                zkproof,
                |proof, public_inputs| {
                    self.output_proofs.queue((proof, public_inputs.to_vec()));
                    self.output_proof_count += 1;
                    true
                },
            );
            if !consensus_rules_passed {
                return false;
            }
        }

        // Check the whole-bundle consensus rules, and batch the binding signature.
        ctx.final_check(*bundle.value_balance(), |bvk| {
            self.signatures
                .queue(redjubjub::batch::Item::from_binding_key(
                    bvk,
                    bundle.authorization().binding_sig,
                    &digests.binding,
                ));
            true
        })
    }

    /// Batch-validates the accumulated bundles.
    ///
    /// Returns `true` if every proof and signature in every bundle added to the batch
    /// validator is valid, or `false` if one or more are invalid. No attempt is made to
    /// figure out which of the accumulated bundles might be invalid; if that information
    /// is desired, construct separate [`BatchValidator`]s for sub-batches of the bundles.
    pub fn validate<R: Rng + CryptoRng>(
        self,
        spend_vk: &SpendVerifyingKey,
        output_vk: &OutputVerifyingKey,
        rng: R,
    ) -> bool {
        self.validate_prepared(&PreparedBatchVerifyingKeys::new(spend_vk, output_vk), rng)
    }

    /// Batch-validates using keys prepared across multiple validators.
    ///
    /// As with [`BatchValidator::validate`], this returns `true` only when
    /// every queued proof and signature is valid. Preparation occurs after
    /// signature verification and only for proof types present in the batch.
    pub fn validate_prepared<R: Rng + CryptoRng>(
        self,
        keys: &PreparedBatchVerifyingKeys<'_>,
        mut rng: R,
    ) -> bool {
        if !self.bundles_added {
            return true;
        }

        if let Err(e) = self.signatures.verify(&mut rng) {
            #[cfg(feature = "std")]
            tracing::debug!("Signature batch validation failed: {}", e);
            #[cfg(not(feature = "std"))]
            tracing::debug!("Signature batch validation failed: {:?}", e);
            return false;
        }

        // The joint path wins for one Spend and one Output proof. Larger
        // batches can run faster through the parallel verifier.
        #[cfg(feature = "multicore")]
        let use_joint = self.spend_proof_count > 0
            && self.output_proof_count > 0
            && self.spend_proof_count <= MAX_JOINT_PROOFS_PER_KIND
            && self.output_proof_count <= MAX_JOINT_PROOFS_PER_KIND;
        #[cfg(not(feature = "multicore"))]
        let use_joint = self.spend_proof_count > 0 && self.output_proof_count > 0;

        if use_joint {
            let (Ok(spend), Ok(output)) = (keys.spend(), keys.output()) else {
                tracing::debug!("Sapling proof verifying key validation failed");
                return false;
            };
            if self
                .spend_proofs
                .verify_joint_prepared(self.output_proofs, &mut rng, &spend, &output)
                .is_err()
            {
                tracing::debug!("Sapling proof batch validation failed");
                return false;
            }
            return true;
        }

        if self.spend_proof_count > 0 {
            let Ok(spend) = keys.spend() else {
                tracing::debug!("Spend proof verifying key validation failed");
                return false;
            };
            #[cfg(feature = "multicore")]
            let result = self.spend_proofs.verify_multicore_prepared(&spend);
            #[cfg(not(feature = "multicore"))]
            let result = self.spend_proofs.verify_prepared(&mut rng, &spend);

            if result.is_err() {
                tracing::debug!("Spend proof batch validation failed");
                return false;
            }
        }

        if self.output_proof_count > 0 {
            let Ok(output) = keys.output() else {
                tracing::debug!("Output proof verifying key validation failed");
                return false;
            };
            #[cfg(feature = "multicore")]
            let result = self.output_proofs.verify_multicore_prepared(&output);
            #[cfg(not(feature = "multicore"))]
            let result = self.output_proofs.verify_prepared(&mut rng, &output);

            if result.is_err() {
                tracing::debug!("Output proof batch validation failed");
                return false;
            }
        }

        true
    }
}

/// The smallest number of proofs in a bundle that are parsed in parallel.
#[cfg(feature = "multicore")]
const MIN_PARALLEL_PROOF_READS: usize = 4;

/// Parses Groth16 proofs, in parallel for large bundles, keeping their order.
///
/// Returns `None` in place of each proof that does not parse.
fn read_proofs<'a>(
    proofs: impl ExactSizeIterator<Item = &'a [u8; 192]>,
) -> Vec<Option<groth16::Proof<Bls12>>> {
    let read = |bytes: &[u8; 192]| groth16::Proof::read(&bytes[..]).ok();
    #[cfg(feature = "multicore")]
    if proofs.len() >= MIN_PARALLEL_PROOF_READS {
        use rayon::prelude::*;
        let proofs: Vec<_> = proofs.collect();
        return proofs.into_par_iter().map(read).collect();
    }
    proofs.map(read).collect()
}

#[cfg(test)]
mod tests {
    use super::super::{OUTPUT_PUBLIC_INPUT_COUNT, SPEND_PUBLIC_INPUT_COUNT};
    use super::{BatchValidator, PreparedBatchVerifyingKeys};
    use crate::circuit::{OutputVerifyingKey, SpendVerifyingKey};
    use alloc::vec::Vec;
    use bellman::{Circuit, ConstraintSystem, SynthesisError, groth16};
    use bls12_381::{Bls12, G2Affine, Scalar};
    use ff::Field;

    struct PublicInputs<const N: usize> {
        values: Option<[Scalar; N]>,
    }

    impl<const N: usize> Circuit<Scalar> for PublicInputs<N> {
        fn synthesize<CS: ConstraintSystem<Scalar>>(
            self,
            cs: &mut CS,
        ) -> Result<(), SynthesisError> {
            let witness = cs.alloc(
                || "witness",
                || {
                    self.values
                        .map(|values| values[0])
                        .ok_or(SynthesisError::AssignmentMissing)
                },
            )?;

            for index in 0..N {
                let input = cs.alloc_input(
                    || format!("input {index}"),
                    || {
                        self.values
                            .map(|values| values[index])
                            .ok_or(SynthesisError::AssignmentMissing)
                    },
                )?;
                let source = if index == 0 { witness } else { input };
                cs.enforce(
                    || format!("input {index} is correct"),
                    |lc| lc + source,
                    |lc| lc + CS::one(),
                    |lc| lc + input,
                );
            }
            Ok(())
        }
    }

    fn proof<const N: usize>(
        rng: &mut impl rand_core::CryptoRng,
    ) -> (
        groth16::VerifyingKey<Bls12>,
        groth16::Proof<Bls12>,
        Vec<Scalar>,
    ) {
        let values: [Scalar; N] = core::array::from_fn(|_| Scalar::random(&mut *rng));
        let params = groth16::generate_random_parameters::<Bls12, _, _>(
            PublicInputs::<N> { values: None },
            &mut *rng,
        )
        .unwrap();
        let proof = groth16::create_random_proof(
            PublicInputs {
                values: Some(values),
            },
            &params,
            rng,
        )
        .unwrap();
        (params.vk, proof, values.to_vec())
    }

    fn validator(
        spend: Option<(&groth16::Proof<Bls12>, &[Scalar])>,
        output: Option<(&groth16::Proof<Bls12>, &[Scalar])>,
    ) -> BatchValidator {
        let mut validator = BatchValidator::new();
        validator.bundles_added = true;
        if let Some((proof, inputs)) = spend {
            validator
                .spend_proofs
                .queue((proof.clone(), inputs.to_vec()));
            validator.spend_proof_count = 1;
        }
        if let Some((proof, inputs)) = output {
            validator
                .output_proofs
                .queue((proof.clone(), inputs.to_vec()));
            validator.output_proof_count = 1;
        }
        validator
    }

    #[test]
    fn bundle_spend_signatures_use_retained_keys() {
        use crate::{
            Nullifier,
            bundle::{Authorized, Bundle, SpendDescription},
            constants::GROTH_PROOF_SIZE,
            value::{NoteValue, TrapdoorSum, ValueCommitTrapdoor, ValueCommitment},
        };
        let mut rng = rand::rng();
        let sk = redjubjub::SigningKey::<redjubjub::SpendAuth>::new(&mut rng);
        let rk = redjubjub::VerificationKey::from(&sk);
        let trapdoor = ValueCommitTrapdoor::from_bytes([7; 32]).unwrap();
        let bsk = (TrapdoorSum::zero() + &trapdoor).into_bsk();
        let cv = ValueCommitment::derive(NoteValue::ZERO, trapdoor);
        let sighash = [42; 32];
        // Proof verification is deferred; use a parseable dummy proof to
        // exercise preparation and the signature queue directly.
        let proof = groth16::Proof::<Bls12> {
            a: bls12_381::G1Affine::generator(),
            b: G2Affine::generator(),
            c: bls12_381::G1Affine::generator(),
        };
        let mut proof_bytes = [0; GROTH_PROOF_SIZE];
        proof.write(&mut proof_bytes[..]).unwrap();
        let spend = SpendDescription::<Authorized>::from_parts(
            cv,
            Scalar::zero(),
            Nullifier([0; 32]),
            rk,
            proof_bytes,
            sk.sign(&mut rng, &sighash),
        );
        let bundle = Bundle::from_parts(
            vec![spend],
            vec![],
            0i64,
            Authorized {
                binding_sig: bsk.sign(&mut rng, &sighash),
            },
        )
        .unwrap();
        for count in [1, 3] {
            for valid in [true, false] {
                let mut validator = BatchValidator::new();
                for i in 0..count {
                    let hash = if valid || i != 0 { sighash } else { [43; 32] };
                    assert!(validator.check_bundle(bundle.clone(), hash));
                }
                assert_eq!(validator.signatures.verify(&mut rng).is_ok(), valid);
            }
        }
    }

    /// Each spend authorization signature is checked against the digest for its own
    /// position, and the binding signature against its own digest.
    #[test]
    fn signatures_are_checked_against_their_own_digests() {
        use crate::{
            Nullifier,
            bundle::{Authorized, Bundle, SignatureDigests, SpendDescription},
            constants::GROTH_PROOF_SIZE,
            value::{NoteValue, TrapdoorSum, ValueCommitTrapdoor, ValueCommitment},
        };

        // The digests the two spend authorization signatures and the binding signature
        // sign, all distinct, and a digest that none of them signs.
        const SPEND_AUTH: [[u8; 32]; 2] = [[1; 32], [2; 32]];
        const BINDING: [u8; 32] = [3; 32];
        const UNSIGNED: [u8; 32] = [4; 32];
        let digests = |spend_auth: &[[u8; 32]], binding| {
            SignatureDigests::per_signature(spend_auth.to_vec(), binding)
        };

        let mut rng = rand::rng();
        let proof = groth16::Proof::<Bls12> {
            a: bls12_381::G1Affine::generator(),
            b: G2Affine::generator(),
            c: bls12_381::G1Affine::generator(),
        };
        let mut proof_bytes = [0; GROTH_PROOF_SIZE];
        proof.write(&mut proof_bytes[..]).unwrap();
        let mut trapdoor_sum = TrapdoorSum::zero();
        let spends = (0..SPEND_AUTH.len())
            .map(|index| {
                let sk = redjubjub::SigningKey::<redjubjub::SpendAuth>::new(&mut rng);
                let trapdoor = ValueCommitTrapdoor::from_bytes([7 + index as u8; 32]).unwrap();
                trapdoor_sum += &trapdoor;
                SpendDescription::<Authorized>::from_parts(
                    ValueCommitment::derive(NoteValue::ZERO, trapdoor),
                    Scalar::zero(),
                    Nullifier([index as u8; 32]),
                    redjubjub::VerificationKey::from(&sk),
                    proof_bytes,
                    sk.sign(&mut rng, &SPEND_AUTH[index]),
                )
            })
            .collect();
        let bundle = Bundle::from_parts(
            spends,
            vec![],
            0i64,
            Authorized {
                binding_sig: trapdoor_sum.into_bsk().sign(&mut rng, &BINDING),
            },
        )
        .unwrap();

        // Whether the bundle passes the consensus checks with `sighashes`, and whether the
        // signatures queued for it then verify.
        let check = |sighashes: SignatureDigests| {
            let mut validator = BatchValidator::new();
            let accepted = validator.check_bundle_v7(bundle.clone(), sighashes);
            (accepted, validator.signatures.verify(rand::rng()).is_ok())
        };
        assert_eq!(check(digests(&SPEND_AUTH, BINDING)), (true, true));
        // Swapped spend digests and a wrong binding digest both fail.
        let [first, second] = SPEND_AUTH;
        assert_eq!(check(digests(&[second, first], BINDING)), (true, false));
        assert_eq!(check(digests(&SPEND_AUTH, UNSIGNED)), (true, false));
        // Digests for a smaller or a larger bundle make the bundle invalid.
        assert!(!check(digests(&[first], BINDING)).0);
        assert!(!check(digests(&[first, second, UNSIGNED], BINDING)).0);
    }

    #[test]
    fn bundle_binding_signatures_use_retained_keys() {
        use crate::{
            bundle::{Authorized, Bundle, OutputDescription},
            constants::{GROTH_PROOF_SIZE, VALUE_COMMITMENT_RANDOMNESS_GENERATOR},
            note::ExtractedNoteCommitment,
            value::{NoteValue, TrapdoorSum, ValueCommitTrapdoor, ValueCommitment},
        };
        use group::GroupEncoding;
        use zcash_note_encryption::{ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, OUT_CIPHERTEXT_SIZE};

        let mut rng = rand::rng();
        let trapdoor = ValueCommitTrapdoor::from_bytes([7; 32]).unwrap();
        let mut trapdoor_sum = TrapdoorSum::zero();
        trapdoor_sum -= &trapdoor;
        let bsk = trapdoor_sum.into_bsk();
        let cv = ValueCommitment::derive(NoteValue::ZERO, trapdoor);
        let sighash = [42; 32];
        let binding_sig = bsk.sign(&mut rng, &sighash);

        // Proof verification is deferred. A parseable dummy proof lets this
        // test exercise bundle preparation and its signature queue directly.
        let proof = groth16::Proof::<Bls12> {
            a: bls12_381::G1Affine::generator(),
            b: G2Affine::generator(),
            c: bls12_381::G1Affine::generator(),
        };
        let mut proof_bytes = [0; GROTH_PROOF_SIZE];
        proof.write(&mut proof_bytes[..]).unwrap();
        let output = OutputDescription::from_parts(
            cv,
            ExtractedNoteCommitment::from_bytes(&[0; 32]).unwrap(),
            EphemeralKeyBytes(VALUE_COMMITMENT_RANDOMNESS_GENERATOR.to_bytes()),
            [0; ENC_CIPHERTEXT_SIZE],
            [0; OUT_CIPHERTEXT_SIZE],
            proof_bytes,
        );
        let bundle =
            Bundle::from_parts(vec![], vec![output], 0i64, Authorized { binding_sig }).unwrap();

        for count in [1, 3] {
            for valid in [true, false] {
                let mut validator = BatchValidator::new();
                for i in 0..count {
                    let hash = if valid || i != 0 { sighash } else { [43; 32] };
                    assert!(validator.check_bundle(bundle.clone(), hash));
                }
                assert_eq!(validator.signatures.verify(&mut rng).is_ok(), valid);
            }
        }
    }

    #[test]
    fn validation_reuses_key_owned_preparation() {
        let mut rng = rand::rng();
        let (spend_vk, spend_proof, spend_inputs) = proof::<SPEND_PUBLIC_INPUT_COUNT>(&mut rng);
        let (output_vk, output_proof, output_inputs) = proof::<OUTPUT_PUBLIC_INPUT_COUNT>(&mut rng);
        let mut spend_vk = SpendVerifyingKey::new(spend_vk);
        let mut output_vk = OutputVerifyingKey::new(output_vk);
        let keys = PreparedBatchVerifyingKeys::new(&spend_vk, &output_vk);

        assert!(BatchValidator::new().validate(&spend_vk, &output_vk, &mut rng));
        assert!(BatchValidator::new().validate_prepared(&keys, &mut rng));
        assert!(validator(None, None).validate(&spend_vk, &output_vk, &mut rng));
        assert!(validator(None, None).validate_prepared(&keys, &mut rng));

        let spend = Some((&spend_proof, spend_inputs.as_slice()));
        assert!(validator(spend, None).validate(&spend_vk, &output_vk, &mut rng));
        assert!(validator(spend, None).validate_prepared(&keys, &mut rng));

        let output = Some((&output_proof, output_inputs.as_slice()));
        assert!(validator(None, output).validate(&spend_vk, &output_vk, &mut rng));
        assert!(validator(None, output).validate_prepared(&keys, &mut rng));

        assert!(validator(spend, output).validate(&spend_vk, &output_vk, &mut rng));
        assert!(validator(spend, output).validate_prepared(&keys, &mut rng));

        let mut invalid_inputs = spend_inputs.clone();
        invalid_inputs[0] += Scalar::ONE;
        let invalid_spend = Some((&spend_proof, invalid_inputs.as_slice()));
        assert!(!validator(invalid_spend, output).validate(&spend_vk, &output_vk, &mut rng));
        assert!(!validator(invalid_spend, output).validate_prepared(&keys, &mut rng));

        let mut invalid_inputs = output_inputs.clone();
        invalid_inputs[0] += Scalar::ONE;
        let invalid_output = Some((&output_proof, invalid_inputs.as_slice()));
        assert!(!validator(spend, invalid_output).validate(&spend_vk, &output_vk, &mut rng));
        assert!(!validator(spend, invalid_output).validate_prepared(&keys, &mut rng));

        let mut large = validator(spend, output);
        for _ in 1..9 {
            large
                .spend_proofs
                .queue((spend_proof.clone(), spend_inputs.clone()));
            large
                .output_proofs
                .queue((output_proof.clone(), output_inputs.clone()));
        }
        large.spend_proof_count = 9;
        large.output_proof_count = 9;
        assert!(large.validate_prepared(&keys, &mut rng));

        spend_vk.0.delta_g2 = G2Affine::identity();
        assert!(matches!(
            spend_vk.prepared_batch(),
            Err(bellman::VerificationError::InvalidVerifyingKey)
        ));
        assert!(!validator(spend, None).validate(&spend_vk, &output_vk, &mut rng));

        output_vk.0.delta_g2 = G2Affine::identity();
        assert!(matches!(
            output_vk.prepared_batch(),
            Err(bellman::VerificationError::InvalidVerifyingKey)
        ));
        assert!(!validator(None, output).validate(&spend_vk, &output_vk, &mut rng));
    }

    #[test]
    #[ignore = "release-mode performance measurement"]
    fn bench_joint_prepared_validation() {
        use std::{hint::black_box, time::Instant};

        let mut rng = rand::rng();
        let (spend_vk, spend_proof, spend_inputs) = proof::<SPEND_PUBLIC_INPUT_COUNT>(&mut rng);
        let (output_vk, output_proof, output_inputs) = proof::<OUTPUT_PUBLIC_INPUT_COUNT>(&mut rng);
        let spend_vk = SpendVerifyingKey::new(spend_vk);
        let output_vk = OutputVerifyingKey::new(output_vk);
        let keys = PreparedBatchVerifyingKeys::new(&spend_vk, &output_vk);
        let spend = (&spend_proof, spend_inputs.as_slice());
        let output = (&output_proof, output_inputs.as_slice());

        let make_validator = |count| {
            let mut validator = BatchValidator::new();
            validator.bundles_added = true;
            for _ in 0..count {
                validator
                    .spend_proofs
                    .queue((spend.0.clone(), spend.1.to_vec()));
                validator
                    .output_proofs
                    .queue((output.0.clone(), output.1.to_vec()));
            }
            validator.spend_proof_count = count;
            validator.output_proof_count = count;
            validator
        };

        // Warm key preparation and both verifier paths before measuring.
        assert!(make_validator(1).validate_prepared(&keys, &mut rng));

        for count in [1, 2, 8, 16] {
            let mut separate = Vec::with_capacity(40);
            let mut joint = Vec::with_capacity(40);
            for iteration in 0..40 {
                let measure_separate = |rng: &mut _, timings: &mut Vec<u128>| {
                    let validator = make_validator(count);
                    let start = Instant::now();
                    assert!(validator.signatures.verify(&mut *rng).is_ok());
                    #[cfg(feature = "multicore")]
                    {
                        assert!(
                            validator
                                .spend_proofs
                                .verify_multicore_prepared(&keys.spend().unwrap())
                                .is_ok()
                        );
                        assert!(
                            validator
                                .output_proofs
                                .verify_multicore_prepared(&keys.output().unwrap())
                                .is_ok()
                        );
                    }
                    #[cfg(not(feature = "multicore"))]
                    {
                        assert!(
                            validator
                                .spend_proofs
                                .verify_prepared(&mut *rng, &keys.spend().unwrap())
                                .is_ok()
                        );
                        assert!(
                            validator
                                .output_proofs
                                .verify_prepared(&mut *rng, &keys.output().unwrap())
                                .is_ok()
                        );
                    }
                    timings.push(black_box(start.elapsed().as_micros()));
                };
                let measure_joint = |rng: &mut _, timings: &mut Vec<u128>| {
                    let validator = make_validator(count);
                    let start = Instant::now();
                    assert!(black_box(validator.validate_prepared(&keys, rng)));
                    timings.push(black_box(start.elapsed().as_micros()));
                };
                if iteration % 2 == 0 {
                    measure_separate(&mut rng, &mut separate);
                    measure_joint(&mut rng, &mut joint);
                } else {
                    measure_joint(&mut rng, &mut joint);
                    measure_separate(&mut rng, &mut separate);
                }
            }
            separate.sort_unstable();
            joint.sort_unstable();
            std::println!(
                "{count}+{count}: separate {} us, joint {} us",
                separate[separate.len() / 2],
                joint[joint.len() / 2],
            );
        }
    }

    #[test]
    #[ignore = "release-mode performance measurement"]
    fn bench_repeated_prepared_validation() {
        use std::{hint::black_box, time::Instant};

        let mut rng = rand::rng();
        let (spend_vk, spend_proof, spend_inputs) = proof::<SPEND_PUBLIC_INPUT_COUNT>(&mut rng);
        let (output_vk, output_proof, output_inputs) = proof::<OUTPUT_PUBLIC_INPUT_COUNT>(&mut rng);
        let spend_vk = SpendVerifyingKey::new(spend_vk);
        let output_vk = OutputVerifyingKey::new(output_vk);
        let keys = PreparedBatchVerifyingKeys::new(&spend_vk, &output_vk);
        let spend = Some((&spend_proof, spend_inputs.as_slice()));
        let output = Some((&output_proof, output_inputs.as_slice()));

        // Warm both keys before timing repeated validations.
        assert!(validator(spend, output).validate(&spend_vk, &output_vk, &mut rng));

        for (name, spend, output) in [
            ("Spend only", spend, None),
            ("Output only", None, output),
            ("Spend + Output", spend, output),
        ] {
            let mut default = Vec::with_capacity(100);
            let mut prepared = Vec::with_capacity(100);
            let mut cold = Vec::with_capacity(100);
            for iteration in 0..100 {
                let measure_default = |rng: &mut _, timings: &mut Vec<u128>| {
                    let start = Instant::now();
                    assert!(black_box(
                        validator(spend, output).validate(&spend_vk, &output_vk, rng)
                    ));
                    timings.push(start.elapsed().as_micros());
                };
                let measure_prepared = |rng: &mut _, timings: &mut Vec<u128>| {
                    let start = Instant::now();
                    assert!(black_box(
                        validator(spend, output).validate_prepared(&keys, rng)
                    ));
                    timings.push(start.elapsed().as_micros());
                };
                if iteration % 2 == 0 {
                    measure_default(&mut rng, &mut default);
                    measure_prepared(&mut rng, &mut prepared);
                } else {
                    measure_prepared(&mut rng, &mut prepared);
                    measure_default(&mut rng, &mut default);
                }

                let fresh_spend = SpendVerifyingKey::new(spend_vk.0.clone());
                let fresh_output = OutputVerifyingKey::new(output_vk.0.clone());
                let start = Instant::now();
                assert!(black_box(validator(spend, output).validate(
                    &fresh_spend,
                    &fresh_output,
                    &mut rng,
                )));
                cold.push(start.elapsed().as_micros());
            }
            default.sort_unstable();
            prepared.sort_unstable();
            cold.sort_unstable();
            std::println!(
                "{name}: default {} us, prepared {} us, cold {} us",
                default[default.len() / 2],
                prepared[prepared.len() / 2],
                cold[cold.len() / 2],
            );
        }
    }
}
