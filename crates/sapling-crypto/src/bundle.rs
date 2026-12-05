use alloc::{vec, vec::Vec};
use core::fmt::Debug;

use redjubjub::{Binding, SpendAuth};

use zcash_note_encryption::{
    COMPACT_NOTE_SIZE, ENC_CIPHERTEXT_SIZE, EphemeralKeyBytes, OUT_CIPHERTEXT_SIZE, ShieldedOutput,
};

use crate::{
    Nullifier,
    constants::GROTH_PROOF_SIZE,
    note::ExtractedNoteCommitment,
    note_encryption::{CompactOutputDescription, SaplingDomain},
    value::ValueCommitment,
};

pub type GrothProofBytes = [u8; GROTH_PROOF_SIZE];

/// Defines the authorization type of a Sapling bundle.
pub trait Authorization: Debug {
    type SpendProof: Clone + Debug;
    type OutputProof: Clone + Debug;
    type AuthSig: Clone + Debug;
}

/// Marker type for a bundle that contains no authorizing data.
#[derive(Debug)]
pub struct EffectsOnly;

impl Authorization for EffectsOnly {
    type SpendProof = ();
    type OutputProof = ();
    type AuthSig = ();
}

/// Authorizing data for a bundle of Sapling spends and outputs, ready to be committed to
/// the ledger.
#[derive(Debug, Copy, Clone)]
pub struct Authorized {
    // TODO: Make this private.
    pub binding_sig: redjubjub::Signature<Binding>,
}

impl Authorization for Authorized {
    type SpendProof = GrothProofBytes;
    type OutputProof = GrothProofBytes;
    type AuthSig = redjubjub::Signature<SpendAuth>;
}

/// The digests that the signatures of a bundle sign.
///
/// In v4, v5, and v6 transactions every signature of a bundle signs one transaction-wide
/// digest: a `[u8; 32]` converts into that. In a v7 transaction ([ZIP 248]) each
/// signature signs a digest that commits to its position in the bundle, which
/// [`SignatureDigests::per_signature`] holds.
///
/// Builders and verifiers accept per-signature digests only for a bundle with exactly as
/// many spends as there are spend authorization digests, so the digests of another bundle
/// are rejected unless it has the same number of spends.
///
/// [ZIP 248]: https://zips.z.cash/zip-0248
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureDigests(SignatureDigestsRepr);

#[derive(Clone, Debug, PartialEq, Eq)]
enum SignatureDigestsRepr {
    /// One digest that every signature of the bundle signs.
    Shared([u8; 32]),
    /// One digest per spend authorization signature, in spend order, and one for the
    /// binding signature.
    PerSignature {
        spend_auth: Vec<[u8; 32]>,
        binding: [u8; 32],
    },
}

impl SignatureDigests {
    /// Returns the digests of a bundle whose signatures each sign their own digest.
    ///
    /// `spend_auth` holds the digest that the spend authorization signature of each spend
    /// signs, in spend order. `binding` is the digest the binding signature signs.
    pub fn per_signature(spend_auth: Vec<[u8; 32]>, binding: [u8; 32]) -> Self {
        Self(SignatureDigestsRepr::PerSignature {
            spend_auth,
            binding,
        })
    }

    /// Matches these digests to a bundle with `spends` spends.
    ///
    /// This is the one place that pairs digests with a bundle. One shared digest fits a
    /// bundle of any size. Per-signature digests fit only a bundle with exactly as many
    /// spends as there are spend authorization digests.
    pub(crate) fn for_bundle(self, spends: usize) -> Result<BundleDigests, DigestCountMismatch> {
        match self.0 {
            SignatureDigestsRepr::Shared(sighash) => Ok(BundleDigests {
                spend_auth: vec![sighash; spends],
                binding: sighash,
            }),
            SignatureDigestsRepr::PerSignature {
                spend_auth,
                binding,
            } if spend_auth.len() == spends => Ok(BundleDigests {
                spend_auth,
                binding,
            }),
            SignatureDigestsRepr::PerSignature { spend_auth, .. } => Err(DigestCountMismatch {
                expected: spends,
                actual: spend_auth.len(),
            }),
        }
    }
}

impl From<[u8; 32]> for SignatureDigests {
    /// Returns the digests of a bundle whose signatures all sign `sighash`.
    fn from(sighash: [u8; 32]) -> Self {
        Self(SignatureDigestsRepr::Shared(sighash))
    }
}

/// The digests of one bundle's signatures, matched to that bundle.
pub(crate) struct BundleDigests {
    /// The digest each spend's authorization signature signs: one per spend, in spend
    /// order.
    pub(crate) spend_auth: Vec<[u8; 32]>,
    /// The digest the binding signature signs.
    pub(crate) binding: [u8; 32],
}

/// Per-signature digests that describe a bundle with another number of spends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DigestCountMismatch {
    /// The number of spends in the bundle.
    pub(crate) expected: usize,
    /// The number of spend authorization digests supplied.
    pub(crate) actual: usize,
}

#[derive(Debug, Clone)]
pub struct Bundle<A: Authorization, V> {
    shielded_spends: Vec<SpendDescription<A>>,
    shielded_outputs: Vec<OutputDescription<A::OutputProof>>,
    value_balance: V,
    authorization: A,
}

impl<A: Authorization, V> Bundle<A, V> {
    /// Constructs a `Bundle` from its constituent parts.
    pub fn from_parts(
        shielded_spends: Vec<SpendDescription<A>>,
        shielded_outputs: Vec<OutputDescription<A::OutputProof>>,
        value_balance: V,
        authorization: A,
    ) -> Option<Self> {
        if shielded_spends.is_empty() && shielded_outputs.is_empty() {
            None
        } else {
            Some(Bundle {
                shielded_spends,
                shielded_outputs,
                value_balance,
                authorization,
            })
        }
    }

    /// Returns the list of spends in this bundle.
    pub fn shielded_spends(&self) -> &[SpendDescription<A>] {
        &self.shielded_spends
    }

    /// Returns the list of outputs in this bundle.
    pub fn shielded_outputs(&self) -> &[OutputDescription<A::OutputProof>] {
        &self.shielded_outputs
    }

    /// Returns the net value moved into or out of the Sapling shielded pool.
    ///
    /// This is the sum of Sapling spends minus the sum of Sapling outputs.
    pub fn value_balance(&self) -> &V {
        &self.value_balance
    }

    /// Returns the authorization for this bundle.
    ///
    /// In the case of a `Bundle<Authorized>`, this is the binding signature.
    pub fn authorization(&self) -> &A {
        &self.authorization
    }

    /// Transitions this bundle from one authorization state to another.
    pub fn map_authorization<R, B: Authorization>(
        self,
        mut context: R,
        spend_proof: impl Fn(&mut R, A::SpendProof) -> B::SpendProof,
        output_proof: impl Fn(&mut R, A::OutputProof) -> B::OutputProof,
        auth_sig: impl Fn(&mut R, A::AuthSig) -> B::AuthSig,
        auth: impl FnOnce(&mut R, A) -> B,
    ) -> Bundle<B, V> {
        Bundle {
            shielded_spends: self
                .shielded_spends
                .into_iter()
                .map(|d| SpendDescription {
                    cv: d.cv,
                    anchor: d.anchor,
                    nullifier: d.nullifier,
                    rk: d.rk,
                    zkproof: spend_proof(&mut context, d.zkproof),
                    spend_auth_sig: auth_sig(&mut context, d.spend_auth_sig),
                })
                .collect(),
            shielded_outputs: self
                .shielded_outputs
                .into_iter()
                .map(|o| OutputDescription {
                    cv: o.cv,
                    cmu: o.cmu,
                    ephemeral_key: o.ephemeral_key,
                    enc_ciphertext: o.enc_ciphertext,
                    out_ciphertext: o.out_ciphertext,
                    zkproof: output_proof(&mut context, o.zkproof),
                })
                .collect(),
            value_balance: self.value_balance,
            authorization: auth(&mut context, self.authorization),
        }
    }

    /// Transitions this bundle from one authorization state to another.
    pub fn try_map_authorization<R, B: Authorization, Error>(
        self,
        mut context: R,
        spend_proof: impl Fn(&mut R, A::SpendProof) -> Result<B::SpendProof, Error>,
        output_proof: impl Fn(&mut R, A::OutputProof) -> Result<B::OutputProof, Error>,
        auth_sig: impl Fn(&mut R, A::AuthSig) -> Result<B::AuthSig, Error>,
        auth: impl Fn(&mut R, A) -> Result<B, Error>,
    ) -> Result<Bundle<B, V>, Error> {
        Ok(Bundle {
            shielded_spends: self
                .shielded_spends
                .into_iter()
                .map(|d| {
                    Ok(SpendDescription {
                        cv: d.cv,
                        anchor: d.anchor,
                        nullifier: d.nullifier,
                        rk: d.rk,
                        zkproof: spend_proof(&mut context, d.zkproof)?,
                        spend_auth_sig: auth_sig(&mut context, d.spend_auth_sig)?,
                    })
                })
                .collect::<Result<_, _>>()?,
            shielded_outputs: self
                .shielded_outputs
                .into_iter()
                .map(|o| {
                    Ok(OutputDescription {
                        cv: o.cv,
                        cmu: o.cmu,
                        ephemeral_key: o.ephemeral_key,
                        enc_ciphertext: o.enc_ciphertext,
                        out_ciphertext: o.out_ciphertext,
                        zkproof: output_proof(&mut context, o.zkproof)?,
                    })
                })
                .collect::<Result<_, _>>()?,
            value_balance: self.value_balance,
            authorization: auth(&mut context, self.authorization)?,
        })
    }
}

/// A Sapling Spend description.
///
/// # Consensus rules
///
/// `rk` is held as its 32-byte encoding and is not validated when the description is
/// constructed or parsed. The encoding is checked, canonical and on the curve, when it
/// is decoded with `redjubjub::VerificationKey::try_from`. Proof and signature
/// verification decode it and also reject a key of small order, as
/// [Zcash Protocol Spec § 4.4: Spend Descriptions][spenddesc] requires.
///
/// Every other consumer of `rk`, including the transaction ID, the signature hash and
/// serialization, wants only the bytes, while decoding the point costs a field square
/// root.
///
/// [spenddesc]: https://zips.z.cash/protocol/protocol.pdf#spenddesc
#[derive(Clone)]
pub struct SpendDescription<A: Authorization> {
    cv: ValueCommitment,
    anchor: bls12_381::Scalar,
    nullifier: Nullifier,
    rk: redjubjub::VerificationKeyBytes<SpendAuth>,
    zkproof: A::SpendProof,
    spend_auth_sig: A::AuthSig,
}

impl<A: Authorization> core::fmt::Debug for SpendDescription<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> Result<(), core::fmt::Error> {
        write!(
            f,
            "SpendDescription(cv = {:?}, anchor = {:?}, nullifier = {:?}, rk = {:?}, spend_auth_sig = {:?})",
            self.cv, self.anchor, self.nullifier, self.rk, self.spend_auth_sig
        )
    }
}

impl<A: Authorization> SpendDescription<A> {
    /// Constructs a v4 `SpendDescription` from its constituent parts.
    ///
    /// `rk` is either a decoded key or its unvalidated encoding.
    pub fn from_parts(
        cv: ValueCommitment,
        anchor: bls12_381::Scalar,
        nullifier: Nullifier,
        rk: impl Into<redjubjub::VerificationKeyBytes<SpendAuth>>,
        zkproof: A::SpendProof,
        spend_auth_sig: A::AuthSig,
    ) -> Self {
        Self {
            cv,
            anchor,
            nullifier,
            rk: rk.into(),
            zkproof,
            spend_auth_sig,
        }
    }

    /// Returns the commitment to the value consumed by this spend.
    pub fn cv(&self) -> &ValueCommitment {
        &self.cv
    }

    /// Returns the root of the Sapling commitment tree that this spend commits to.
    pub fn anchor(&self) -> &bls12_381::Scalar {
        &self.anchor
    }

    /// Returns the nullifier of the note being spent.
    pub fn nullifier(&self) -> &Nullifier {
        &self.nullifier
    }

    /// Returns the encoding of the randomized verification key for the note being spent.
    ///
    /// The encoding is not validated. Decode it with
    /// `redjubjub::VerificationKey::try_from` before using it as a key.
    pub fn rk(&self) -> &redjubjub::VerificationKeyBytes<SpendAuth> {
        &self.rk
    }

    /// Returns the proof for this spend.
    pub fn zkproof(&self) -> &A::SpendProof {
        &self.zkproof
    }

    /// Returns the authorization signature for this spend.
    pub fn spend_auth_sig(&self) -> &A::AuthSig {
        &self.spend_auth_sig
    }
}

#[derive(Clone)]
pub struct SpendDescriptionV5 {
    cv: ValueCommitment,
    nullifier: Nullifier,
    rk: redjubjub::VerificationKeyBytes<SpendAuth>,
}

impl SpendDescriptionV5 {
    /// Constructs a v5 `SpendDescription` from its constituent parts.
    ///
    /// `rk` is either a decoded key or its unvalidated encoding.
    pub fn from_parts(
        cv: ValueCommitment,
        nullifier: Nullifier,
        rk: impl Into<redjubjub::VerificationKeyBytes<SpendAuth>>,
    ) -> Self {
        Self {
            cv,
            nullifier,
            rk: rk.into(),
        }
    }

    pub fn into_spend_description<A>(
        self,
        anchor: bls12_381::Scalar,
        zkproof: GrothProofBytes,
        spend_auth_sig: redjubjub::Signature<SpendAuth>,
    ) -> SpendDescription<A>
    where
        A: Authorization<SpendProof = GrothProofBytes, AuthSig = redjubjub::Signature<SpendAuth>>,
    {
        SpendDescription {
            cv: self.cv,
            anchor,
            nullifier: self.nullifier,
            rk: self.rk,
            zkproof,
            spend_auth_sig,
        }
    }
}

#[derive(Clone)]
pub struct OutputDescription<Proof> {
    cv: ValueCommitment,
    cmu: ExtractedNoteCommitment,
    ephemeral_key: EphemeralKeyBytes,
    enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
    out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
    zkproof: Proof,
}

impl<Proof> OutputDescription<Proof> {
    /// Returns the commitment to the value consumed by this output.
    pub fn cv(&self) -> &ValueCommitment {
        &self.cv
    }

    /// Returns the commitment to the new note being created.
    pub fn cmu(&self) -> &ExtractedNoteCommitment {
        &self.cmu
    }

    pub fn ephemeral_key(&self) -> &EphemeralKeyBytes {
        &self.ephemeral_key
    }

    /// Returns the encrypted note ciphertext.
    pub fn enc_ciphertext(&self) -> &[u8; ENC_CIPHERTEXT_SIZE] {
        &self.enc_ciphertext
    }

    /// Returns the output recovery ciphertext.
    pub fn out_ciphertext(&self) -> &[u8; OUT_CIPHERTEXT_SIZE] {
        &self.out_ciphertext
    }

    /// Returns the proof for this output.
    pub fn zkproof(&self) -> &Proof {
        &self.zkproof
    }

    /// Constructs a v4 `OutputDescription` from its constituent parts.
    pub fn from_parts(
        cv: ValueCommitment,
        cmu: ExtractedNoteCommitment,
        ephemeral_key: EphemeralKeyBytes,
        enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
        out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
        zkproof: Proof,
    ) -> Self {
        OutputDescription {
            cv,
            cmu,
            ephemeral_key,
            enc_ciphertext,
            out_ciphertext,
            zkproof,
        }
    }
}

#[cfg(test)]
impl<Proof> OutputDescription<Proof> {
    pub(crate) fn cv_mut(&mut self) -> &mut ValueCommitment {
        &mut self.cv
    }
    pub(crate) fn cmu_mut(&mut self) -> &mut ExtractedNoteCommitment {
        &mut self.cmu
    }
    pub(crate) fn ephemeral_key_mut(&mut self) -> &mut EphemeralKeyBytes {
        &mut self.ephemeral_key
    }
    pub(crate) fn enc_ciphertext_mut(&mut self) -> &mut [u8; ENC_CIPHERTEXT_SIZE] {
        &mut self.enc_ciphertext
    }
    pub(crate) fn out_ciphertext_mut(&mut self) -> &mut [u8; OUT_CIPHERTEXT_SIZE] {
        &mut self.out_ciphertext
    }
}

impl<A> ShieldedOutput<SaplingDomain, ENC_CIPHERTEXT_SIZE> for OutputDescription<A> {
    fn ephemeral_key(&self) -> EphemeralKeyBytes {
        self.ephemeral_key.clone()
    }

    fn cmstar_bytes(&self) -> [u8; 32] {
        self.cmu.to_bytes()
    }

    fn enc_ciphertext(&self) -> &[u8; ENC_CIPHERTEXT_SIZE] {
        &self.enc_ciphertext
    }
}

impl<A> core::fmt::Debug for OutputDescription<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> Result<(), core::fmt::Error> {
        write!(
            f,
            "OutputDescription(cv = {:?}, cmu = {:?}, ephemeral_key = {:?})",
            self.cv, self.cmu, self.ephemeral_key
        )
    }
}

#[derive(Clone)]
pub struct OutputDescriptionV5 {
    cv: ValueCommitment,
    cmu: ExtractedNoteCommitment,
    ephemeral_key: EphemeralKeyBytes,
    enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
    out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
}

impl OutputDescriptionV5 {
    /// Constructs a v5 `OutputDescription` from its constituent parts.
    pub fn from_parts(
        cv: ValueCommitment,
        cmu: ExtractedNoteCommitment,
        ephemeral_key: EphemeralKeyBytes,
        enc_ciphertext: [u8; ENC_CIPHERTEXT_SIZE],
        out_ciphertext: [u8; OUT_CIPHERTEXT_SIZE],
    ) -> Self {
        Self {
            cv,
            cmu,
            ephemeral_key,
            enc_ciphertext,
            out_ciphertext,
        }
    }

    pub fn into_output_description(
        self,
        zkproof: GrothProofBytes,
    ) -> OutputDescription<GrothProofBytes> {
        OutputDescription {
            cv: self.cv,
            cmu: self.cmu,
            ephemeral_key: self.ephemeral_key,
            enc_ciphertext: self.enc_ciphertext,
            out_ciphertext: self.out_ciphertext,
            zkproof,
        }
    }
}

impl<A> From<OutputDescription<A>> for CompactOutputDescription {
    fn from(out: OutputDescription<A>) -> CompactOutputDescription {
        CompactOutputDescription {
            ephemeral_key: out.ephemeral_key,
            cmu: out.cmu,
            enc_ciphertext: out.enc_ciphertext[..COMPACT_NOTE_SIZE].try_into().unwrap(),
        }
    }
}

#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use core::fmt;

    use ff::Field;
    use group::{Group, GroupEncoding};
    use proptest::collection::vec;
    use proptest::prelude::*;
    use rand::{SeedableRng, rngs::StdRng};

    use crate::{
        Nullifier,
        constants::GROTH_PROOF_SIZE,
        note::testing::arb_cmu,
        value::{
            MAX_NOTE_VALUE, ValueCommitment,
            testing::{arb_note_value_bounded, arb_trapdoor},
        },
    };

    use super::{
        Authorized, Bundle, ENC_CIPHERTEXT_SIZE, GrothProofBytes, OUT_CIPHERTEXT_SIZE,
        OutputDescription, SpendDescription,
    };

    prop_compose! {
        fn arb_extended_point()(rng_seed in prop::array::uniform32(any::<u8>())) -> jubjub::ExtendedPoint {
            let mut rng = StdRng::from_seed(rng_seed);
            let scalar = jubjub::Scalar::random(&mut rng);
            jubjub::ExtendedPoint::generator() * scalar
        }
    }

    prop_compose! {
        /// produce a spend description with invalid data (useful only for serialization
        /// roundtrip testing).
        fn arb_spend_description(n_spends: usize)(
            value in arb_note_value_bounded(MAX_NOTE_VALUE.checked_div(n_spends as u64).unwrap_or(0)),
            rcv in arb_trapdoor(),
            anchor in vec(any::<u8>(), 64)
                .prop_map(|v| <[u8;64]>::try_from(v.as_slice()).unwrap())
                .prop_map(|v| bls12_381::Scalar::from_bytes_wide(&v)),
            nullifier in prop::array::uniform32(any::<u8>())
                .prop_map(|v| Nullifier::from_slice(&v).unwrap()),
            zkproof in vec(any::<u8>(), GROTH_PROOF_SIZE)
                .prop_map(|v| <[u8;GROTH_PROOF_SIZE]>::try_from(v.as_slice()).unwrap()),
            rng_seed in prop::array::uniform32(prop::num::u8::ANY),
            fake_sighash_bytes in prop::array::uniform32(prop::num::u8::ANY),
        ) -> SpendDescription<Authorized> {
            let mut rng = StdRng::from_seed(rng_seed);
            let sk1 = redjubjub::SigningKey::new(&mut rng);
            let rk = redjubjub::VerificationKey::from(&sk1);
            let cv = ValueCommitment::derive(value, rcv);
            SpendDescription {
                cv,
                anchor,
                nullifier,
                rk: rk.into(),
                zkproof,
                spend_auth_sig: sk1.sign(&mut rng, &fake_sighash_bytes),
            }
        }
    }

    prop_compose! {
        /// produce an output description with invalid data (useful only for serialization
        /// roundtrip testing).
        pub fn arb_output_description(n_outputs: usize)(
            value in arb_note_value_bounded(MAX_NOTE_VALUE.checked_div(n_outputs as u64).unwrap_or(0)),
            rcv in arb_trapdoor(),
            cmu in arb_cmu(),
            enc_ciphertext in vec(any::<u8>(), ENC_CIPHERTEXT_SIZE)
                .prop_map(|v| <[u8; ENC_CIPHERTEXT_SIZE]>::try_from(v.as_slice()).unwrap()),
            epk in arb_extended_point(),
            out_ciphertext in vec(any::<u8>(), OUT_CIPHERTEXT_SIZE)
                .prop_map(|v| <[u8; OUT_CIPHERTEXT_SIZE]>::try_from(v.as_slice()).unwrap()),
            zkproof in vec(any::<u8>(), GROTH_PROOF_SIZE)
                .prop_map(|v| <[u8; GROTH_PROOF_SIZE]>::try_from(v.as_slice()).unwrap()),
        ) -> OutputDescription<GrothProofBytes> {
            let cv = ValueCommitment::derive(value, rcv);
            OutputDescription {
                cv,
                cmu,
                ephemeral_key: epk.to_bytes().into(),
                enc_ciphertext,
                out_ciphertext,
                zkproof,
            }
        }
    }

    pub fn arb_bundle<V: Copy + fmt::Debug + 'static>(
        value_balance: V,
    ) -> impl Strategy<Value = Option<Bundle<Authorized, V>>> {
        (0usize..30, 0usize..30)
            .prop_flat_map(|(n_spends, n_outputs)| {
                (
                    vec(arb_spend_description(n_spends), n_spends),
                    vec(arb_output_description(n_outputs), n_outputs),
                    prop::array::uniform32(prop::num::u8::ANY),
                    prop::array::uniform32(prop::num::u8::ANY),
                )
            })
            .prop_map(
                move |(shielded_spends, shielded_outputs, rng_seed, fake_bvk_bytes)| {
                    if shielded_spends.is_empty() && shielded_outputs.is_empty() {
                        None
                    } else {
                        let mut rng = StdRng::from_seed(rng_seed);
                        let bsk = redjubjub::SigningKey::new(&mut rng);

                        Some(Bundle {
                            shielded_spends,
                            shielded_outputs,
                            value_balance,
                            authorization: Authorized {
                                binding_sig: bsk.sign(&mut rng, &fake_bvk_bytes),
                            },
                        })
                    }
                },
            )
    }
}
