//! The key switch authorization prover a hardware wallet runs, without `std`.
//!
//! The device synthesizes the statement's witness from `sk` with the circuit a phone
//! proves, then proves it with Hinoki's low-memory prover from [`KEY`] and [`FRAMES`].
//! The proof is the one `KeySwitchAuthKey::prove` makes under the same randomness, so a
//! phone checks it with `KeySwitchAuthKey::verify`.
//!
//! The firmware gives the prover more than a [`Device`]. When Hinoki builds without
//! `std` for 32-bit Arm, as it does for a device, it links its two binary field
//! multiplications from the firmware, which defines `halo2_hinoki_clmul64` and
//! `halo2_hinoki_f128_mul` as Hinoki's `binary_field` module declares them. The prover
//! multiplies values that depend on `sk` with them, and Hinoki expects both to take
//! constant time. Building this crate links neither, so only the firmware's own build
//! shows that they are defined, and only a proof that a phone verifies shows that they
//! multiply correctly.

use alloc::{format, string::String, vec, vec::Vec};
use core::fmt;

use zeroize::Zeroize;

use crate::backend::pasta_curves::pallas::Base as Fp;
use hinoki::{DeviceAdvice, DeviceKey};
pub use hinoki::{ProveError, PublicAbort};

use super::{
    super::statement::{
        KEY_DIGEST, KEY_SWITCH_AUTH_MESSAGE_BYTES, KeySwitchAuth, TRANSCRIPT_DOMAIN, instance,
        instance_refs, preimage_bits, preimages,
    },
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, TrapdoorSecret,
};
use crate::{
    keys::{FullViewingKey, SpendingKey},
    note::Nullifier,
};

/// The statement's low-memory key without its binary schedule's frames, postcard then
/// zstd. The key switch authorization tests check it against the statement and write
/// it again when `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` is set.
pub const KEY: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_device_key_ironwood_key_switch_authorization.zst"
);

/// The byte length of [`KEY_BYTES_DIGEST`], a BLAKE2b-256 digest.
const KEY_BYTES_DIGEST_BYTES: usize = 32;

/// The BLAKE2b-256 digest of [`KEY`], which the tests write with it. Its length is in
/// its type, so a file of another length fails to compile instead of changing how many
/// bytes [`KeySwitchDeviceKey::decode`] compares.
const KEY_BYTES_DIGEST: &[u8; KEY_BYTES_DIGEST_BYTES] = include_bytes!(
    "../../../../../circuit_data/circuit_device_key_digest_ironwood_key_switch_authorization"
);

/// The schedule frames that [`KEY`] leaves out, which the prover reads in place: the
/// frame count, each frame's length and the frames, lengths as little-endian `u32`.
/// The tests check them against the statement and write them with [`KEY`].
pub const FRAMES: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_device_frames_ironwood_key_switch_authorization.bin"
);

/// The byte length of each length word in [`FRAMES`].
const LENGTH_BYTES: usize = size_of::<u32>();

/// What a device lends a key switch authorization proof: its random number generator and
/// memory for a cache. The schedule frames aren't the device's to lend. The prover reads
/// [`FRAMES`] itself, so no other bytes can stand in for them.
#[derive(Clone, Copy, Debug)]
pub struct Device {
    /// Fills a seed from a cryptographically secure generator, or returns `false` when it
    /// can't, which fails the proof instead of proving from a weak seed.
    pub fill_random: fn(seed: &mut [u8]) -> bool,
    /// Empty buffers for BitZ's row-image cache, for up to `bytes` of images. None caches
    /// no images, which is slower.
    pub image_cache_buffers: fn(bytes: usize) -> Vec<Vec<u128>>,
}

/// Frame `index` of [`FRAMES`], or `None` if the file holds no such frame.
fn frame(index: usize) -> Option<&'static [u8]> {
    let word = |at: usize| -> Option<usize> {
        let bytes = FRAMES.get(at..at.checked_add(LENGTH_BYTES)?)?;
        Some(u32::from_le_bytes(bytes.try_into().ok()?) as usize)
    };
    // The lengths follow the count, and the frames follow the lengths.
    let length = |frame: usize| word(LENGTH_BYTES.checked_mul(frame.checked_add(1)?)?);
    let count = word(0)?;
    if index >= count {
        return None;
    }
    let mut start = LENGTH_BYTES.checked_mul(count.checked_add(1)?)?;
    for earlier in 0..index {
        start = start.checked_add(length(earlier)?)?;
    }
    FRAMES.get(start..start.checked_add(length(index)?)?)
}

/// Lends the prover frame `index` of [`FRAMES`]. The prover fails the proof if it is
/// lent none.
fn schedule_frame(index: usize, visit: &mut dyn FnMut(&[u8])) {
    if let Some(frame) = frame(index) {
        visit(frame);
    }
}

/// The digest of a compressed key that [`KEY_BYTES_DIGEST`] pins.
pub(crate) fn key_bytes_digest(zstd: &[u8]) -> blake2b_simd::Hash {
    blake2b_simd::Params::new()
        .hash_length(KEY_BYTES_DIGEST_BYTES)
        .hash(zstd)
}

/// The key switch authorization statement's low-memory key.
pub struct KeySwitchDeviceKey(DeviceKey);

impl fmt::Debug for KeySwitchDeviceKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchDeviceKey").finish_non_exhaustive()
    }
}

impl KeySwitchDeviceKey {
    /// Decodes the bytes of [`KEY`], and rejects any others by their digest before it
    /// parses them.
    pub fn decode(zstd: &[u8]) -> Result<Self, String> {
        // The key carries its relation's digest, so `key_digest` can't tell that the
        // relation beside it is damaged.
        if key_bytes_digest(zstd).as_bytes() != KEY_BYTES_DIGEST {
            return Err("the key's bytes are not the shipped key's".into());
        }
        let mut decoder = ruzstd::decoding::FrameDecoder::new();
        decoder
            .init(zstd)
            .map_err(|err| format!("the key is not one zstd frame: {err:?}"))?;
        // The frame header carries the key's size, about 0.6 MB.
        let mut raw = vec![0; decoder.content_size() as usize];
        let written = decoder
            .decode_all(zstd, &mut raw)
            .map_err(|err| format!("the key's zstd frame does not decode: {err:?}"))?;
        if written != raw.len() {
            return Err("the key's zstd frame is short".into());
        }
        drop(decoder);
        let key =
            DeviceKey::from_bytes(&raw, TRANSCRIPT_DOMAIN).ok_or("the key does not decode")?;
        if key.key_digest() != KEY_DIGEST {
            return Err("the key is not the key switch authorization key".into());
        }
        Ok(Self(key))
    }

    /// Synthesizes the witness that `sk`'s keys and `extra` open their commitment under
    /// `trapdoor`, signing `message`, keeping only the advice the prover reads.
    ///
    /// Any `extra` and `trapdoor` make a witness. A key switch takes its own from
    /// [`Self::synthesize_for_key_switch`].
    pub fn synthesize(
        &self,
        sk: &SpendingKey,
        extra: &KeyCommitmentExtra,
        trapdoor: &KeyCommitmentTrapdoor,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
    ) -> Result<KeySwitchWitness, String> {
        let fvk = FullViewingKey::from(sk);
        let commitment = KeyCommitment::derive(&fvk, extra, trapdoor);
        let instance = instance(&commitment, message);
        let advice = self.0.synthesize(
            &KeySwitchAuth::new(sk, extra, trapdoor),
            &instance_refs(&instance),
        )?;
        // The preimages hold `sk` and the trapdoor, so overwrite them once their bits
        // are taken.
        let mut preimages = preimages(sk, &fvk, extra, trapdoor);
        let bits = PreimageBits(preimage_bits(&preimages));
        for preimage in &mut preimages {
            preimage.as_mut_slice().zeroize();
        }
        Ok(KeySwitchWitness {
            instance,
            bits,
            advice,
        })
    }

    /// Synthesizes the witness of the key switch whose first nullifier is `first`,
    /// signing `message`. Its `extra` is [`KeyCommitmentExtra::for_key_switch`] of
    /// `first`, and its trapdoor is the one that `sk`'s [`TrapdoorSecret`] derives for
    /// it. So the commitment is the one that the paired phone derives from the same
    /// nullifier, and no other key switch shares it.
    ///
    /// `first` must be the nullifier that the device computes from the notes, as
    /// [`JoinSplitNotes::nullifiers`](super::JoinSplitNotes::nullifiers) does, not one
    /// that it is sent.
    pub fn synthesize_for_key_switch(
        &self,
        sk: &SpendingKey,
        first: &Nullifier,
        message: &[u8; KEY_SWITCH_AUTH_MESSAGE_BYTES],
    ) -> Result<KeySwitchWitness, String> {
        let extra = KeyCommitmentExtra::for_key_switch(first);
        let trapdoor = TrapdoorSecret::from_spending_key(sk).trapdoor(&extra);
        self.synthesize(sk, &extra, &trapdoor, message)
    }
}

/// The statement's BLAKE2b input bits, which hold `sk` and the trapdoor.
struct PreimageBits(Vec<bool>);

/// Overwrites the bits.
impl Drop for PreimageBits {
    fn drop(&mut self) {
        self.0.as_mut_slice().zeroize();
    }
}

/// What the prover reads for one proof: the statement's public columns, its BLAKE2b
/// input bits and its advice.
///
/// The input bits are overwritten when the witness is dropped or has proved. The advice
/// holds `sk` too, and Hinoki frees it, like its own working memory, without overwriting
/// it.
pub struct KeySwitchWitness {
    instance: Vec<Vec<Fp>>,
    bits: PreimageBits,
    advice: DeviceAdvice,
}

impl fmt::Debug for KeySwitchWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchWitness").finish_non_exhaustive()
    }
}

impl KeySwitchWitness {
    /// Proves the statement with `key`, taking the proof's randomness and BitZ's
    /// row-image buffers from `device`, and `key`'s schedule frames from [`FRAMES`].
    /// Returns the bytes of a `KeySwitchAuthProof`, a [`ProveError::Retryable`] on a
    /// retryable [`PublicAbort`], or a [`ProveError::Failed`] when `device` has no
    /// randomness to give or another device proof is running.
    ///
    /// Because this method consumes `self` even when it returns
    /// [`ProveError::Retryable`], callers (such as hardware-wallet firmware) must
    /// synthesize a fresh [`KeySwitchWitness`] before retrying.
    pub fn prove(self, key: &KeySwitchDeviceKey, device: Device) -> Result<Vec<u8>, ProveError> {
        let device = hinoki::Device {
            fill_random: device.fill_random,
            image_cache_buffers: device.image_cache_buffers,
            schedule_frame,
        };
        key.0
            .prove_with_device(
                self.advice,
                &instance_refs(&self.instance),
                &self.bits.0,
                device,
            )
            .map(|proof| proof.to_bytes())
    }
}

#[cfg(all(test, feature = "pq-shielded-proofs"))]
mod tests {
    use rand::{
        SeedableRng, TryRng,
        rngs::{StdRng, SysRng},
    };

    use super::*;
    use crate::{
        circuit::{KeySwitchAuthKey, KeySwitchAuthProof},
        pq_shielded::key_switch::authorization::tests::vectors::test_vectors,
    };

    /// A device whose generator is the host's.
    const DEVICE: Device = Device {
        fill_random: |seed| SysRng.try_fill_bytes(seed).is_ok(),
        image_cache_buffers: |_| Vec::new(),
    };

    /// The distance between the bytes of [`KEY`] that the corruption test damages.
    const CORRUPTION_STEP: usize = 4096;

    /// The seed of the generator that the key switch test draws its nullifier from.
    const NULLIFIER_SEED: u64 = 1;

    /// A key with one wrong bit doesn't decode, although most such keys still parse and
    /// carry the statement's digest.
    #[test]
    fn decode_rejects_a_corrupted_key() {
        for index in (0..KEY.len()).step_by(CORRUPTION_STEP) {
            let mut bytes = KEY.to_vec();
            bytes[index] ^= 1;
            assert!(KeySwitchDeviceKey::decode(&bytes).is_err(), "byte {index}");
        }
    }

    /// The prover's frames are the shipped file's, in order: each has the length the
    /// file gives it, together they are all that follows the lengths, and there is none
    /// past the last.
    #[test]
    fn frames_tile_the_shipped_file() {
        let word = |at: usize| {
            u32::from_le_bytes(FRAMES[at..at + LENGTH_BYTES].try_into().unwrap()) as usize
        };
        let count = word(0);
        let frames: Vec<&[u8]> = (0..count).map(|index| frame(index).unwrap()).collect();
        for (index, frame) in frames.iter().enumerate() {
            assert_eq!(
                frame.len(),
                word(LENGTH_BYTES * (1 + index)),
                "frame {index}"
            );
        }
        assert_eq!(frames.concat(), FRAMES[LENGTH_BYTES * (1 + count)..]);
        assert!(frame(count).is_none());
        assert!(frame(usize::MAX).is_none());
    }

    /// The shipped key proves on a device what a phone verifies, with the frames the
    /// prover reads itself, and only with the device's randomness.
    #[test]
    fn shipped_key_proves_what_a_phone_verifies() {
        let vectors = test_vectors();
        let vector = &vectors[0];
        let sk = SpendingKey::from_bytes(vector.sk).unwrap();
        let extra = KeyCommitmentExtra::from_bytes(vector.extra);
        let trapdoor = KeyCommitmentTrapdoor::from_bytes(vector.trapdoor);
        let key = KeySwitchDeviceKey::decode(KEY).unwrap();
        let prove = |device| {
            key.synthesize(&sk, &extra, &trapdoor, &vector.message)
                .map_err(ProveError::Failed)
                .and_then(|witness| witness.prove(&key, device))
        };

        let proof = KeySwitchAuthProof::from_bytes(prove(DEVICE).unwrap());
        let commitment = KeyCommitment::from_bytes(vector.commitment);
        let phone = KeySwitchAuthKey::new().unwrap();
        assert!(phone.verify(&commitment, &vector.message, &proof));

        let without_randomness = Device {
            fill_random: |_| false,
            ..DEVICE
        };
        assert!(prove(without_randomness).is_err());
    }

    /// A key switch's proof opens the commitment that a phone derives from the same
    /// first nullifier, with the viewing key and the trapdoor secret and without `sk`.
    #[test]
    fn key_switch_proves_the_commitment_a_phone_derives() {
        let vectors = test_vectors();
        let vector = &vectors[0];
        let sk = SpendingKey::from_bytes(vector.sk).unwrap();
        let first = Nullifier::dummy(&mut StdRng::seed_from_u64(NULLIFIER_SEED));
        let key = KeySwitchDeviceKey::decode(KEY).unwrap();
        let proof = key
            .synthesize_for_key_switch(&sk, &first, &vector.message)
            .map_err(ProveError::Failed)
            .and_then(|witness| witness.prove(&key, DEVICE))
            .unwrap();

        let secret = TrapdoorSecret::from_bytes(TrapdoorSecret::from_spending_key(&sk).to_bytes());
        let extra = KeyCommitmentExtra::for_key_switch(&first);
        let trapdoor = secret.trapdoor(&extra);
        let commitment = KeyCommitment::derive(&FullViewingKey::from(&sk), &extra, &trapdoor);
        let proof = KeySwitchAuthProof::from_bytes(proof);
        let phone = KeySwitchAuthKey::new().unwrap();
        assert!(phone.verify(&commitment, &vector.message, &proof));
    }
}
