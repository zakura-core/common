//! The key switch authorization prover a hardware wallet runs, without `std`.
//!
//! The device synthesizes the statement's witness from `sk` with the circuit a phone
//! proves, then proves it with Hinoki's low-memory prover from [`KEY`] and [`FRAMES`].
//! The proof is the one `KeySwitchAuthKey::prove` makes under the same randomness, so a
//! phone checks it with `KeySwitchAuthKey::verify`.

use alloc::{format, string::String, vec, vec::Vec};
use core::fmt;

use crate::backend::pasta_curves::pallas::Base as Fp;
pub use hinoki::Device;
use hinoki::{DeviceAdvice, DeviceKey};

use super::{
    super::statement::{
        KEY_DIGEST, KEY_SWITCH_AUTH_MESSAGE_BYTES, KeySwitchAuth, TRANSCRIPT_DOMAIN, instance,
        instance_refs, preimage_bits, preimages,
    },
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor,
};
use crate::keys::{FullViewingKey, SpendingKey};

/// The statement's low-memory key without its binary schedule's frames, postcard then
/// zstd. The key switch authorization tests check it against the statement and write
/// it again when `ORCHARD_CIRCUIT_TEST_GENERATE_NEW_PROOF` is set.
pub const KEY: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_device_key_ironwood_key_switch_authorization.zst"
);

/// The BLAKE2b-256 digest of [`KEY`], which the tests write with it.
const KEY_BYTES_DIGEST: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_device_key_digest_ironwood_key_switch_authorization"
);

/// The schedule frames that [`KEY`] leaves out, which a [`Device`] lends the prover:
/// the frame count, each frame's length and the frames, lengths as little-endian `u32`.
/// The tests pin and write them with [`KEY`].
pub const FRAMES: &[u8] = include_bytes!(
    "../../../../../circuit_data/circuit_device_frames_ironwood_key_switch_authorization.bin"
);

/// The digest of a compressed key that [`KEY_BYTES_DIGEST`] pins.
pub(crate) fn key_bytes_digest(zstd: &[u8]) -> blake2b_simd::Hash {
    blake2b_simd::Params::new()
        .hash_length(KEY_BYTES_DIGEST.len())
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
        Ok(KeySwitchWitness {
            instance,
            bits: preimage_bits(&preimages(sk, &fvk, extra, trapdoor)),
            advice,
        })
    }
}

/// What the prover reads for one proof: the statement's public columns, its BLAKE2b
/// input bits and its advice.
pub struct KeySwitchWitness {
    instance: Vec<Vec<Fp>>,
    bits: Vec<bool>,
    advice: DeviceAdvice,
}

impl fmt::Debug for KeySwitchWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeySwitchWitness").finish_non_exhaustive()
    }
}

impl KeySwitchWitness {
    /// Proves the statement with `key`, taking the proof's randomness, BitZ's row-image
    /// buffers and `key`'s schedule frames from `device`. Returns the bytes of a
    /// `KeySwitchAuthProof`, or an error when `device` has no randomness to give or
    /// doesn't lend a frame back, or another device proof is running.
    pub fn prove(self, key: &KeySwitchDeviceKey, device: Device) -> Result<Vec<u8>, String> {
        key.0
            .prove_with_device(
                self.advice,
                &instance_refs(&self.instance),
                &self.bits,
                device,
            )
            .map(|proof| proof.to_bytes())
    }
}

#[cfg(all(test, feature = "recovery-circuit"))]
mod tests {
    use rand::{TryRng, rngs::SysRng};

    use super::*;
    use crate::{
        circuit::{KeySwitchAuthKey, KeySwitchAuthProof},
        recovery::key_switch::authorization::tests::vectors::test_vectors,
    };

    /// The byte length of each length word in [`FRAMES`].
    const LENGTH_BYTES: usize = size_of::<u32>();

    /// Lends frame `index` of [`FRAMES`].
    fn schedule_frame(index: usize, visit: &mut dyn FnMut(&[u8])) {
        let word = |at: usize| {
            u32::from_le_bytes(FRAMES[at..at + LENGTH_BYTES].try_into().unwrap()) as usize
        };
        let length = |frame: usize| word(LENGTH_BYTES * (1 + frame));
        let start = LENGTH_BYTES * (1 + word(0)) + (0..index).map(length).sum::<usize>();
        visit(&FRAMES[start..start + length(index)]);
    }

    /// A device whose generator is the host's.
    const DEVICE: Device = Device {
        fill_random: |seed| SysRng.try_fill_bytes(seed).is_ok(),
        image_cache_buffers: |_| Vec::new(),
        schedule_frame,
    };

    /// The distance between the bytes of [`KEY`] that the corruption test damages.
    const CORRUPTION_STEP: usize = 4096;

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

    /// The shipped key proves on a device what a phone verifies, and only with the
    /// device's randomness and the schedule frames.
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
        let without_frames = Device {
            schedule_frame: |_, _| (),
            ..DEVICE
        };
        assert!(prove(without_frames).is_err());
    }
}
