//! Deterministic Bonsai keys and a cache of the signatures made with them.
//!
//! Keys come from `PQ_FUZZ_SEED` (a decimal `u64`, default 0), so a run is reproducible from
//! its seed and its inputs. Signing a full-size Bonsai signature takes about 30 ms, so every
//! signature is cached by key, message and context.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use zpq_blake2_160::{KeyMode, SigningKey};

pub const KEY_COUNT: usize = 4;

pub fn seed() -> u64 {
    static SEED: OnceLock<u64> = OnceLock::new();
    *SEED.get_or_init(|| {
        std::env::var("PQ_FUZZ_SEED")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(0)
    })
}

/// 32 bytes derived from the seed and a label, for keys and fixed digests.
pub fn derive(label: &[u8]) -> [u8; 64] {
    let mut data = seed().to_le_bytes().to_vec();
    data.extend_from_slice(label);
    blake2b_simd::Params::new()
        .hash_length(64)
        .personal(b"ZakuraPqFuzzSeed")
        .hash(&data)
        .as_bytes()
        .try_into()
        .unwrap()
}

struct Keys {
    signing: Vec<SigningKey>,
    public: Vec<[u8; 40]>,
}

fn keys() -> &'static Keys {
    static KEYS: OnceLock<Keys> = OnceLock::new();
    KEYS.get_or_init(|| {
        let signing: Vec<_> = (0..KEY_COUNT)
            .map(|i| {
                let mut bytes = derive(&[b'k', i as u8]);
                let (secret, rest) = bytes.split_at_mut(40);
                SigningKey::from_seed(
                    KeyMode::Regular,
                    secret.try_into().unwrap(),
                    rest[..20].try_into().unwrap(),
                )
            })
            .collect();
        let public = signing.iter().map(SigningKey::public_key).collect();
        Keys { signing, public }
    })
}

pub fn public_key(index: usize) -> [u8; 40] {
    keys().public[index % KEY_COUNT]
}

type CacheKey = (usize, Vec<u8>, Vec<u8>);

const CACHE_LIMIT: usize = 2048;

/// Key `index`'s signature of `message` under `context`.
pub fn sign(index: usize, message: &[u8], context: &[u8]) -> Vec<u8> {
    static CACHE: OnceLock<Mutex<HashMap<CacheKey, Vec<u8>>>> = OnceLock::new();
    let index = index % KEY_COUNT;
    let cache = CACHE.get_or_init(Default::default);
    let key = (index, message.to_vec(), context.to_vec());
    if let Some(sig) = cache.lock().unwrap().get(&key) {
        return sig.clone();
    }
    let sig = keys().signing[index]
        .sign(message, context)
        .expect("a context of six bytes or none")
        .to_vec();
    let mut cache = cache.lock().unwrap();
    if cache.len() >= CACHE_LIMIT {
        cache.clear();
    }
    cache.insert(key, sig.clone());
    sig
}
