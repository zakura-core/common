//! A small-space Hinoki prover for devices with a few megabytes of RAM.
//!
//! [`DeviceKey`] keeps only what the prover needs and regenerates the rest,
//! and its proofs are byte-identical to [`HinokiKey`]'s given the same
//! randomness, so the unmodified verifier accepts them.
//!
//! A device proves with [`DeviceKey::prove_with_device`], which takes the
//! proof's randomness, memory for BitZ's row-image cache and the key's
//! schedule frames from a [`Device`]. Without `std` that is the only
//! randomness, and a 32-bit Arm build also links the field products from
//! its firmware (see `binary_field`).

pub(in crate::plonk::hinoki) mod compact;
pub(in crate::plonk::hinoki) use compact::CompactBinary;

use alloc::{string::String, vec, vec::Vec};
#[cfg(feature = "device-prover")]
use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;

#[cfg(any(feature = "std", feature = "device-prover"))]
use crate::plonk::Circuit;
#[cfg(feature = "device-prover")]
use crate::plonk::witness::AdviceSelection;

use super::{HinokiKey, HinokiProof, binary_field::F128};

/// What a device lends a [`DeviceKey`] proof.
#[cfg(feature = "device-prover")]
#[derive(Clone, Copy, Debug)]
pub struct Device {
    /// Fills a seed from a cryptographically secure generator, or returns
    /// `false` when it can't, which fails the proof instead of proving from
    /// a weak seed. The prover hashes each seed with the witness, so a
    /// generator that fails without saying so doesn't expose the masks. That
    /// protects only a witness too large to guess.
    pub fill_random: fn(seed: &mut [u8]) -> bool,
    /// Empty buffers for BitZ's row-image cache, for up to `bytes` of images.
    /// None caches no images, which is slower and saves memory only in BitZ,
    /// not in the ring switch after it.
    pub image_cache_buffers: fn(bytes: usize) -> Vec<Vec<u128>>,
    /// Calls `visit` with frame `index` of the frames that
    /// [`DeviceKey::into_bytes_and_frames`] moved out of the key, for a key
    /// without them. The device must authenticate them, as it does the key.
    #[allow(clippy::type_complexity)]
    pub schedule_frame: fn(index: usize, visit: &mut dyn FnMut(&[u8])),
}

/// How the current thread proves. Without `std` there is one mode for the
/// whole program, so such a build proves one proof at a time.
#[derive(Clone, Copy)]
struct Mode {
    lowmem: bool,
    #[cfg(feature = "device-prover")]
    device: Option<DeviceProof>,
}

/// The device a proof runs on, and the state of the proof's seeds.
#[cfg(feature = "device-prover")]
#[derive(Clone, Copy)]
struct DeviceProof {
    device: Device,
    /// [`DeviceKey::seed_key`] of the proof.
    seed_key: [u8; 32],
    /// Seeds drawn so far.
    draws: u64,
}

impl Mode {
    const STOCK: Self = Self {
        lowmem: false,
        #[cfg(feature = "device-prover")]
        device: None,
    };
}

#[cfg(feature = "std")]
thread_local! {
    static MODE: core::cell::Cell<Mode> = const { core::cell::Cell::new(Mode::STOCK) };
}

#[cfg(feature = "std")]
fn mode() -> Mode {
    MODE.with(|mode| mode.get())
}

/// Sets the mode and returns the one it replaces.
#[cfg(feature = "std")]
fn replace_mode(next: Mode) -> Mode {
    MODE.with(|mode| mode.replace(next))
}

#[cfg(not(feature = "std"))]
static MODE: spin::Mutex<Mode> = spin::Mutex::new(Mode::STOCK);

#[cfg(not(feature = "std"))]
fn mode() -> Mode {
    *MODE.lock()
}

/// Sets the mode and returns the one it replaces.
#[cfg(not(feature = "std"))]
fn replace_mode(next: Mode) -> Mode {
    core::mem::replace(&mut *MODE.lock(), next)
}

/// Whether the current thread is proving with a [`DeviceKey`].
pub(in crate::plonk::hinoki) fn active() -> bool {
    mode().lowmem
}

/// The device the current thread proves for, if any.
#[cfg(feature = "device-prover")]
pub(in crate::plonk::hinoki) fn device() -> Option<Device> {
    mode().device.map(|proof| proof.device)
}

/// The next seed of this thread's device proof: the device's `random` bytes
/// and the draw's index, hashed under the proof's seed key. The proof
/// publishes one of its seeds, so without the hash a generator that repeats
/// itself would publish the seeds of the masks too.
#[cfg(feature = "device-prover")]
pub(in crate::plonk::hinoki) fn device_seed(random: &[u8; 32]) -> [u8; 32] {
    let mut mode = mode();
    let proof = mode.device.as_mut().expect("a device proof draws seeds");
    let seed = blake3::Hasher::new_keyed(&proof.seed_key)
        .update(&proof.draws.to_le_bytes())
        .update(random)
        .finalize();
    proof.draws += 1;
    replace_mode(mode);
    *seed.as_bytes()
}

/// Keeps this thread proving in low memory until dropped, then restores the
/// previous mode, so a panic can't leave the mode set for later proofs on
/// the thread.
pub(in crate::plonk::hinoki) struct LowMemory(Mode);

impl LowMemory {
    /// Switches this thread to low-memory proving.
    fn enter() -> Self {
        Self(replace_mode(Mode {
            lowmem: true,
            ..Mode::STOCK
        }))
    }

    /// Switches this thread to low-memory proving with what `device` lends,
    /// and with seeds hashed under `seed_key`.
    #[cfg(feature = "device-prover")]
    fn enter_device(device: Device, seed_key: [u8; 32]) -> Self {
        Self(replace_mode(Mode {
            lowmem: true,
            device: Some(DeviceProof {
                device,
                seed_key,
                draws: 0,
            }),
        }))
    }

    /// Switches this thread to stock proving.
    pub(in crate::plonk::hinoki) fn leave() -> Self {
        Self(replace_mode(Mode::STOCK))
    }
}

impl Drop for LowMemory {
    /// Restores the mode from before [`LowMemory::enter`].
    fn drop(&mut self) {
        replace_mode(self.0);
    }
}

/// [`LiveMap`] grows when more than `MAX_LOAD_NUMERATOR /
/// MAX_LOAD_DENOMINATOR` of its buckets hold keys, which keeps its probe runs
/// short.
const MAX_LOAD_NUMERATOR: usize = 3;
/// See [`MAX_LOAD_NUMERATOR`].
const MAX_LOAD_DENOMINATOR: usize = 4;
/// Lines in [`LiveMap`]'s cache.
const CACHE_LINES: usize = 256;

/// Field accumulators for the slots and derived wires that are live during a
/// reverse walk, in an open-addressed table with backward-shift deletion.
///
/// A small direct-mapped cache sits in front of the table. It is held inline,
/// so on a device it lives on the on-chip stack while the table is in PSRAM,
/// and it takes about a third of the binding proof's adds. A key's sum can be
/// split between the cache and the table.
pub(in crate::plonk::hinoki) struct LiveMap {
    keys: Vec<u32>,
    values: Vec<F128>,
    len: usize,
    cache_keys: [u32; CACHE_LINES],
    cache_values: [F128; CACHE_LINES],
}

impl LiveMap {
    const EMPTY: u32 = u32::MAX;

    /// An empty table with the fewest buckets that hold `peak` keys under the
    /// load limit. It grows if a walk holds more.
    pub(in crate::plonk::hinoki) fn new(peak: usize) -> Self {
        let buckets = (peak * MAX_LOAD_DENOMINATOR)
            .div_ceil(MAX_LOAD_NUMERATOR)
            .next_power_of_two();
        Self {
            keys: vec![Self::EMPTY; buckets],
            values: vec![F128::ZERO; buckets],
            len: 0,
            cache_keys: [Self::EMPTY; CACHE_LINES],
            cache_values: [F128::ZERO; CACHE_LINES],
        }
    }

    #[inline]
    fn line(key: u32) -> usize {
        (key ^ key >> 16) as usize & (CACHE_LINES - 1)
    }

    #[inline]
    fn home(&self, key: u32) -> usize {
        (key.wrapping_mul(0x9E37_79B1) as usize) & (self.keys.len() - 1)
    }

    /// Add `value` to the accumulator for `key`.
    #[inline]
    pub(in crate::plonk::hinoki) fn add(&mut self, key: u32, value: F128) {
        let line = Self::line(key);
        let cached = self.cache_keys[line];
        if cached == key {
            self.cache_values[line] += value;
            return;
        }
        let evicted = core::mem::replace(&mut self.cache_values[line], value);
        self.cache_keys[line] = key;
        if cached != Self::EMPTY {
            self.table_add(cached, evicted);
        }
    }

    /// Add `value` to `key`'s entry in the table.
    fn table_add(&mut self, key: u32, value: F128) {
        let mask = self.keys.len() - 1;
        let mut i = self.home(key);
        loop {
            let k = self.keys[i];
            if k == key {
                self.values[i] += value;
                return;
            }
            if k == Self::EMPTY {
                self.keys[i] = key;
                self.values[i] = value;
                self.len += 1;
                if MAX_LOAD_DENOMINATOR * self.len > MAX_LOAD_NUMERATOR * self.keys.len() {
                    self.grow();
                }
                return;
            }
            i = (i + 1) & mask;
        }
    }

    /// Doubles the buckets and reinserts every key.
    fn grow(&mut self) {
        let size = 2 * self.keys.len();
        let keys = core::mem::replace(&mut self.keys, vec![Self::EMPTY; size]);
        let values = core::mem::replace(&mut self.values, vec![F128::ZERO; size]);
        self.len = 0;
        for (k, v) in keys.into_iter().zip(values) {
            if k != Self::EMPTY {
                self.table_add(k, v);
            }
        }
    }

    /// Remove and return the accumulator for `key`, or zero.
    #[inline]
    pub(in crate::plonk::hinoki) fn take(&mut self, key: u32) -> F128 {
        let line = Self::line(key);
        let mut value = F128::ZERO;
        if self.cache_keys[line] == key {
            self.cache_keys[line] = Self::EMPTY;
            value = self.cache_values[line];
        }
        value + self.table_take(key)
    }

    /// Remove and return `key`'s entry in the table, or zero.
    fn table_take(&mut self, key: u32) -> F128 {
        let mask = self.keys.len() - 1;
        let mut i = self.home(key);
        loop {
            let k = self.keys[i];
            if k == Self::EMPTY {
                return F128::ZERO;
            }
            if k == key {
                break;
            }
            i = (i + 1) & mask;
        }
        let value = self.values[i];
        self.len -= 1;
        // Shift later members of the probe run back into the hole.
        let mut hole = i;
        let mut j = i;
        loop {
            j = (j + 1) & mask;
            let k = self.keys[j];
            if k == Self::EMPTY {
                break;
            }
            let home = self.home(k);
            let distance_hole = hole.wrapping_sub(home) & mask;
            let distance_j = j.wrapping_sub(home) & mask;
            if distance_hole <= distance_j {
                self.keys[hole] = k;
                self.values[hole] = self.values[j];
                hole = j;
            }
        }
        self.keys[hole] = Self::EMPTY;
        value
    }

    /// Remove every remaining entry, visiting each key once.
    pub(in crate::plonk::hinoki) fn drain(&mut self, mut visit: impl FnMut(u32, F128)) {
        for line in 0..CACHE_LINES {
            let key = core::mem::replace(&mut self.cache_keys[line], Self::EMPTY);
            if key != Self::EMPTY {
                self.table_add(key, self.cache_values[line]);
            }
        }
        for (k, v) in self.keys.iter_mut().zip(&self.values) {
            if *k != Self::EMPTY {
                visit(*k, *v);
                *k = Self::EMPTY;
            }
        }
        self.len = 0;
    }
}

/// The format version [`DeviceKey::to_bytes`] writes first. A device reads
/// only keys of its own version.
#[cfg(any(feature = "device-key", feature = "device-prover"))]
const DEVICE_KEY_VERSION: u8 = 1;

/// The prover's key in device form.
pub struct DeviceKey {
    key: HinokiKey,
}

impl core::fmt::Debug for DeviceKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DeviceKey").finish_non_exhaustive()
    }
}

#[cfg(feature = "device-key")]
impl HinokiKey {
    /// Convert a compiled key into its device form.
    pub fn into_device(self) -> DeviceKey {
        let mut key = self;
        key.relation.binary.compact();
        DeviceKey { key }
    }
}

impl DeviceKey {
    /// Prove as [`HinokiKey::prove_circuit_with_binary`] does, in small space.
    #[cfg(feature = "std")]
    pub fn prove_circuit_with_binary<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<HinokiProof, String> {
        let _mode = LowMemory::enter();
        self.key
            .prove_circuit_with_binary(circuit, instance, inputs)
    }

    /// The advice values the prover reads for this circuit, in the order it
    /// reads them, so a device without the circuit's synthesizer can prove
    /// from them with [`DeviceKey::prove_with_tape`].
    #[cfg(feature = "std")]
    pub fn witness_tape<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<Vec<Fp>, String> {
        let advice = self
            .key
            .circuit_advice(circuit, instance, &self.key.advice_selection)?;
        let tape = core::cell::RefCell::new(Vec::new());
        self.key
            .relation
            .witness_from_advice(instance, inputs, |cell| {
                let value = advice[self
                    .key
                    .advice_selection
                    .rank(cell)
                    .expect("compiled advice read")];
                tape.borrow_mut().push(value);
                value
            })?;
        Ok(tape.into_inner())
    }

    /// Prove from a [`DeviceKey::witness_tape`]. The proof is the one
    /// [`DeviceKey::prove_circuit_with_binary`] makes with the same randomness.
    /// A tape with more or fewer values than the key reads is an error.
    #[cfg(feature = "std")]
    pub fn prove_with_tape(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        tape: Vec<Fp>,
    ) -> Result<HinokiProof, String> {
        if tape.len() != self.key.relation.advice_cells().count() {
            return Err("advice tape length differs from the key's advice reads".into());
        }
        let next = core::cell::Cell::new(0);
        let _mode = LowMemory::enter();
        self.key.prove_with_advice(instance, inputs, move |_| {
            let value = tape[next.get()];
            next.set(next.get() + 1);
            value
        })
    }

    /// The key as `DeviceKey::from_bytes` reads it: in postcard, the format
    /// version, the transcript domain the key binds with its length, and the
    /// key. [`DeviceKey::into_bytes_and_frames`] writes it with the schedule
    /// frames apart.
    ///
    /// `from_bytes` checks the version and the domain and that nothing follows
    /// the key. That catches a mismatched or truncated key, not a malicious
    /// one, so a device must authenticate the bytes, for example by checking a
    /// digest pinned in its firmware.
    #[cfg(feature = "device-key")]
    pub fn to_bytes(&self) -> Vec<u8> {
        postcard::to_allocvec(&(DEVICE_KEY_VERSION, self.key.domain, &self.key))
            .expect("the key serializes")
    }

    /// Splits the key into the bytes [`DeviceKey::to_bytes`] writes, with the
    /// binary schedule's zstd frames moved out, and those frames in the form
    /// a device build reads them back in from: the frame count, each frame's
    /// length and the frames, lengths as little-endian `u32`. A device build
    /// takes the frames from its own store rather than the key, so it can
    /// drop them while the prover isn't walking the schedule. The key is
    /// consumed, since it can't prove without its frames.
    ///
    /// A device must authenticate the frames as well as the key bytes, for
    /// example by checking a digest pinned in its firmware, since nothing in
    /// the prover tells a malicious frame from a genuine one.
    #[cfg(feature = "device-key")]
    pub fn into_bytes_and_frames(mut self) -> (Vec<u8>, Vec<u8>) {
        let frames = self
            .key
            .relation
            .binary
            .compact
            .as_mut()
            .expect("a device key's schedule is compact")
            .take_frames();
        (self.to_bytes(), frames)
    }

    /// The transcript domain the key's proofs bind.
    pub fn domain(&self) -> &'static [u8] {
        self.key.domain
    }

    /// [`HinokiKey::key_digest`], which a device checks against the digest
    /// it pins.
    pub fn key_digest(&self) -> [u8; 32] {
        self.key.key_digest()
    }

    /// Synthesizes `circuit`'s advice for `instance`, keeping only the cells
    /// the prover reads, as [`DeviceKey::prove_circuit_with_binary`] does
    /// before it proves.
    #[cfg(feature = "device-prover")]
    pub fn synthesize<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
    ) -> Result<DeviceAdvice, String> {
        let relation = &self.key.relation;
        let selection =
            AdviceSelection::new(relation.rows, relation.advice_len, relation.advice_cells());
        let values = self.key.circuit_advice(circuit, instance, &selection)?;
        Ok(DeviceAdvice { selection, values })
    }

    /// Proves from [`DeviceKey::synthesize`]'s advice with what `device`
    /// lends the prover. The proof is the one
    /// [`DeviceKey::prove_circuit_with_binary`] makes from the same seeds.
    /// The advice goes once the prover has built its witness.
    #[cfg(feature = "device-prover")]
    pub fn prove_with_device(
        &self,
        advice: DeviceAdvice,
        instance: &[&[Fp]],
        inputs: &[bool],
        device: Device,
    ) -> Result<HinokiProof, String> {
        let DeviceAdvice { selection, values } = advice;
        let _mode = LowMemory::enter_device(device, self.seed_key(&values, instance, inputs));
        self.key.prove_with_advice(instance, inputs, move |cell| {
            values[selection.rank(cell).expect("compiled advice read")]
        })
    }

    /// The secret key that hashes a device proof's seeds. It covers all that
    /// the proof depends on besides them, since two proofs that shared seeds
    /// but differed elsewhere would reveal their masks.
    #[cfg(feature = "device-prover")]
    fn seed_key(&self, advice: &[Fp], instance: &[&[Fp]], inputs: &[bool]) -> [u8; 32] {
        let mut hasher = blake3::Hasher::new_derive_key("zcash/halo2-hinoki/device-seed/v1");
        hasher.update(&self.key_digest());
        for column in instance.iter().chain([&advice]) {
            hasher.update(&(column.len() as u64).to_le_bytes());
            for value in *column {
                hasher.update(&value.to_repr());
            }
        }
        for &input in inputs {
            hasher.update(&[u8::from(input)]);
        }
        *hasher.finalize().as_bytes()
    }

    /// Read a key [`DeviceKey::to_bytes`] wrote for the transcript domain
    /// `domain`. Returns `None` if the format version differs, the stored
    /// domain isn't `domain`, the key doesn't parse or bytes remain after it.
    ///
    /// These checks catch a mismatched or truncated key, not a malicious one.
    /// A device must authenticate the bytes first, for example by checking a
    /// digest pinned in its firmware.
    #[cfg(any(feature = "device-prover", all(test, feature = "device-key")))]
    pub fn from_bytes(bytes: &[u8], domain: &'static [u8]) -> Option<Self> {
        let (&version, rest) = bytes.split_first()?;
        if version != DEVICE_KEY_VERSION {
            return None;
        }
        let (stored, rest): (&[u8], _) = postcard::take_from_bytes(rest).ok()?;
        if stored != domain {
            return None;
        }
        let (mut key, rest): (HinokiKey, _) = postcard::take_from_bytes(rest).ok()?;
        if !rest.is_empty() {
            return None;
        }
        key.domain = domain;
        // Proving from a circuit needs the selection, which the bytes leave out.
        #[cfg(feature = "std")]
        {
            let relation = &key.relation;
            key.advice_selection = crate::plonk::witness::AdviceSelection::new(
                relation.rows,
                relation.advice_len,
                relation.advice_cells(),
            );
        }
        Some(Self { key })
    }
}

/// A circuit's advice as [`DeviceKey::synthesize`] keeps it: only the cells
/// the prover reads.
#[cfg(feature = "device-prover")]
pub struct DeviceAdvice {
    selection: AdviceSelection,
    values: Vec<Fp>,
}

#[cfg(feature = "device-prover")]
impl core::fmt::Debug for DeviceAdvice {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DeviceAdvice").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "device-prover")]
    use super::{Device, LowMemory, device_seed};
    use super::{F128, LiveMap, compact::DERIVED};
    use alloc::collections::BTreeMap;

    /// Distinct key indices the model test draws, so adds and takes meet.
    /// A key and its derived-tagged copy share a home bucket.
    const KEY_INDICES: u64 = 48;
    /// One operation in this many is a take, the rest are adds.
    const TAKE_ONE_IN: u64 = 4;
    /// Operations per table in the model test.
    const OPERATIONS: usize = 20_000;
    /// Peaks the test sizes tables for, from one bucket to four, so they grow.
    const PEAKS: usize = 4;

    // A generator that repeats itself gives a proof distinct seeds, and other
    // seeds to a proof with another key.
    #[cfg(feature = "device-prover")]
    #[test]
    fn device_seeds_are_distinct_under_a_stuck_generator() {
        const DEVICE: Device = Device {
            fill_random: |_| false,
            image_cache_buffers: |_| Vec::new(),
            schedule_frame: |_, _| (),
        };
        let seeds = [[1; 32], [2; 32]].map(|key| {
            let _mode = LowMemory::enter_device(DEVICE, key);
            [device_seed(&[0; 32]), device_seed(&[0; 32])]
        });
        let distinct: alloc::collections::BTreeSet<_> = seeds.as_flattened().iter().collect();
        assert_eq!(distinct.len(), seeds.as_flattened().len());
    }

    // Random adds and takes, then a drain, give each key the sum a plain map
    // keeps for it, and the drain visits each key once.
    #[test]
    fn live_map_matches_a_model() {
        // A xorshift64 sequence.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for peak in 0..PEAKS {
            let mut map = LiveMap::new(peak);
            let mut model = BTreeMap::new();
            for _ in 0..OPERATIONS {
                let index = (next() % KEY_INDICES) as u32;
                let tag = if next() & 1 == 1 { DERIVED } else { 0 };
                let key = index | tag;
                if next() % TAKE_ONE_IN == 0 {
                    assert_eq!(map.take(key), model.remove(&key).unwrap_or(F128::ZERO));
                } else {
                    let bits = (u128::from(next()) << u64::BITS) | u128::from(next());
                    map.add(key, F128::from_bits(bits));
                    *model.entry(key).or_insert(F128::ZERO) += F128::from_bits(bits);
                }
            }
            let mut drained = BTreeMap::new();
            map.drain(|key, value| assert!(drained.insert(key, value).is_none()));
            assert_eq!(drained, model);
        }
    }
}
