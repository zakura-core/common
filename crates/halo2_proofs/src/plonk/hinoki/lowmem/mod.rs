//! A small-space Hinoki prover for devices with a few megabytes of RAM.
//!
//! [`DeviceKey`] keeps only what the prover needs and regenerates the rest,
//! and its proofs are byte-identical to [`HinokiKey`]'s given the same
//! randomness, so the unmodified verifier accepts them.

pub(in crate::plonk::hinoki) mod compact;
pub(in crate::plonk::hinoki) use compact::CompactBinary;

use pasta_curves::pallas::Base as Fp;

#[cfg(not(hinoki_device))]
use crate::plonk::Circuit;

use super::{HinokiKey, HinokiProof, binary_field::F128};

thread_local! {
    static LOWMEM: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether the current thread is proving with a [`DeviceKey`].
pub(in crate::plonk::hinoki) fn active() -> bool {
    LOWMEM.with(|flag| flag.get())
}

/// Keeps this thread proving in low memory until dropped, then restores the
/// previous mode, so a panic can't leave the flag set for later proofs on
/// the thread.
pub(in crate::plonk::hinoki) struct LowMemory(bool);

impl LowMemory {
    /// Switches this thread to low-memory proving.
    fn enter() -> Self {
        Self(LOWMEM.with(|flag| flag.replace(true)))
    }

    /// Switches this thread to stock proving.
    pub(in crate::plonk::hinoki) fn leave() -> Self {
        Self(LOWMEM.with(|flag| flag.replace(false)))
    }
}

impl Drop for LowMemory {
    /// Restores the mode from before [`LowMemory::enter`].
    fn drop(&mut self) {
        LOWMEM.with(|flag| flag.set(self.0));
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
        let evicted = std::mem::replace(&mut self.cache_values[line], value);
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
        let keys = std::mem::replace(&mut self.keys, vec![Self::EMPTY; size]);
        let values = std::mem::replace(&mut self.values, vec![F128::ZERO; size]);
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
            let key = std::mem::replace(&mut self.cache_keys[line], Self::EMPTY);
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
#[cfg(any(feature = "device-key", hinoki_device))]
const DEVICE_KEY_VERSION: u8 = 1;

/// The prover's key in device form.
pub struct DeviceKey {
    key: HinokiKey,
}

impl std::fmt::Debug for DeviceKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DeviceKey").finish_non_exhaustive()
    }
}

#[cfg(all(feature = "device-key", not(hinoki_device)))]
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
    #[cfg(not(hinoki_device))]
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
    #[cfg(not(hinoki_device))]
    pub fn witness_tape<C: Circuit<Fp>>(
        &self,
        circuit: &C,
        instance: &[&[Fp]],
        inputs: &[bool],
    ) -> Result<Vec<Fp>, String> {
        let advice = self.key.circuit_advice(circuit, instance)?;
        let tape = std::cell::RefCell::new(Vec::new());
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
    pub fn prove_with_tape(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        tape: Vec<Fp>,
    ) -> Result<HinokiProof, String> {
        if tape.len() != self.key.relation.advice_cells().count() {
            return Err("advice tape length differs from the key's advice reads".into());
        }
        let next = std::cell::Cell::new(0);
        let _mode = LowMemory::enter();
        self.key.prove_with_advice(instance, inputs, move |_| {
            let value = tape[next.get()];
            next.set(next.get() + 1);
            value
        })
    }

    /// The key as `DeviceKey::from_bytes` reads it: in postcard, the format
    /// version, the transcript domain the key binds with its length, and the
    /// key.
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

    /// The transcript domain the key's proofs bind.
    pub fn domain(&self) -> &'static [u8] {
        self.key.domain
    }

    /// Read a key [`DeviceKey::to_bytes`] wrote for the transcript domain
    /// `domain`. Returns `None` if the format version differs, the stored
    /// domain isn't `domain`, the key doesn't parse or bytes remain after it.
    ///
    /// These checks catch a mismatched or truncated key, not a malicious one.
    /// A device must authenticate the bytes first, for example by checking a
    /// digest pinned in its firmware.
    #[cfg(any(hinoki_device, all(test, feature = "device-key")))]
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
        #[cfg(not(hinoki_device))]
        {
            let relation = &key.relation;
            key.advice_selection = crate::plonk::prover::witness::AdviceSelection::new(
                relation.rows,
                relation.advice_len,
                relation.advice_cells(),
            );
        }
        Some(Self { key })
    }
}

#[cfg(test)]
mod tests {
    use super::{F128, LiveMap, compact::DERIVED};
    use std::collections::BTreeMap;

    /// Distinct key indices the model test draws, so adds and takes meet.
    /// A key and its derived-tagged copy share a home bucket.
    const KEY_INDICES: u64 = 48;
    /// One operation in this many is a take, the rest are adds.
    const TAKE_ONE_IN: u64 = 4;
    /// Operations per table in the model test.
    const OPERATIONS: usize = 20_000;
    /// Peaks the test sizes tables for, from one bucket to four, so they grow.
    const PEAKS: usize = 4;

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
