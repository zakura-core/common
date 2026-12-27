//! # orchard
//!
//! ## Nomenclature
//!
//! All types in the `orchard` crate, unless otherwise specified, are Orchard-specific
//! types. For example, [`Address`] is documented as being a shielded payment address; we
//! implicitly mean it is an Orchard payment address (as opposed to e.g. a Sapling payment
//! address, which is also shielded).
//!
//! ## Backend selection
//!
//! `backend-halo2` (enabled by default) and `backend-sensei` each select a
//! complete cryptographic implementation. Builds with defaults disabled must
//! select one explicitly, and a build that selects no backend or both fails
//! to compile with a diagnostic naming the available selections.
//!
//! Backend features are mutually exclusive, and the selection is resolved
//! once for the final artifact. Cargo unifies features across every
//! dependant, so a library that hard-enabled a backend would force it on the
//! whole build; the workspace crates that depend on this one (`zakura-keys`,
//! `zakura-primitives`, `zakura-proofs`) instead forward both selections
//! through features of their own, with `backend-halo2` enabled by default.
//! An application selecting `backend-sensei` disables default features along
//! that chain and selects the backend, plus the capabilities it needs, at
//! each crate. `--all-features` is unsupported because the backends conflict.
//!
//! ## Proof capabilities
//!
//! `prover` and `verifier` independently enable proof creation and
//! verification; `circuit` enables both. Protocol primitives also work
//! without `std`. Circuit synthesis and arithmetic representations are
//! private implementation details.
//!
//! The two features split the API, not the dependency footprint: both enable
//! `std` and the selected backend's circuit dependencies, and a verifier-only
//! build still synthesizes the circuit shape to derive its verifying key.
//! Choose them to limit what a crate can do, not to shrink its build.
//!
//! ## ZIP 32 addresses
//!
//! The default-enabled `zip32-addresses` feature provides indexed address
//! generation and diversifier-index recovery using FF1. Consumers that disable
//! default features must enable it explicitly to use these wallet APIs. Direct
//! address construction from diversifiers and note decryption
//! remain available without it.
//!

#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]
// Temporary until we have more of the crate implemented.
#![allow(dead_code)]
// Catch documentation errors caused by code changes.
#![deny(rustdoc::broken_intra_doc_links)]
#![deny(missing_debug_implementations)]
#![deny(missing_docs)]
#![forbid(unsafe_code)]

#[macro_use]
extern crate alloc;

#[cfg(feature = "std")]
extern crate std;

use alloc::vec::Vec;

#[cfg(all(feature = "backend-halo2", feature = "backend-sensei"))]
compile_error!(
    "select exactly one Orchard backend; disable default features to select backend-sensei"
);
#[cfg(not(any(feature = "backend-halo2", feature = "backend-sensei")))]
compile_error!("select an Orchard backend: backend-halo2 or backend-sensei");

mod action;
mod closed_pool;
pub use closed_pool::ClosedPoolStatement;
mod address;
mod backend;
pub mod builder;
pub mod bundle;
#[cfg(any(feature = "prover", feature = "verifier"))]
pub mod circuit;
#[cfg_attr(feature = "backend-halo2", path = "backend/halo2/constants.rs")]
#[cfg_attr(feature = "backend-sensei", path = "backend/sensei/constants.rs")]
mod constants;
#[cfg(feature = "hardware-wallet")]
pub use recovery::key_switch::hardware_wallet;
pub mod keys;
pub mod note;
pub mod note_encryption;
mod once;
#[cfg(feature = "wallet")]
pub mod pczt;
pub mod primitives;
// Load the recovery modules independently of `circuit` for the wallet-only build.
#[cfg(feature = "hardware-wallet")]
#[path = "circuit/halo2/recovery/mod.rs"]
mod recovery;
#[cfg(test)]
mod rng_compat;
#[cfg_attr(feature = "backend-halo2", path = "backend/halo2/spec.rs")]
#[cfg_attr(feature = "backend-sensei", path = "backend/sensei/spec.rs")]
mod spec;
pub mod tree;
pub mod value;
#[cfg(feature = "wallet")]
pub mod zip32;

#[cfg(test)]
mod test_vectors;

// Tests share the current proving key and one verifying key per circuit version.
// Historical proofs are frozen fixtures and cannot be regenerated.
#[cfg(all(test, any(feature = "prover", feature = "verifier")))]
struct CachedTestKeys {
    circuit_version: circuit::OrchardCircuitVersion,
    #[cfg(feature = "verifier")]
    verifying_key: std::sync::OnceLock<circuit::VerifyingKey>,
}

#[cfg(all(test, any(feature = "prover", feature = "verifier")))]
impl CachedTestKeys {
    const fn new(circuit_version: circuit::OrchardCircuitVersion) -> Self {
        Self {
            circuit_version,
            #[cfg(feature = "verifier")]
            verifying_key: std::sync::OnceLock::new(),
        }
    }

    #[cfg(feature = "prover")]
    fn proving_key(&self) -> &circuit::ProvingKey {
        assert!(
            self.circuit_version.supports_proving(),
            "historical tests must use frozen proofs"
        );
        static CURRENT: std::sync::OnceLock<circuit::ProvingKey> = std::sync::OnceLock::new();
        CURRENT.get_or_init(|| {
            circuit::ProvingKey::build(circuit::OrchardCircuitVersion::PostNu6_3)
                .expect("current circuit supports proving")
        })
    }

    #[cfg(feature = "verifier")]
    fn verifying_key(&self) -> &circuit::VerifyingKey {
        self.verifying_key
            .get_or_init(|| circuit::VerifyingKey::build(self.circuit_version))
    }
}

#[cfg(all(test, any(feature = "prover", feature = "verifier")))]
fn cached_test_keys(circuit_version: circuit::OrchardCircuitVersion) -> &'static CachedTestKeys {
    use circuit::OrchardCircuitVersion;

    static INSECURE: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::InsecurePreNu6_2);
    static FIXED: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::FixedPostNu6_2);
    static POST_NU6_3: CachedTestKeys = CachedTestKeys::new(OrchardCircuitVersion::PostNu6_3);

    match circuit_version {
        OrchardCircuitVersion::InsecurePreNu6_2 => &INSECURE,
        OrchardCircuitVersion::FixedPostNu6_2 => &FIXED,
        OrchardCircuitVersion::PostNu6_3 => &POST_NU6_3,
    }
}

pub use action::{Action, ActionDecodeError, ActionEncoding, ActionFromPartsError};
pub use address::Address;
pub use bundle::Bundle;
pub use constants::MERKLE_DEPTH_ORCHARD as NOTE_COMMITMENT_TREE_DEPTH;
pub use constants::{L_ORCHARD_BASE, L_ORCHARD_SCALAR, L_VALUE};
pub use note::{Note, NoteVersion};
pub use tree::Anchor;

/// A proof of the validity of an Orchard [`Bundle`].
///
/// [`Bundle`]: crate::bundle::Bundle
#[derive(Clone)]
pub struct Proof(Vec<u8>);

impl core::fmt::Debug for Proof {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if f.alternate() {
            f.debug_tuple("Proof").field(&self.0).finish()
        } else {
            // By default, only show the proof length, not its contents.
            f.debug_tuple("Proof")
                .field(&format_args!("{} bytes", self.0.len()))
                .finish()
        }
    }
}

impl AsRef<[u8]> for Proof {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Proof {
    /// Constructs a new Proof value.
    pub fn new(bytes: Vec<u8>) -> Self {
        Proof(bytes)
    }

    /// The canonical byte length of a proof authorizing a bundle of `num_actions` actions.
    ///
    /// A valid Orchard proof always has exactly this length. The constants are fixed by the
    /// Action protocol; they are pinned by the independently verified proof fixtures
    /// in the circuit tests. Use this to reject non-canonical (e.g. padded) proofs when
    /// constructing a bundle from untrusted bytes; see [`Bundle::try_from_parts`].
    ///
    /// [`Bundle::try_from_parts`]: crate::Bundle::try_from_parts
    pub const fn expected_proof_size(num_actions: usize) -> usize {
        // The proof is a fixed base size plus a fixed contribution per action. These constants
        // are determined by the Action protocol; see the `circuit` module's compatibility
        // tests and the independently verified baseline proof lengths.
        const BASE: usize = 2720;
        const PER_ACTION: usize = 2272;
        BASE + PER_ACTION * num_actions
    }
}

/// The set of value pools supported by the Orchard protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValuePool {
    /// The Orchard value pool.
    Orchard,
    /// The Ironwood value pool.
    Ironwood,
}

/// The versions of the Orchard protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProtocolVersion {
    /// The original version of the protocol, used in Zcash prior to NU6.2, only instantiated for
    /// the Orchard value pool.
    ///
    /// Uses the historical unsound Orchard circuit. Cross-address transfers are permitted and
    /// notes use the V2 plaintext format. Used to reconstruct the historical verifying key and to
    /// parse/verify historical bundles, not to build new ones.
    InsecureV1,
    /// The version of the Orchard protocol used in Zcash for NU6.2, only instantiated for the
    /// Orchard value pool.
    ///
    /// Uses the post-NU6.2 fixed Orchard circuit. Cross-address transfers are permitted and notes
    /// use the V2 plaintext format.
    V2,
    /// The version of the Orchard protocol used in Zcash NU6.3, instantiated for both the Orchard
    /// and Ironwood value pools.
    ///
    /// Uses the post-NU6.3 circuit for both the Orchard and Ironwood value pools.
    ///
    /// For transactional bundles affecting the [`ValuePool::Orchard`] value pool,
    /// `enableCrossAddress = 0` is required by consensus, so cross-address transfers are
    /// prohibited and Orchard actions are disallowed in coinbase. Notes use V2 plaintexts.
    ///
    /// For transactional bundles affecting the [`ValuePool::Ironwood`] value pool, cross-address
    /// transfers are permitted and notes use V3 plaintexts.
    V3,
}

impl ProtocolVersion {
    /// Whether new bundles can be constructed under this protocol version.
    pub fn supports_proving(self) -> bool {
        matches!(self, Self::V3)
    }
}

#[cfg(all(test, feature = "backend-halo2", feature = "prover"))]
trait BenchmarkCircuitWitnesses {
    fn benchmark_circuits(&self) -> &[circuit::Circuit];
}

mod scope;

#[cfg(all(test, feature = "circuit-composition"))]
mod composition_tests;
