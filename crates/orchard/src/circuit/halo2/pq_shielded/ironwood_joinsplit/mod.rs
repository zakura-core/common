//! Ironwood JoinSplit proofs for payments from [ZIP 2005] notes.
//!
//! A payment checks either the spending key of its inputs, or a Bonsai signature over the
//! transaction digest and a range of its inputs by the key that each input address commits
//! to. It doesn't show which. A key switch moves up to ten legacy notes into two outputs
//! under a separate authorization proof.
//!
//! Both share these checks:
//!
//! - for each input, derives `psi` and the quantum-recoverable `rcm` from `rseed` and
//!   the fields of the note, recomputes the note commitment and the nullifier, and
//!   checks the path of the note in the rehashed commitment tree to the public anchor
//!   unless the note has no value ([`InputNote::open`]);
//! - for each output, derives `psi` and `rcm` from its `rseed` and note fields and
//!   commits to the resulting Ironwood note. Its `rho` is the nullifier of the input
//!   at the same index ([`OutputNote::commit`]);
//! - exposes the signed sum of input note values minus output note values, over
//!   the integers.
//!
//! Each input is at an external or internal address of one account, chosen privately. A
//! private bit can put one one-time key of the account, such as that of a swap's refund
//! address, in the place of its internal key ([`viewing_keys`]).
//!
//! The original relation, which takes only a spending key, remains an internal reference
//! for circuit tests and benchmarks. Wallets and validators use the payment and key switch
//! APIs.
//!
//! # Relation to the Action circuit
//!
//! The module is laid out as the Action circuit is. This file holds the statement, as
//! `circuit.rs` does: a [`Config`], a witness that implements [`Circuit`], an
//! [`Instance`] of public inputs, and the functions above, which `synthesize` calls in
//! the order of the statement. [`Config`] owns the columns of the public inputs and of
//! the constants, and the advice columns that its chips share. The submodules hold what
//! the statement is built from:
//!
//! - `payment` holds the gates of membership in the rehashed tree and of the balance;
//! - `gadget::prf_expand` and `gadget::keys` lay out the ZIP 2005 key derivations
//!   over the BLAKE2b chip. The key switch authorization circuit uses them too;
//! - `note` encodes the fields of a note and derives its ZIP 2005 randomness;
//! - `tree` is the rehashed tree, outside the circuit;
//! - `bonsai_payment` holds the payment, and binds its signature check.
//!
//! The pinned fixtures are under `src/circuit_data`. The fixed bases, the Sinsemilla
//! domains, the note and key types, `AddChip` and `assign_free_advice` come from the
//! rest of the crate.
//!
//! The generic chips come from `halo2_gadgets`: BLAKE2b, the reduction of 512-bit
//! integers to field elements, and the curve arithmetic. The statement must not rely
//! on discrete logarithms being hard to find, so each incomplete addition needs an
//! argument that it cannot reach an exceptional case:
//!
//! - Each step of `SinsemillaHashToPoint` requires distinct x-coordinates in
//!   both incomplete additions. A hash that is undefined has no witness.
//! - A fixed-base multiplication adds offset multiples, which cannot be exceptional,
//!   in each window but the last, which adds completely.
//! - `[ivk] g_d` uses the variable-base multiplication of the Action circuit, whose
//!   incomplete additions the range of the scalar keeps from exceptional cases.
//! - A commitment adds `[r] R` to its hash by an incomplete addition of two
//!   nonidentity points with distinct x-coordinates, as the [JoinSplit statement]
//!   has it. [SinsemillaCommit] adds by the group law there, so this excludes
//!   three commitments that it defines: the hash equal to `[r] R`, the hash equal
//!   to its negative, and `[r] R` the identity. They have no witness. A note's
//!   `rcm` is a hash of the whole note, and `rivk` and the message of `CommitIvk`
//!   both come from `sk`, so nobody can choose a message that meets one. A key
//!   switch validity proof takes those keys as witnesses, so one could choose
//!   them to meet a case and have no proof. The authorization proof that it is
//!   verified with derives the same keys from `sk`.
//! - Every other addition is complete.
//!
//! A note also enters as the preimage of its `rcm`, which the BLAKE2b and reduction
//! chips constrain. The Hinoki proof checks BLAKE2b in the same binary trace as
//! membership. The Pallas layout is also available for comparison and constraint tests.
//! The chips assign through the `rigidity` module in `halo2_gadgets::utilities::hinoki`, so a test can
//! replace one assigned value and check that the proof rejects it.
//!
//! # What the model leaves open
//!
//! - A payment covers the keys that derive `rivk` from `sk` or from a Bonsai key. The `qsk`
//!   branch of ZIP 2005 is not constrained.
//! - ZIP 2005 leaves the hash of the rehashed tree open. This model uses BLAKE2s-256.
//! - The proof binds `SigHash` through the transcript. A transaction validator
//!   must supply the expected digest and check that the anchor is accepted.
//! - The circuit permits the same note in two slots. `RecoveryKey` rejects
//!   repeated public nullifiers before proving, decoding or verifying, which also
//!   keeps the output `rho` values distinct. A transaction validator must
//!   check for repeats across the entire transaction and against spent nullifiers.
//!
//! The pinned proof uses Hinoki, enabled by `halo2_proofs/unstable-hinoki`.
//! Every proof, in the tests and in the benchmark, uses one profile: compact
//! masking for zero knowledge, the hash columns outside the arithmetic
//! opening, and the masked fp64 bridge.
//! The Pallas circuit binds the leaf data to the note and exposes it to the
//! backend, which proves every BLAKE2s-256 path against the public anchor. Key
//! generation rejects a binary circuit that leaves a leaf or root cell unbound.
//! The experimental `pq-shielded-proofs` feature enables this module.
//! Enable `recovery-circuit` for benchmark fixtures and test dependencies.
//! The tests synthesize the circuit many times, so run them in release mode:
//!
//! ```sh
//! cargo test --release -p zakura-orchard --features recovery-circuit pq_shielded::ironwood_joinsplit
//! ```
//!
//! [IronwoodJoinSplit]: https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html
//! [JoinSplit statement]: https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html#elliptic-curve-operations
//! [SinsemillaCommit]: https://zips.z.cash/protocol/protocol.pdf#concretesinsemillacommit
//! [ZIP 2005]: https://zips.z.cash/zip-2005
//! [`KeySwitchValidityKey`]: super::key_switch::validity::KeySwitchValidityKey

use alloc::{vec, vec::Vec};

use crate::backend::ff::PrimeField;
use crate::backend::group::Curve;
use crate::backend::halo2_gadgets::{
    ecc::chip::{CompleteCurveConfig, EccPoint, FixedPoint as _},
    sinsemilla::{CommitDomains, HashDomains},
    utilities::hinoki::{
        blake2b::Blake2bConfig,
        reduction::{CanonicalWords, CheckedWord, ReductionConfig, le_words},
        rigidity::{self, Witness},
    },
};
use crate::backend::halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Error, Instance as InstanceColumn, Selector,
    },
    poly::Rotation,
};
use crate::backend::pasta_curves::pallas::{self, Base as Fp, Scalar};
use crate::{
    constants::{L_ORCHARD_BASE, OrchardCommitDomains, fixed_bases::OrchardBaseFieldBases},
    keys::{FullViewingKey, Scope, SpendingKey},
    note::{ExtractedNoteCommitment, Note, Nullifier, PRF_EXPAND_PERSONALIZATION, RandomSeed, Rho},
    value::{NoteValue, Sign, ValueSum},
};

use self::{
    keys::{legacy_key_limbs, rivk_digest, spend_validating_key_x},
    note::{
        POINT_BITS, PSI_WORD, RHO_WORD, VALUE_WORD, base_bits, bind_point_encoding, note_commit,
        note_hash_limbs, qr_preimage, qr_preimage_from_parts,
    },
    payment::Config as PaymentConfig,
    tree::{Digest, ROOT_LIMBS},
};
use super::gadget::{keys, prf_expand, prf_expand::INTERNAL_RIVK_DOMAIN};
use crate::circuit::{AddChip, AddConfig, AddInstruction, assign_free_advice};

mod bonsai_payment;
pub(super) mod note;
mod payment;
pub(super) mod proof;
#[cfg(any(test, feature = "recovery-circuit"))]
mod testing;
#[cfg(feature = "hinoki-trace")]
pub(super) mod trace;
pub(super) mod tree;
mod witness;

#[cfg(feature = "hinoki-trace")]
pub use trace::{TracePaymentAuthorization, trace_js, trace_payment};

pub use proof::{BonsaiAuthorization, BonsaiJoinSplitKey, BonsaiJoinSplitVerifier};
#[cfg(feature = "recovery-circuit")]
pub use testing::RecoveryBenchmarkFixture;
pub use tree::{LegacyLeaf, MissingLeftSibling, RecoveryAnchor, RecoveryPath, RecoveryTree};
pub use witness::JoinSplitWitness;
#[cfg(test)]
pub(super) mod tests;

/// Keeps independent test key builds from growing large buffers together.
/// Each build can still use its usual worker pool.
#[cfg(test)]
fn keygen_test_guard() -> std::sync::MutexGuard<'static, ()> {
    use std::sync::{Mutex, PoisonError};

    static KEYGEN: Mutex<()> = Mutex::new(());
    KEYGEN.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(super) type Cell = AssignedCell<Fp, Fp>;

/// The byte length of the canonical encoding of a Pallas field element.
pub(super) const FIELD_BYTES: usize = 32;
pub(super) const WORD_BYTES: usize = size_of::<u64>();
pub(super) const FIELD_WORDS: usize = FIELD_BYTES / WORD_BYTES;
pub(super) const WORD_BITS: usize = u64::BITS as usize;

use crate::hardware_wallet::{
    KEY_BYTES, KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS, ONE_TIME_RIVK_DOMAIN, OneTimeKeyId,
};

/// Circuit domain size for the BLAKE2b layout with one lane per note, for a JoinSplit
/// of `inputs` and `outputs`. Using another size fails to compile. Only the smallest
/// one fits without BLAKE2b in the binary circuit, where every proof has it.
pub(super) const fn row_log(inputs: usize, outputs: usize) -> u32 {
    match (inputs, outputs) {
        (2, 2) => 16,
        (5, 5) => 14,
        (KEY_SWITCH_INPUTS, KEY_SWITCH_OUTPUTS) => 15,
        _ => panic!("a JoinSplit is 2x2 or 5x5, or 10x2 in a key switch"),
    }
}

// The public inputs, by instance column and row. `Config::configure` creates the
// columns in this order.
const INSTANCE_COLUMNS: usize = 3;

/// The column of the anchor, the nullifiers and the output commitments.
pub(super) const PRIMARY_COLUMN: usize = 0;
/// The three little-endian 96-bit anchor limbs start at this row.
const ROOT_ROW: usize = 0;
pub(super) const NULLIFIER_ROW: usize = ROOT_ROW + ROOT_LIMBS;

/// The row of the first output commitment, after the nullifiers of `inputs`.
const fn commitment_row(inputs: usize) -> usize {
    NULLIFIER_ROW + inputs
}

/// The length of the primary column of a JoinSplit of `inputs` and `outputs`.
pub(super) const fn primary_len(inputs: usize, outputs: usize) -> usize {
    commitment_row(inputs) + outputs
}

/// The column of `SigHash`, as little-endian words that fit a field element.
pub(super) const SIGHASH_COLUMN: usize = 1;
/// The byte length of a transaction digest.
pub(super) const SIGHASH_BYTES: usize = 32;
const SIGHASH_WORD_BYTES: usize = size_of::<u128>();
const SIGHASH_WORDS: usize = SIGHASH_BYTES / SIGHASH_WORD_BYTES;

/// The column and row of the signed net value leaving the pool.
const BALANCE_COLUMN: usize = 2;
pub(super) const BALANCE_ROW: usize = 0;

/// The initial point and the blinding base of an Orchard Sinsemilla commitment domain.
pub(super) fn commit_bases(domain: OrchardCommitDomains) -> (pallas::Affine, pallas::Affine) {
    (domain.hash_domain().Q(), domain.r().generator())
}

/// Work out what the circuit needs of each generator that it multiplies by
/// a scalar, in the order that it comes to them: the spend authorization
/// base, the blinding bases of the two commitments, and the nullifier base.
///
/// A key is built from a synthesis of the circuit, and nothing else of a
/// key waits for the synthesis as its field side does. This is run on a
/// thread of its own from the start of a key, so that the synthesis finds
/// each generator worked out when it comes to it.
#[cfg(feature = "multicore")]
pub(super) fn prepare_fixed_bases() {
    use crate::constants::fixed_bases::spend_auth_g;
    // Every scalar is of a field of this many bits, or a few more that are
    // in the same windows.
    let bits = Scalar::NUM_BITS as usize;
    for generator in [
        spend_auth_g::generator(),
        commit_bases(OrchardCommitDomains::CommitIvk).1,
        commit_bases(OrchardCommitDomains::NoteCommit).1,
        OrchardBaseFieldBases::NullifierK.generator(),
    ] {
        CompleteCurveConfig::prepare_multiply(generator, bits);
    }
}

/// Region containing exactly the computed root's three 96-bit limbs.
/// The binary membership circuit binds these advice cells to its hash output.
pub(super) const ROOT_REGION: &str = "BLAKE2s-256 recovery root";

/// Configuration of the IronwoodJoinSplit circuit with `N` inputs and `M` outputs.
#[derive(Clone)]
pub(super) struct Config<const N: usize, const M: usize = N> {
    pub(super) primary: Column<InstanceColumn>,
    sighash: Column<InstanceColumn>,
    pub(super) advices: [Column<Advice>; crate::backend::sinsemilla::K],
    /// The leaf and root cells of every path, which only the binary circuit constrains.
    pub(super) membership: Column<Advice>,
    pub(super) input_hashes: [Blake2bConfig; N],
    output_hashes: [Blake2bConfig; M],
    pub(super) reduction: ReductionConfig,
    pub(super) curve: CompleteCurveConfig,
    add_config: AddConfig,
    pub(super) payment: PaymentConfig,
    pub(super) root: RootConfig,
}

impl<const N: usize, const M: usize> Config<N, M> {
    pub(super) fn configure<const BINARY_BLAKE2B: bool>(meta: &mut ConstraintSystem<Fp>) -> Self {
        // Instance columns used for public inputs, in the order of `PRIMARY_COLUMN`,
        // `SIGHASH_COLUMN` and `BALANCE_COLUMN`.
        let primary = meta.instance_column();
        meta.enable_equality(primary);
        // The verifier binds `SigHash` to every proof through the transcript. Only a payment
        // also constrains it, for its signature.
        let sighash = meta.instance_column();
        meta.enable_equality(sighash);
        let balance = meta.instance_column();

        // The constants of every chip.
        let constants = meta.fixed_column();
        meta.enable_constant(constants);

        // Advice columns that the curve chip, field addition and free witnesses share,
        // as in the Action circuit. The curve chip packs a Sinsemilla symbol into one
        // column per bit.
        let advices = core::array::from_fn(|_| meta.advice_column());
        for advice in advices {
            meta.enable_equality(advice);
        }

        // No gate hashes a leaf or computes a root. Key generation fails unless
        // the binary circuit binds every cell of this column.
        let membership = meta.advice_column();
        meta.enable_equality(membership);
        meta.require_binary_binding(membership);

        let root = RootConfig::configure(
            meta,
            primary,
            membership,
            [advices[0], advices[1], advices[2]],
        );

        let first_hash = Blake2bConfig::configure(meta);
        let first_hash = if BINARY_BLAKE2B {
            first_hash.with_binary_capture(meta, PRF_EXPAND_PERSONALIZATION)
        } else {
            first_hash
        };
        // The first two input lanes also run the shared key derivations. Each output
        // has its own lane for the three additional BLAKE2b compressions.
        let input_hashes = core::array::from_fn(|lane| match lane {
            0 => first_hash.clone(),
            _ => first_hash.second_lane(meta),
        });
        let output_hashes = core::array::from_fn(|_| first_hash.second_lane(meta));
        Self {
            primary,
            sighash,
            advices,
            membership,
            input_hashes,
            output_hashes,
            reduction: ReductionConfig::configure(meta),
            curve: CompleteCurveConfig::configure(meta, advices),
            add_config: AddChip::configure(meta, advices[7], advices[8], advices[6]),
            payment: PaymentConfig::configure(meta, balance, membership),
            root,
        }
    }

    fn add_chip(&self) -> AddChip {
        AddChip::construct(self.add_config.clone())
    }

    /// Select the incoming viewing key of the scope that an input is under.
    pub(super) fn select_ivk(
        &self,
        mut layouter: impl Layouter<Fp>,
        scope: Value<Scope>,
        [external, internal]: &[Cell; 2],
    ) -> Result<Cell, Error> {
        let scope = assign_free_advice(
            layouter.namespace(|| "input key scope"),
            self.advices[0],
            scope.map(|scope| Fp::from(u64::from(scope == Scope::Internal))),
        )?;
        self.payment.mux(
            layouter.namespace(|| "select input ivk"),
            &scope,
            external,
            internal,
        )
    }

    /// `DeriveNullifier_nk(rho, psi, cm)`, which both pools share. An OrchardRecovery
    /// input gives the bit `no_value`, and reveals `Extract_P([psi] K^Orchard)` instead
    /// where it is set.
    pub(super) fn derive_nullifier(
        &self,
        mut layouter: impl Layouter<Fp>,
        nk: &Cell,
        rho: &Cell,
        psi: &Cell,
        commitment: &EccPoint,
        no_value: Option<&Cell>,
    ) -> Result<Cell, Error> {
        let prf = self.payment.hash(
            layouter.namespace(|| "Orchard nullifier PRF"),
            [nk.clone(), rho.clone()],
        )?;
        let mut scalar =
            self.add_chip()
                .add(layouter.namespace(|| "nullifier scalar"), &prf, psi)?;
        if let Some(no_value) = no_value {
            let layouter = layouter.namespace(|| "scalar without a value");
            scalar = self.payment.mux(layouter, no_value, &scalar, psi)?;
        }
        let scalar_bits = base_bits(
            &self.reduction,
            layouter.namespace(|| "nullifier bits"),
            &scalar,
        )?;
        let mask = self.curve.multiply(
            layouter.namespace(|| "nullifier fixed base"),
            OrchardBaseFieldBases::NullifierK.generator(),
            &scalar_bits,
        )?;
        let nullifier = self.curve.add(
            layouter.namespace(|| "Orchard nullifier"),
            commitment,
            &mask,
        )?;
        match no_value {
            Some(no_value) => self.payment.mux(
                layouter.namespace(|| "nullifier without a value"),
                no_value,
                &nullifier.x(),
                &mask.x(),
            ),
            None => Ok(nullifier.x()),
        }
    }
}

/// Conditional equality between a binary path's root and the public anchor.
#[derive(Clone)]
pub(super) struct RootConfig {
    primary: Column<InstanceColumn>,
    /// Holds each computed root, in the column that requires binary bindings.
    computed: Column<Advice>,
    value: Column<Advice>,
    root: Column<Advice>,
    anchor: Column<Advice>,
    equality: Selector,
}

impl RootConfig {
    fn configure(
        meta: &mut ConstraintSystem<Fp>,
        primary: Column<InstanceColumn>,
        computed: Column<Advice>,
        [value, root, anchor]: [Column<Advice>; 3],
    ) -> Self {
        let equality = meta.selector();
        meta.create_gate("nonzero input root equals anchor", |meta| {
            let enabled = meta.query_selector(equality);
            let value = meta.query_advice(value, Rotation::cur());
            let root = meta.query_advice(root, Rotation::cur());
            let anchor = meta.query_advice(anchor, Rotation::cur());
            [enabled * value * (root - anchor)]
        });
        Self {
            primary,
            computed,
            value,
            root,
            anchor,
            equality,
        }
    }

    /// Bind all computed root limbs to the public anchor for a nonzero input.
    /// A zero-value input still computes a root, but need not belong to this tree.
    pub(super) fn bind(
        &self,
        mut layouter: impl Layouter<Fp>,
        root: Value<Digest>,
        value: &Cell,
    ) -> Result<(), Error> {
        let root = root
            .map(|root| RecoveryAnchor { root }.limbs())
            .transpose_array();
        let root: [Cell; ROOT_LIMBS] = layouter.assign_region(
            || ROOT_REGION,
            |mut region| {
                root.iter()
                    .enumerate()
                    .map(|(limb, value)| {
                        region.witness(|| "computed root limb", self.computed, limb, || *value)
                    })
                    .collect::<Result<Vec<_>, _>>()
                    .map(|cells| cells.try_into().expect("all root limbs"))
            },
        )?;
        layouter.assign_region(
            || "bind nonzero input root to anchor",
            |mut region| {
                for (limb, root) in root.iter().enumerate() {
                    self.equality.enable(&mut region, limb)?;
                    value.copy_advice(|| "note value", &mut region, self.value, limb)?;
                    root.copy_advice(|| "computed root limb", &mut region, self.root, limb)?;
                    region.assign_advice_from_instance(
                        || "public anchor limb",
                        self.primary,
                        ROOT_ROW + limb,
                        self.anchor,
                        limb,
                    )?;
                }
                Ok(())
            },
        )
    }
}

/// The private inputs for one input of the join-split.
pub(crate) struct InputNote {
    /// The note to recover, with its `rseed`.
    note: Value<Note>,
    /// The diversified base of the address of the note. It is witnessed apart from
    /// the note, and the circuit binds it to the encoding that the note commits to.
    g_d: Value<pallas::Affine>,
    /// The path from the leaf of the note to the anchor of the rehashed tree.
    path: Option<RecoveryPath>,
    /// The scope of the incoming viewing key that the address of the note is under, of the
    /// two that [`viewing_keys`] derives.
    scope: Value<Scope>,
}

/// The private inputs for one output of the join-split.
pub(crate) struct OutputNote {
    g_d: Value<pallas::Affine>,
    pk_d: Value<pallas::Affine>,
    value: Value<NoteValue>,
    /// The `rho` of the note. It is witnessed apart from the nullifiers, and the
    /// circuit binds it to the one that the input at the same index gives.
    rho: Value<Rho>,
    rseed: Value<RandomSeed>,
}

/// The IronwoodJoinSplit circuit with `N` inputs and `N` outputs, with its private
/// inputs.
struct IronwoodJoinSplit<const N: usize, const BINARY_BLAKE2B: bool = false> {
    /// The spending key that every input is under.
    sk: Value<SpendingKey>,
    inputs: [InputNote; N],
    outputs: [OutputNote; N],
}

impl<const N: usize> IronwoodJoinSplit<N> {
    fn with_blake2b<const BINARY_BLAKE2B: bool>(self) -> IronwoodJoinSplit<N, BINARY_BLAKE2B> {
        IronwoodJoinSplit {
            sk: self.sk,
            inputs: self.inputs,
            outputs: self.outputs,
        }
    }
}

/// The canonical words of `ak`, `nk` and the external `rivk`.
pub(super) struct KeyWords {
    ak: CanonicalWords<Fp>,
    nk: CanonicalWords<Fp>,
    rivk: CanonicalWords<Scalar>,
}

impl KeyWords {
    /// Witness the keys, whose encodings the circuit checks.
    pub(super) fn witness(
        reduction: &ReductionConfig,
        mut layouter: impl Layouter<Fp>,
        keys: Value<[[u8; FIELD_BYTES]; 3]>,
    ) -> Result<Self, Error> {
        let [ak, nk, rivk] = keys.transpose_array();
        let ak = reduction.witness_words(&mut layouter, "ak", ak.map(le_words))?;
        let nk = reduction.witness_words(&mut layouter, "nk", nk.map(le_words))?;
        let rivk = reduction.witness_words(&mut layouter, "rivk_ext", rivk.map(le_words))?;
        let ak = reduction.require_canonical_words(layouter.namespace(|| "canonical ak"), ak)?;
        let nk = reduction.require_canonical_words(layouter.namespace(|| "canonical nk"), nk)?;
        let rivk =
            reduction.require_canonical_words(layouter.namespace(|| "canonical rivk"), rivk)?;
        Ok(Self { ak, nk, rivk })
    }

    /// The words of each key, in the order of [`key_bytes`].
    pub(super) fn words(&self) -> [&[CheckedWord]; 3] {
        [&self.ak, &self.nk, &self.rivk]
    }
}

/// `ak`, `nk` and the external `rivk`, as [`FullViewingKey::to_bytes`] encodes them.
pub(super) fn key_bytes(fvk: &FullViewingKey) -> [[u8; FIELD_BYTES]; 3] {
    let keys = fvk.to_bytes();
    let (keys, _) = keys.as_chunks::<FIELD_BYTES>();
    [keys[0], keys[1], keys[2]]
}

/// Derive the keys that the inputs share from their spending key.
pub(super) fn derive_keys<const N: usize>(
    config: &Config<N>,
    mut layouter: impl Layouter<Fp>,
    sk: Value<[u8; KEY_BYTES]>,
) -> Result<KeyWords, Error> {
    let Config {
        reduction, curve, ..
    } = config;
    let [hash, randomness_hash] = [&config.input_hashes[0], &config.input_hashes[1]];

    // Spend authority. `ask`, `nk` and the external `rivk` are `PRF^expand` outputs of
    // `sk`, `ak` is the x-coordinate of `[ask] SpendAuthG`, and the internal `rivk`
    // derives from the external one with `ak` and `nk`.
    let keys = legacy_key_limbs(
        hash,
        randomness_hash,
        reduction,
        layouter.namespace(|| "legacy key PRFs"),
        sk,
    )?;
    let ak = spend_validating_key_x(curve, reduction, &mut layouter, &keys.ask)?;
    let ak = reduction.base_words(layouter.namespace(|| "canonical ak"), &ak)?;
    Ok(KeyWords {
        ak,
        nk: keys.nk,
        rivk: keys.external_rivk,
    })
}

/// Derive `nk` as a field element, and the incoming viewing key of each scope.
///
/// A statement with `one_time` has a private bit that puts a one-time key of the account in
/// the place of its internal key. It allows any [`OneTimeKeyId`], since every one-time
/// `rivk` is a hash of `rivk_ext`, `ak` and `nk`.
pub(super) fn viewing_keys<const N: usize, const M: usize>(
    config: &Config<N, M>,
    mut layouter: impl Layouter<Fp>,
    keys: &KeyWords,
    one_time: Option<Value<Option<OneTimeKeyId>>>,
) -> Result<(Cell, [Cell; 2]), Error> {
    let Config {
        reduction, curve, ..
    } = config;
    let nk = reduction.base_from_words(layouter.namespace(|| "nk"), &keys.nk)?;
    let mut digest = rivk_digest(
        &config.input_hashes[1],
        layouter.namespace(|| "internal rivk"),
        INTERNAL_RIVK_DOMAIN,
        &keys.rivk,
        &keys.ak,
        &keys.nk,
        &[],
    )?;
    if let Some(one_time) = one_time {
        // With more than two inputs, no other key hash uses this lane.
        let one_time_digest = rivk_digest(
            &config.input_hashes[N - 1],
            layouter.namespace(|| "one-time rivk"),
            ONE_TIME_RIVK_DOMAIN,
            &keys.rivk,
            &keys.ak,
            &keys.nk,
            &one_time
                .map(|id| id.map_or([0; _], |id| id.0))
                .transpose_array(),
        )?;
        let choice = layouter.assign_region(
            || "one-time key choice",
            |mut region| {
                region.witness(
                    || "one-time key choice",
                    config.advices[0],
                    0,
                    || one_time.map(|key| Fp::from(u64::from(key.is_some()))),
                )
            },
        )?;
        // This checks that the choice is a bit. A payment of 5 notes has no rows for a
        // second reduction, so it comes before the reduction.
        digest = CheckedWord::select(
            &config.payment.mux_chip(),
            layouter.namespace(|| "select the second rivk"),
            &choice,
            &digest,
            &one_time_digest,
        )?;
    }
    let internal_rivk =
        reduction.reduce::<Scalar>(layouter.namespace(|| "second rivk mod Fq"), &digest)?;

    // `ivk = Commit^ivk_rivk(ak, nk)` for each key, and neither may be zero. The two
    // commitments share the Sinsemilla hash of `ak` and `nk`.
    let ak_bits = reduction.limb_bits(layouter.namespace(|| "ak bits"), &keys.ak)?;
    let nk_bits = reduction.limb_bits(layouter.namespace(|| "nk bits"), &keys.nk)?;
    let message = [&ak_bits[..L_ORCHARD_BASE], &nk_bits[..L_ORCHARD_BASE]].concat();
    let (q, r) = commit_bases(OrchardCommitDomains::CommitIvk);
    let ivk_hash = curve.sinsemilla_hash(layouter.namespace(|| "shared IVK hash"), q, &message)?;

    let mut derive_ivk = |scope: &'static str, rivk: &[CheckedWord]| {
        let mut layouter = layouter.namespace(|| scope);
        let bits = reduction.limb_bits(layouter.namespace(|| "rivk bits"), rivk)?;
        let ivk = curve
            .blind(layouter.namespace(|| "CommitIvk"), &ivk_hash, r, &bits)?
            .x();
        reduction.require_nonzero(layouter.namespace(|| "nonzero ivk"), &ivk)?;
        Ok::<_, Error>(ivk)
    };
    let external = derive_ivk("external ivk", &keys.rivk)?;
    let internal = derive_ivk("internal ivk", &internal_rivk)?;
    Ok((nk, [external, internal]))
}

impl InputNote {
    /// An input without witnesses.
    pub(super) fn unknown() -> Self {
        Self {
            note: Value::unknown(),
            g_d: Value::unknown(),
            path: None,
            scope: Value::unknown(),
        }
    }

    /// Open the note under one of the shared incoming viewing keys, and return its
    /// nullifier and its value.
    fn open<const N: usize, const M: usize>(
        &self,
        config: &Config<N, M>,
        mut layouter: impl Layouter<Fp>,
        nk: &Cell,
        ivks: &[Cell; 2],
        hash: &Blake2bConfig,
    ) -> Result<(Cell, Cell), Error> {
        let Config {
            reduction,
            curve,
            payment,
            ..
        } = config;

        // Old note commitment integrity, with `psi` and `rcm` derived from `rseed`.
        let preimage = self.note.as_ref().map(qr_preimage).transpose_array();
        let (words, psi_words, rcm) = note_hash_limbs(
            hash,
            reduction,
            layouter.namespace(|| "ZIP 2005 note hash"),
            &preimage,
        )?;
        let rho_words = reduction.require_base_words(
            layouter.namespace(|| "canonical rho"),
            &words[RHO_WORD..PSI_WORD],
        )?;
        let (commitment, bits) = note_commit(
            curve,
            reduction,
            layouter.namespace(|| "legacy note commitment"),
            &words,
            &rcm,
        )?;

        // Diversified address integrity, under the incoming viewing key of the scope
        // that the input selects.
        let ivk = config.select_ivk(layouter.namespace(|| "input ivk"), self.scope, ivks)?;
        let g_d = curve.nonidentity_point(
            layouter.namespace(|| "diversified base"),
            rigidity::point("diversified base", self.g_d),
        )?;
        bind_point_encoding(
            reduction,
            layouter.namespace(|| "bind gd"),
            &g_d.clone().into(),
            &bits[..POINT_BITS],
        )?;
        let pk_d =
            curve.multiply_variable_base_field(layouter.namespace(|| "[ivk] gd"), &g_d, &ivk)?;
        bind_point_encoding(
            reduction,
            layouter.namespace(|| "bind pkd"),
            &pk_d,
            &bits[POINT_BITS..2 * POINT_BITS],
        )?;

        // Nullifier integrity.
        let rho = reduction.base_from_words(layouter.namespace(|| "rho"), &rho_words)?;
        let psi = reduction.base_from_words(layouter.namespace(|| "psi"), &psi_words)?;
        let nullifier = config.derive_nullifier(
            layouter.namespace(|| "nullifier"),
            nk,
            &rho,
            &psi,
            &commitment,
            None,
        )?;

        // Hinoki's binary trace checks the path for each nonzero input.
        let value = (*words[VALUE_WORD]).clone();
        payment.bind_recovery_leaf(
            layouter.namespace(|| "recovery leaf"),
            &commitment.x(),
            &rho,
        )?;
        config.root.bind(
            layouter.namespace(|| "recovery root"),
            match &self.path {
                Some(path) => Value::known(path.native_root().ok_or(Error::Synthesis)?),
                None => Value::unknown(),
            },
            &value,
        )?;
        Ok((nullifier, value))
    }
}

impl OutputNote {
    /// An output without witnesses.
    pub(super) fn unknown() -> Self {
        Self {
            g_d: Value::unknown(),
            pk_d: Value::unknown(),
            value: Value::unknown(),
            rho: Value::unknown(),
            rseed: Value::unknown(),
        }
    }

    /// An output with the witnesses of `note`.
    pub(super) fn known(note: &Note) -> Self {
        Self {
            g_d: Value::known(note.recipient().g_d().to_affine()),
            pk_d: Value::known(note.recipient().pk_d().inner().to_affine()),
            value: Value::known(note.value()),
            rho: Value::known(note.rho()),
            rseed: Value::known(*note.rseed()),
        }
    }

    /// Commit to the note, with its `rho` bound to `expected_rho`, which derives from the
    /// input at the same index. Return its extracted commitment and its value.
    fn commit<const N: usize, const M: usize>(
        &self,
        config: &Config<N, M>,
        mut layouter: impl Layouter<Fp>,
        expected_rho: &Cell,
        hash: &Blake2bConfig,
    ) -> Result<(Cell, Cell), Error> {
        let Config {
            reduction, curve, ..
        } = config;

        let address = self.g_d.zip(self.pk_d);
        let randomness = self.rseed.as_ref().zip(self.rho);
        let preimage = address
            .zip(self.value)
            .zip(randomness)
            .map(|(((g_d, pk_d), value), (rseed, rho))| {
                qr_preimage_from_parts(rseed, g_d, pk_d, value, rho)
            })
            .transpose_array();
        let (words, _, rcm) = note_hash_limbs(
            hash,
            reduction,
            layouter.namespace(|| "ZIP 2005 output note hash"),
            &preimage,
        )?;

        // Bind the canonical rho absorbed by both PRFs to the one that the input gives.
        let rho_words = reduction.require_base_words(
            layouter.namespace(|| "canonical output rho"),
            &words[RHO_WORD..PSI_WORD],
        )?;
        let note_rho =
            reduction.base_from_words(layouter.namespace(|| "output rho"), &rho_words)?;
        layouter.assign_region(
            || "bind output rho to its input",
            |mut region| region.constrain_equal(note_rho.cell(), expected_rho.cell()),
        )?;

        let (commitment, bits) = note_commit(
            curve,
            reduction,
            layouter.namespace(|| "output note commitment"),
            &words,
            &rcm,
        )?;
        let g_d = curve.point(layouter.namespace(|| "output gd"), self.g_d)?;
        reduction.require_nonzero(layouter.namespace(|| "nonidentity gd"), &g_d.y())?;
        bind_point_encoding(
            reduction,
            layouter.namespace(|| "bind output gd"),
            &g_d,
            &bits[..POINT_BITS],
        )?;
        let pk_d = curve.point(layouter.namespace(|| "output pkd"), self.pk_d)?;
        bind_point_encoding(
            reduction,
            layouter.namespace(|| "bind output pkd"),
            &pk_d,
            &bits[POINT_BITS..2 * POINT_BITS],
        )?;
        Ok((commitment.x(), (*words[VALUE_WORD]).clone()))
    }
}

impl<const N: usize, const BINARY_BLAKE2B: bool> IronwoodJoinSplit<N, BINARY_BLAKE2B> {
    /// The circuit without witnesses, which compiles to the same key.
    fn unknown() -> Self {
        Self {
            sk: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote::unknown()),
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }
}

impl<const N: usize, const BINARY_BLAKE2B: bool> Circuit<Fp>
    for IronwoodJoinSplit<N, BINARY_BLAKE2B>
{
    type Config = Config<N>;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        Config::configure::<BINARY_BLAKE2B>(meta)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        config.input_hashes[0].load_table(&mut layouter)?;
        config.curve.load(&mut layouter)?;
        let sk = self.sk.as_ref().map(|sk| *sk.to_bytes());
        let keys = derive_keys(&config, layouter.namespace(|| "shared keys"), sk)?;
        let (nk, ivks) = viewing_keys(&config, layouter.namespace(|| "viewing keys"), &keys, None)?;
        join_split(&config, layouter, &nk, &ivks, &self.inputs, &self.outputs)
    }
}

/// Open each input under `nk` and `ivks`, commit to each output, expose their
/// nullifiers and commitments, and enforce the balance. Output `i` takes its `rho` from
/// input `i`, so inputs past the last output have none.
pub(super) fn join_split<const N: usize, const M: usize>(
    config: &Config<N, M>,
    mut layouter: impl Layouter<Fp>,
    nk: &Cell,
    ivks: &[Cell; 2],
    inputs: &[InputNote; N],
    outputs: &[OutputNote; M],
) -> Result<(), Error> {
    const { assert!(M <= N, "the loop over inputs reaches every output") };
    let instance = config.primary;
    let mut input_values = Vec::with_capacity(N);
    let mut output_values = Vec::with_capacity(M);
    for (index, input) in inputs.iter().enumerate() {
        let (nullifier, value) = input.open(
            config,
            layouter.namespace(|| format!("input {index}")),
            nk,
            ivks,
            &config.input_hashes[index],
        )?;
        layouter.constrain_instance(nullifier.cell(), instance, NULLIFIER_ROW + index)?;
        input_values.push(value);

        let Some(output) = outputs.get(index) else {
            continue;
        };
        let (commitment, value) = output.commit(
            config,
            layouter.namespace(|| format!("output {index}")),
            &nullifier,
            &config.output_hashes[index],
        )?;
        layouter.constrain_instance(commitment.cell(), instance, commitment_row(N) + index)?;
        output_values.push(value);
    }

    config.payment.balance.enforce(
        layouter.namespace(|| "value balance"),
        &input_values,
        &output_values,
        BALANCE_ROW,
    )
}

/// Public inputs to the IronwoodJoinSplit circuit with `N` inputs and `M` outputs.
#[derive(Clone, Debug)]
pub struct Instance<const N: usize, const M: usize = N> {
    /// The anchor of the rehashed commitment tree.
    pub(super) anchor: RecoveryAnchor,
    /// The nullifier of each input.
    pub(super) nullifiers: [Nullifier; N],
    /// The extracted commitment of each output.
    pub(super) commitments: [ExtractedNoteCommitment; M],
    /// The transaction digest that the proof is made over.
    pub(super) sighash: [u8; SIGHASH_BYTES],
    /// The signed net value leaving the pool.
    pub(super) value_balance: ValueSum,
}

impl<const N: usize, const M: usize> Instance<N, M> {
    /// Constructs an [`Instance`] from its parts. `sighash` is the transaction digest
    /// that the proof is made over, and `value_balance` the value of the inputs minus
    /// the value of the outputs.
    pub fn from_parts(
        anchor: RecoveryAnchor,
        nullifiers: [Nullifier; N],
        commitments: [ExtractedNoteCommitment; M],
        sighash: [u8; SIGHASH_BYTES],
        value_balance: i64,
    ) -> Self {
        Self {
            anchor,
            nullifiers,
            commitments,
            sighash,
            value_balance: ValueSum::from_raw(value_balance),
        }
    }

    pub(super) fn to_halo2_instance(&self) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.extend(self.nullifiers.map(|nf| nf.inner()));
        primary.extend(self.commitments.map(|cmx| cmx.inner()));
        instance_columns(primary, &self.sighash, &[self.value_balance])
    }
}

/// The instance columns of a statement with the given primary column.
pub(super) fn instance_columns(
    primary: Vec<Fp>,
    sighash: &[u8; SIGHASH_BYTES],
    balances: &[ValueSum],
) -> Vec<Vec<Fp>> {
    let sighash = sighash
        .as_chunks::<SIGHASH_WORD_BYTES>()
        .0
        .iter()
        .map(|word| Fp::from_u128(u128::from_le_bytes(*word)))
        .collect();

    let mut instance = vec![Vec::new(); INSTANCE_COLUMNS];
    instance[PRIMARY_COLUMN] = primary;
    instance[SIGHASH_COLUMN] = sighash;
    instance[BALANCE_COLUMN] = balances.iter().copied().map(encode_balance).collect();
    instance
}

/// Encode the full `ValueSum` without narrowing it. The public input shape
/// and the balance gate both enforce the signed `i64` range.
fn encode_balance(balance: ValueSum) -> Fp {
    let (magnitude, sign) = balance.magnitude_sign();
    match sign {
        Sign::Positive => Fp::from(magnitude),
        Sign::Negative => -Fp::from(magnitude),
    }
}
