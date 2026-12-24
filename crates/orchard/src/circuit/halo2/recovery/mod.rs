//! A model of the [IronwoodJoinSplit] statement, which recovers [ZIP 2005] notes.
//!
//! The statement lets a wallet move its Ironwood notes when discrete logarithms on
//! Pallas are no longer hard to find. A RedPallas signature cannot authorize a spend
//! then, so the proof itself shows what authorizes the spend: knowledge of the spending
//! key, or a signature from a hardware wallet that switched keys. It doesn't show which.
//!
//! Every input is under the same keys. The circuit has `N` inputs and `N` outputs, where
//! `N` is 2 or 5, and:
//!
//! - witnesses `ak`, `nk` and the external `rivk`, and requires that a spending key or a
//!   hardware wallet authorizes a spend under them ([`authorization`]);
//! - derives the internal `rivk` from them, and the incoming viewing key of each scope
//!   ([`viewing_keys`]);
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
//! - `prf_expand` is `PRF^expand` over the BLAKE2b chip, and `keys` and `note` lay out
//!   the ZIP 2005 derivations on it and encode the fields of a note. `prf_expand` and
//!   `keys` live in `hardware_wallet::key_switch`, since the key switch statement,
//!   which a hardware wallet builds without `std`, uses them too;
//! - `authorization` ties the shared keys to a spending key or a hardware wallet;
//! - `tree` is the rehashed tree and `key_switch_tree` the tree of key switches, outside
//!   the circuit.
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
//! - Every other addition is complete. In particular, [SinsemillaCommit] adds
//!   `[r] R` to the hash by the group law, as in native Orchard. This covers
//!   doubling and cancellation without a discrete-log assumption. The
//!   [JoinSplit cost model] assumes a distinct-x check here too, which would
//!   exclude these defined commitments.
//!
//! A note also enters as the preimage of its `rcm`, which the BLAKE2b and reduction
//! chips constrain. The Hinoki proof checks BLAKE2b in the same binary trace as
//! membership. The Pallas layout is also available for comparison and constraint tests.
//! The chips assign through the `rigidity` module in `halo2_gadgets::utilities::hinoki`, so a test can
//! replace one assigned value and check that the proof rejects it.
//!
//! # What the model leaves open
//!
//! - It covers the keys that derive `rivk` from `sk`. The `qsk` branch of ZIP 2005 is
//!   not constrained.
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
//! generation rejects a binary circuit that leaves a leaf or root cell unbound, or a
//! cell of a hardware wallet's authorization.
//! The module is compiled only with the experimental
//! `recovery-circuit` feature. Its tests synthesize the circuit many times over, so run
//! them in release mode:
//!
//! ```sh
//! cargo test --release -p zakura-orchard --features recovery-circuit circuit::halo2::recovery
//! ```
//!
//! [IronwoodJoinSplit]: https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html
//! [JoinSplit cost model]: https://zcash.github.io/pqzcash/interim-pq-protocol/shielded/ironwood-joinsplit.html#elliptic-curve-operations
//! [SinsemillaCommit]: https://zips.z.cash/protocol/protocol.pdf#concretesinsemillacommit
//! [ZIP 2005]: https://zips.z.cash/zip-2005

use alloc::{vec, vec::Vec};

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::{
    ecc::chip::{CompleteCurveConfig, FixedPoint as _},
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
    keys::{FullViewingKey, Scope},
    note::{ExtractedNoteCommitment, Note, Nullifier, PRF_EXPAND_PERSONALIZATION, RandomSeed, Rho},
    value::{NoteValue, Sign, ValueSum},
};

use self::{
    authorization::Authorization,
    keys::{internal_rivk_limbs, legacy_key_limbs, spend_validating_key_x},
    note::{
        POINT_BITS, PSI_WORD, RHO_WORD, VALUE_WORD, base_bits, bind_point_encoding, note_commit,
        note_hash_limbs, qr_preimage, qr_preimage_from_parts,
    },
    payment::Config as PaymentConfig,
    tree::ROOT_LIMBS,
};
use super::gadget::{
    AddInstruction,
    add_chip::{AddChip, AddConfig},
    assign_free_advice,
};
// The ZIP 2005 derivations, which the key switch authorization statement shares.
use crate::hardware_wallet::key_switch::{keys, prf_expand};

mod authorization;
mod join_split;
mod key_switch_authorization;
mod key_switch_tree;
mod key_switch_validity;
mod note;
mod payment;
mod proof;
mod testing;
mod tree;
mod witness;

pub use authorization::{HardwareAuthorization, SpendAuthorization};
pub use join_split::{JoinSplitKey, JoinSplitVerifier};
pub use key_switch_authorization::{
    KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, KeySwitchAuthKey, KeySwitchAuthProof,
};
pub use key_switch_tree::{KeySwitchPath, KeySwitchRoot, KeySwitchTree};
pub use proof::KeySwitchValidityKey;
pub use testing::RecoveryBenchmarkFixture;
pub use tree::{LegacyLeaf, RecoveryAnchor, RecoveryPath, RecoveryTree};
pub use witness::JoinSplitWitness;
#[cfg(test)]
mod tests;

type Cell = AssignedCell<Fp, Fp>;

/// The byte length of the canonical encoding of a Pallas field element.
const FIELD_BYTES: usize = 32;
const WORD_BYTES: usize = size_of::<u64>();
const FIELD_WORDS: usize = FIELD_BYTES / WORD_BYTES;
const WORD_BITS: usize = u64::BITS as usize;

use crate::hardware_wallet::KEY_BYTES;

/// Circuit domain size for the BLAKE2b layout with one lane per note, for a JoinSplit
/// of `notes` inputs and outputs. Using another size fails to compile. The five-note
/// one fits only with BLAKE2b in the binary circuit, as every proof has it.
const fn row_log(notes: usize) -> u32 {
    match notes {
        2 => 16,
        5 => 14,
        _ => panic!("a JoinSplit has 2 or 5 inputs and outputs"),
    }
}

// The public inputs, by instance column and row. `Config::configure` creates the
// columns in this order.
const INSTANCE_COLUMNS: usize = 3;

/// The column of the anchor, the nullifiers and the output commitments.
const PRIMARY_COLUMN: usize = 0;
/// The three little-endian 96-bit anchor limbs start at this row.
const ROOT_ROW: usize = 0;
const NULLIFIER_ROW: usize = ROOT_ROW + ROOT_LIMBS;

/// The row of the first of `notes` output commitments, which follow the nullifiers.
const fn commitment_row(notes: usize) -> usize {
    NULLIFIER_ROW + notes
}

/// The length of the primary column of a JoinSplit of `notes` inputs and outputs.
const fn primary_len(notes: usize) -> usize {
    commitment_row(notes) + notes
}

/// The column of `SigHash`, as little-endian words that fit a field element.
const SIGHASH_COLUMN: usize = 1;
/// The byte length of a transaction digest.
const SIGHASH_BYTES: usize = 32;
const SIGHASH_WORD_BYTES: usize = size_of::<u128>();
const SIGHASH_WORDS: usize = SIGHASH_BYTES / SIGHASH_WORD_BYTES;

/// The column and row of the signed net value leaving the pool.
const BALANCE_COLUMN: usize = 2;
const BALANCE_ROW: usize = 0;

/// The initial point and the blinding base of an Orchard Sinsemilla commitment domain.
fn commit_bases(domain: OrchardCommitDomains) -> (pallas::Affine, pallas::Affine) {
    (domain.hash_domain().Q(), domain.r().generator())
}

/// Region containing exactly the computed root's three 96-bit limbs.
/// The binary membership circuit binds these advice cells to its hash output.
const ROOT_REGION: &str = "BLAKE2s-256 recovery root";

/// Configuration of the IronwoodJoinSplit circuit with `N` inputs and `N` outputs.
#[derive(Clone)]
struct Config<const N: usize> {
    primary: Column<InstanceColumn>,
    sighash: Column<InstanceColumn>,
    advices: [Column<Advice>; crate::backend::sinsemilla::K],
    /// The leaf and root cells of every path and the cells of a hardware wallet's
    /// authorization, which only the binary circuit constrains.
    membership: Column<Advice>,
    input_hashes: [Blake2bConfig; N],
    output_hashes: [Blake2bConfig; N],
    reduction: ReductionConfig,
    curve: CompleteCurveConfig,
    add_config: AddConfig,
    payment: PaymentConfig,
    root: RootConfig,
}

impl<const N: usize> Config<N> {
    fn configure<const BINARY_BLAKE2B: bool>(meta: &mut ConstraintSystem<Fp>) -> Self {
        // Instance columns used for public inputs, in the order of `PRIMARY_COLUMN`,
        // `SIGHASH_COLUMN` and `BALANCE_COLUMN`.
        let primary = meta.instance_column();
        meta.enable_equality(primary);
        // The verifier binds `SigHash` to every proof through the transcript. Only the
        // payment statement also constrains it, for a hardware wallet's signature.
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
}

/// Conditional equality between a binary path's root and the public anchor.
#[derive(Clone)]
struct RootConfig {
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
    fn bind(
        &self,
        mut layouter: impl Layouter<Fp>,
        path: Option<&RecoveryPath>,
        value: &Cell,
    ) -> Result<(), Error> {
        let root = path
            .map(|path| {
                Value::known(
                    RecoveryAnchor {
                        root: path.native_root(),
                    }
                    .limbs(),
                )
            })
            .unwrap_or_else(Value::unknown)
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

    /// Require the cells of each pair to be equal, unless `condition` is zero.
    fn equal_unless_zero(
        &self,
        mut layouter: impl Layouter<Fp>,
        condition: &Cell,
        pairs: impl IntoIterator<Item = (Cell, Cell)> + Clone,
    ) -> Result<(), Error> {
        layouter.assign_region(
            || "conditional equality",
            |mut region| {
                for (row, (left, right)) in pairs.clone().into_iter().enumerate() {
                    self.equality.enable(&mut region, row)?;
                    condition.copy_advice(|| "condition", &mut region, self.value, row)?;
                    left.copy_advice(|| "left", &mut region, self.root, row)?;
                    right.copy_advice(|| "right", &mut region, self.anchor, row)?;
                }
                Ok(())
            },
        )
    }
}

/// The private inputs for one input of the join-split.
struct InputNote {
    /// The note to recover, with its `rseed`.
    note: Value<Note>,
    /// The diversified base of the address of the note. It is witnessed apart from
    /// the note, and the circuit binds it to the encoding that the note commits to.
    g_d: Value<pallas::Affine>,
    /// The path from the leaf of the note to the anchor of the rehashed tree.
    path: Option<RecoveryPath>,
    /// The scope of the incoming viewing key that the address of the note is under.
    scope: Value<Scope>,
}

/// The private inputs for one output of the join-split.
struct OutputNote {
    g_d: Value<pallas::Affine>,
    pk_d: Value<pallas::Affine>,
    value: Value<NoteValue>,
    /// The `rho` of the note. It is witnessed apart from the nullifiers, and the
    /// circuit binds it to the nullifier of the input at the same index.
    rho: Value<Rho>,
    rseed: Value<RandomSeed>,
}

/// The IronwoodJoinSplit circuit with `N` inputs and `N` outputs, with its private
/// inputs.
struct IronwoodJoinSplit<const N: usize, const BINARY_BLAKE2B: bool = false> {
    /// The keys that every input is under, from [`key_bytes`].
    keys: Value<[[u8; FIELD_BYTES]; 3]>,
    authorization: Authorization,
    inputs: [InputNote; N],
    outputs: [OutputNote; N],
}

impl<const N: usize> IronwoodJoinSplit<N> {
    fn with_blake2b<const BINARY_BLAKE2B: bool>(self) -> IronwoodJoinSplit<N, BINARY_BLAKE2B> {
        IronwoodJoinSplit {
            keys: self.keys,
            authorization: self.authorization,
            inputs: self.inputs,
            outputs: self.outputs,
        }
    }
}

/// The canonical words of `ak`, `nk` and the external `rivk`.
struct KeyWords {
    ak: CanonicalWords<Fp>,
    nk: CanonicalWords<Fp>,
    rivk: CanonicalWords<Scalar>,
}

impl KeyWords {
    /// Witness the keys, whose encodings the circuit checks.
    fn witness(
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
    fn words(&self) -> [&[CheckedWord]; 3] {
        [&self.ak, &self.nk, &self.rivk]
    }
}

/// `ak`, `nk` and the external `rivk`, as [`FullViewingKey::to_bytes`] encodes them.
fn key_bytes(fvk: &FullViewingKey) -> [[u8; FIELD_BYTES]; 3] {
    let keys = fvk.to_bytes();
    let (keys, _) = keys.as_chunks::<FIELD_BYTES>();
    [keys[0], keys[1], keys[2]]
}

/// Derive the keys of a spending key.
fn derive_keys<const N: usize>(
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
fn viewing_keys<const N: usize>(
    config: &Config<N>,
    mut layouter: impl Layouter<Fp>,
    keys: &KeyWords,
) -> Result<(Cell, [Cell; 2]), Error> {
    let Config {
        reduction, curve, ..
    } = config;
    let randomness_hash = &config.input_hashes[1];
    let nk = reduction.base_from_words(layouter.namespace(|| "nk"), &keys.nk)?;
    let internal_rivk = internal_rivk_limbs(
        randomness_hash,
        reduction,
        layouter.namespace(|| "internal rivk"),
        &keys.rivk,
        &keys.ak,
        &keys.nk,
    )?;

    // `ivk = Commit^ivk_rivk(ak, nk)` for each scope, and neither may be zero. The two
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
    fn unknown() -> Self {
        Self {
            note: Value::unknown(),
            g_d: Value::unknown(),
            path: None,
            scope: Value::unknown(),
        }
    }

    /// Open the note under one of the shared incoming viewing keys, and return its
    /// nullifier and its value.
    fn open<const N: usize>(
        &self,
        config: &Config<N>,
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
        let scope = assign_free_advice(
            layouter.namespace(|| "input key scope"),
            config.advices[0],
            self.scope
                .map(|scope| Fp::from(u64::from(scope == Scope::Internal))),
        )?;
        let [external, internal] = ivks;
        let ivk = payment.mux(
            layouter.namespace(|| "select input ivk"),
            &scope,
            external,
            internal,
        )?;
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
        let prf = payment.hash(
            layouter.namespace(|| "Orchard nullifier PRF"),
            [nk.clone(), rho.clone()],
        )?;
        let scalar =
            config
                .add_chip()
                .add(layouter.namespace(|| "nullifier scalar"), &prf, &psi)?;
        let scalar_bits = base_bits(reduction, layouter.namespace(|| "nullifier bits"), &scalar)?;
        let mask = curve.multiply(
            layouter.namespace(|| "nullifier fixed base"),
            OrchardBaseFieldBases::NullifierK.generator(),
            &scalar_bits,
        )?;
        let nullifier = curve
            .add(
                layouter.namespace(|| "Orchard nullifier"),
                &commitment,
                &mask,
            )?
            .x();

        // Hinoki's binary trace checks the path for each nonzero input.
        let value = (*words[VALUE_WORD]).clone();
        payment.bind_recovery_leaf(
            layouter.namespace(|| "recovery leaf"),
            &commitment.x(),
            &rho,
        )?;
        config.root.bind(
            layouter.namespace(|| "recovery root"),
            self.path.as_ref(),
            &value,
        )?;
        Ok((nullifier, value))
    }
}

impl OutputNote {
    /// An output without witnesses.
    fn unknown() -> Self {
        Self {
            g_d: Value::unknown(),
            pk_d: Value::unknown(),
            value: Value::unknown(),
            rho: Value::unknown(),
            rseed: Value::unknown(),
        }
    }

    /// Commit to the note, with its `rho` bound to `nullifier`, the nullifier of the
    /// input at the same index. Return its extracted commitment and its value.
    fn commit<const N: usize>(
        &self,
        config: &Config<N>,
        mut layouter: impl Layouter<Fp>,
        nullifier: &Cell,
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

        // Bind the canonical rho absorbed by both PRFs to the corresponding input nullifier.
        let rho_words = reduction.require_base_words(
            layouter.namespace(|| "canonical output rho"),
            &words[RHO_WORD..PSI_WORD],
        )?;
        let note_rho =
            reduction.base_from_words(layouter.namespace(|| "output rho"), &rho_words)?;
        layouter.assign_region(
            || "bind output rho to input nullifier",
            |mut region| region.constrain_equal(note_rho.cell(), nullifier.cell()),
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
            keys: Value::unknown(),
            authorization: Authorization::unknown(),
            inputs: core::array::from_fn(|_| InputNote::unknown()),
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }
}

/// The columns that every JoinSplit has, and the public column of the root of the key
/// switch tree.
#[derive(Clone)]
struct SpendConfig<const N: usize> {
    join_split: Config<N>,
    key_switch_root: Column<InstanceColumn>,
}

impl<const N: usize, const BINARY_BLAKE2B: bool> Circuit<Fp>
    for IronwoodJoinSplit<N, BINARY_BLAKE2B>
{
    type Config = SpendConfig<N>;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::unknown()
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let join_split = Config::configure::<BINARY_BLAKE2B>(meta);
        let key_switch_root = meta.instance_column();
        meta.enable_equality(key_switch_root);
        SpendConfig {
            join_split,
            key_switch_root,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let SpendConfig {
            join_split: config,
            key_switch_root,
        } = config;
        config.input_hashes[0].load_table(&mut layouter)?;
        config.curve.load(&mut layouter)?;
        let sk = self.authorization.sk.as_ref().map(|sk| *sk.to_bytes());
        let derived = derive_keys(&config, layouter.namespace(|| "keys of sk"), sk)?;
        let keys = KeyWords::witness(
            &config.reduction,
            layouter.namespace(|| "shared keys"),
            self.keys,
        )?;
        self.authorization.enforce(
            &config,
            key_switch_root,
            layouter.namespace(|| "authorization"),
            derived.words(),
            keys.words(),
        )?;
        let (nk, ivks) = viewing_keys(&config, layouter.namespace(|| "viewing keys"), &keys)?;
        join_split(&config, layouter, &nk, &ivks, &self.inputs, &self.outputs)
    }
}

/// Open each input under `nk` and `ivks`, commit to each output, expose their
/// nullifiers and commitments, and enforce the balance.
fn join_split<const N: usize>(
    config: &Config<N>,
    mut layouter: impl Layouter<Fp>,
    nk: &Cell,
    ivks: &[Cell; 2],
    inputs: &[InputNote; N],
    outputs: &[OutputNote; N],
) -> Result<(), Error> {
    let instance = config.primary;
    let mut input_values = Vec::with_capacity(N);
    let mut output_values = Vec::with_capacity(N);
    for (index, (input, output)) in inputs.iter().zip(outputs).enumerate() {
        let (nullifier, value) = input.open(
            config,
            layouter.namespace(|| format!("input {index}")),
            nk,
            ivks,
            &config.input_hashes[index],
        )?;
        layouter.constrain_instance(nullifier.cell(), instance, NULLIFIER_ROW + index)?;
        input_values.push(value);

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
    )
}

/// Public inputs to the IronwoodJoinSplit circuit with `N` inputs and `N` outputs.
#[derive(Clone, Debug)]
pub struct Instance<const N: usize> {
    /// The anchor of the rehashed commitment tree.
    anchor: RecoveryAnchor,
    /// The nullifier of each input.
    nullifiers: [Nullifier; N],
    /// The extracted commitment of each output.
    commitments: [ExtractedNoteCommitment; N],
    /// The transaction digest that the proof is made over.
    sighash: [u8; SIGHASH_BYTES],
    /// The signed net value leaving the pool.
    value_balance: ValueSum,
}

impl<const N: usize> Instance<N> {
    /// Constructs an [`Instance`] from its parts. `sighash` is the transaction digest
    /// that the proof is made over, and `value_balance` the value of the inputs minus
    /// the value of the outputs.
    pub fn from_parts(
        anchor: RecoveryAnchor,
        nullifiers: [Nullifier; N],
        commitments: [ExtractedNoteCommitment; N],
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

    fn to_halo2_instance(&self) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.extend(self.nullifiers.map(|nf| nf.inner()));
        primary.extend(self.commitments.map(|cmx| cmx.inner()));

        let sighash = self
            .sighash
            .as_chunks::<SIGHASH_WORD_BYTES>()
            .0
            .iter()
            .map(|word| Fp::from_u128(u128::from_le_bytes(*word)))
            .collect();

        let mut instance = vec![Vec::new(); INSTANCE_COLUMNS];
        instance[PRIMARY_COLUMN] = primary;
        instance[SIGHASH_COLUMN] = sighash;
        instance[BALANCE_COLUMN] = vec![encode_balance(self.value_balance)];
        instance
    }

    /// The public columns of a payment: the JoinSplit's, then the root of the key switch
    /// tree.
    fn payment_columns(&self, key_switch_root: &KeySwitchRoot) -> Vec<Vec<Fp>> {
        let mut columns = self.to_halo2_instance();
        columns.push(key_switch_root.limbs().to_vec());
        columns
    }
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
