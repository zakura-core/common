//! Standalone OrchardRecovery circuit, superseded by Orchard key switches.
//!
//! NU9 transactions spend closed Orchard notes through the key switch mechanism.
//! Its Orchard proof opens a shared key commitment and requires a separate
//! authorization proof. This standalone circuit takes the spending key as a
//! private input and remains available for reference and tests.
//!
//! An Orchard note has no `rcm` that binds its fields, so its commitment alone does not
//! say which note it is once discrete logarithms are easy to find. This statement gets the
//! note from its ciphertext on the chain instead. The leaves of the pool's [`static_tree`]
//! hash each note commitment with its `rho`, its ephemeral key and its ciphertext. For each
//! input, the circuit:
//!
//! - derives the key of the note ciphertext from the incoming viewing key and the
//!   ephemeral key, and so the diversifier, the value and the `rseed` of the note;
//! - derives the address, `psi` and `rcm` from those, and recomputes the commitment;
//! - checks the path of the leaf to the public anchor, unless the note has no value;
//! - reveals the nullifier of the note. An input without a value has no leaf, so its
//!   fields are the prover's to choose. It reveals `Extract_P([psi] K^Orchard)` instead,
//!   which leaves out the commitment and the hash of `nk`, so that no choice of them can
//!   give the nullifier of another's note.
//!
//! The derivation of the keys is that of the [IronwoodJoinSplit] statement. The statement
//! makes no note. Its public balance is the value that leaves the Orchard pool.
//! In the retired transaction format an [IronwoodJoinSplit] deposited that value less the fee.
//!
//! # Division between the relations
//!
//! `binary` holds every hash of an input, in one chain from the fields that it shares with
//! the Pallas relation. The Pallas relation holds the rest: the curve operations, the
//! reductions, the map from a hash to the curve, Poseidon, the choice of what an input
//! reveals and the balance. The diversifier, `rseed`, the ciphertext and its key stay in
//! the binary relation.
//!
//! # What the model leaves open
//!
//! - The specification is a draft. It leaves open the ZIP numbers in the hashes' domains,
//!   the height of the tree, and the number of inputs. The [`static_tree`] says how its
//!   hash and its positions differ from the specification's.
//! - An input whose diversified base is the identity has no witness. The specification
//!   gives a constant for this case. No input is known that reaches it.
//! - The statement does not check the authentication tag of the ciphertext, the memo, or
//!   that the ephemeral key derives from `rseed`.
//! - The notes under `sinsemilla_commit` are those that Orchard's own circuit accepted. A
//!   hash that is undefined has no witness. Nor has a commitment whose hash is its
//!   blinding point or the negative of it, or whose blinding point is the identity.
//!   Orchard's circuit accepted those three. Meeting one of the first two needs a
//!   discrete logarithm relation, which nobody could find while the pool took notes.
//!   The third needs an `rcm` of zero, and this statement derives `rcm` by hashing
//!   `rseed` and `rho`.
//!
//! The rest of what [`super`] leaves open applies here too.
//!
//! [IronwoodJoinSplit]: super
//! [`static_tree`]: super::gadget::static_tree

use alloc::{format, vec::Vec};

use crate::backend::ff::Field;
use crate::backend::halo2_gadgets::{
    ecc::chip::SimplifiedSwuConfig,
    utilities::hinoki::{
        blake2b::DIGEST_WORDS, bound_words::BoundWordsConfig, hash_to_field::integers,
        reduction::CheckedWord, rigidity::Witness,
    },
};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error, Expression, Selector},
    poly::Rotation,
};
use crate::backend::pasta_curves::pallas::{self, Base as Fp, Scalar};
use crate::circuit::assign_free_advice;
use crate::constants::{KEY_DIVERSIFICATION_PERSONALIZATION, L_ORCHARD_BASE, OrchardCommitDomains};
use crate::keys::{Scope, SpendingKey};
use crate::note::{Note, Nullifier};
use crate::value::ValueSum;
use zcash_spec::PrfExpand;

use super::{
    gadget::{
        NOTES,
        static_tree::{Pool, StaticPath},
    },
    ironwood_joinsplit::{
        BALANCE_ROW, Cell, Config as SharedConfig, NULLIFIER_ROW, SIGHASH_BYTES, WORD_BYTES,
        commit_bases, derive_keys, instance_columns,
        note::{base_bits, point_bits},
        tree::RecoveryAnchor,
        viewing_keys,
    },
};

#[cfg(all(test, feature = "test-rigidity"))]
mod statement_tests;
#[cfg(not(all(test, feature = "test-rigidity")))]
use core::convert::identity as diversified_base;
#[cfg(all(test, feature = "test-rigidity"))]
use statement_tests::diversified_base;

pub(super) mod binary;
pub(super) mod proof;
#[cfg(feature = "recovery-circuit")]
mod testing;
#[cfg(all(test, feature = "recovery-circuit"))]
mod tests;
#[cfg(feature = "closed-pool-verification")]
pub(super) mod wallet;

#[cfg(feature = "recovery-circuit")]
pub use testing::OrchardRecoveryBenchmarkFixture;

/// The group whose hash to the base field `DiversifyHash^Orchard` uses.
const CURVE_ID: &str = "pallas";

/// The region with the field elements of an input that the binary relation hashes: the
/// coordinates of the ephemeral key and of the shared secret, the extracted commitment,
/// and `rho`.
const FIELDS_REGION: &str = "Orchard recovery fields";
const FIELDS: usize = 6;

/// The region with the words that the binary relation gives for an input: its value, the
/// digests for `psi` and `rcm`, and the integers for the diversified base.
const WORDS_REGION: &str = "Orchard recovery words";
const INPUT_WORDS: usize = 1 + 4 * DIGEST_WORDS;

/// The words of an input in [`WORDS_REGION`], from the note.
fn note_words(note: &Note) -> [u64; INPUT_WORDS] {
    let rseed = note.rseed().as_bytes();
    let rho = note.rho().to_bytes();
    let digest = |bytes: [u8; DIGEST_WORDS * WORD_BYTES]| -> [u64; DIGEST_WORDS] {
        core::array::from_fn(|i| u64::from_le_bytes(bytes.as_chunks().0[i]))
    };
    let diversifier = note.recipient().diversifier();
    let [first, second] = integers(
        KEY_DIVERSIFICATION_PERSONALIZATION,
        CURVE_ID,
        diversifier.as_array(),
    )
    .expect("the domain separator is short");
    let digests = [
        digest(PrfExpand::PSI.with(rseed, &rho)),
        digest(PrfExpand::ORCHARD_RCM.with(rseed, &rho)),
        first,
        second,
    ];
    let mut words = [0; INPUT_WORDS];
    words[0] = note.value().inner();
    words[1..].copy_from_slice(digests.as_flattened());
    words
}

/// The name of the gate of [`ZeroConfig`].
const ZERO_GATE: &str = "whether a value is zero";

/// The gate of whether a value is zero.
#[derive(Clone)]
struct ZeroConfig {
    enabled: Selector,
    value: Column<Advice>,
    inverse: Column<Advice>,
    is_zero: Column<Advice>,
}

impl ZeroConfig {
    /// Configure the gate over columns that allow copies.
    fn configure(
        meta: &mut ConstraintSystem<Fp>,
        [value, inverse, is_zero]: [Column<Advice>; 3],
    ) -> Self {
        let enabled = meta.selector();
        meta.create_gate(ZERO_GATE, |meta| {
            let enabled = meta.query_selector(enabled);
            let value = meta.query_advice(value, Rotation::cur());
            let inverse = meta.query_advice(inverse, Rotation::cur());
            let is_zero = meta.query_advice(is_zero, Rotation::cur());
            // A value that is not zero clears the bit, and zero sets it whatever the
            // inverse is.
            [
                enabled.clone() * value.clone() * is_zero.clone(),
                enabled * (Expression::Constant(Fp::ONE) - value * inverse - is_zero),
            ]
        });
        Self {
            enabled,
            value,
            inverse,
            is_zero,
        }
    }

    /// The bit that is set if `value` is zero.
    fn is_zero(&self, mut layouter: impl Layouter<Fp>, value: &Cell) -> Result<Cell, Error> {
        layouter.assign_region(
            || ZERO_GATE,
            |mut region| {
                self.enabled.enable(&mut region, 0)?;
                let value = value.copy_advice(|| "value", &mut region, self.value, 0)?;
                let inverse = region.witness(
                    || "inverse of a value",
                    self.inverse,
                    0,
                    || {
                        value
                            .value()
                            .map(|value| value.invert().unwrap_or(Fp::ZERO))
                    },
                )?;
                let product = value.value().copied() * inverse.value().copied();
                region.witness(
                    || "no value",
                    self.is_zero,
                    0,
                    || product.map(|product| Fp::ONE - product),
                )
            },
        )
    }
}

/// Configuration of a circuit that spends Orchard notes. `M` is the number of BLAKE2b lanes
/// that it has past the two for the keys.
#[derive(Clone)]
pub(super) struct Config<const M: usize = NOTES> {
    pub(super) shared: SharedConfig<NOTES, M>,
    swu: SimplifiedSwuConfig,
    words: BoundWordsConfig,
    zero: ZeroConfig,
}

impl<const M: usize> Config<M> {
    /// Configure the shared chips and those that open an [`InputNote`].
    pub(super) fn configure(meta: &mut ConstraintSystem<Fp>) -> Self {
        let shared = SharedConfig::configure::<true>(meta);
        let [swu @ .., _] = shared.advices;
        let swu = SimplifiedSwuConfig::configure(meta, swu);
        let [value, inverse, is_zero, ..] = shared.advices;
        Self {
            shared,
            swu,
            words: BoundWordsConfig::configure(meta),
            zero: ZeroConfig::configure(meta, [value, inverse, is_zero]),
        }
    }
}

/// The private inputs for one Orchard note.
pub(super) struct InputNote {
    pub(super) note: Value<Note>,
    /// The ephemeral key that the note was sent with.
    pub(super) epk: Value<pallas::Affine>,
    /// The scope of the incoming viewing key that the address of the note is under.
    pub(super) scope: Value<Scope>,
    /// The path from the leaf of the note to the anchor of the pool's tree.
    pub(super) path: Option<StaticPath>,
}

/// The standalone OrchardRecovery circuit, superseded by the key switch mechanism.
struct OrchardRecovery {
    /// The spending key that every input is under.
    sk: Value<SpendingKey>,
    inputs: [InputNote; NOTES],
}

impl<const M: usize> Config<M> {
    /// Open every input under the keys, and constrain the public nullifiers and balance.
    pub(super) fn spend(
        &self,
        mut layouter: impl Layouter<Fp>,
        inputs: &[InputNote],
        nk: &Cell,
        ivks: &[Cell; 2],
    ) -> Result<(), Error> {
        let shared = &self.shared;
        let mut values = Vec::with_capacity(inputs.len());
        for (index, input) in inputs.iter().enumerate() {
            let (nullifier, value) = input.open(
                self,
                layouter.namespace(|| format!("input {index}")),
                nk,
                ivks,
            )?;
            layouter.constrain_instance(nullifier.cell(), shared.primary, NULLIFIER_ROW + index)?;
            values.push(value);
        }
        shared.payment.balance.enforce(
            layouter.namespace(|| "Orchard balance"),
            &values,
            &[],
            BALANCE_ROW,
        )
    }
}

impl InputNote {
    /// Open the note under one of the shared incoming viewing keys, and return what it
    /// reveals as its nullifier, and its value.
    fn open<const M: usize>(
        &self,
        config: &Config<M>,
        mut layouter: impl Layouter<Fp>,
        nk: &Cell,
        ivks: &[Cell; 2],
    ) -> Result<(Cell, Cell), Error> {
        let Config {
            shared,
            swu,
            words,
            zero,
        } = config;
        let SharedConfig {
            reduction, curve, ..
        } = shared;

        // The binary relation computes these words from the decrypted note.
        let note_words = words.witness(
            layouter.namespace(|| "note words"),
            WORDS_REGION,
            self.note.as_ref().map(note_words),
        )?;
        let (value, digests) = note_words.split_first().expect("the value comes first");
        let ([psi, rcm, first, second], []) = digests.as_chunks::<DIGEST_WORDS>() else {
            unreachable!("four digests follow the value");
        };
        let rho = assign_free_advice(
            layouter.namespace(|| "rho"),
            shared.advices[0],
            self.note.as_ref().map(|note| note.rho().into_inner()),
        )?;

        // Diversified address integrity. `g_d` is the group hash of the diversifier.
        let mut map = |name: &'static str, integer: &[CheckedWord; DIGEST_WORDS]| {
            let mut layouter = layouter.namespace(|| name);
            let u = reduction.reduce::<Fp>(layouter.namespace(|| "field element"), integer)?;
            swu.map_to_curve(layouter.namespace(|| "map to curve"), reduction, &u)
        };
        let first = map("first point of gd", first)?;
        let second = map("second point of gd", second)?;
        let sum = curve.add(
            layouter.namespace(|| "group hash"),
            &first.into(),
            &second.into(),
        )?;
        let g_d = curve.nonidentity_point(
            layouter.namespace(|| "diversified base"),
            diversified_base(sum.point()),
        )?;
        layouter.assign_region(
            || "gd is the group hash",
            |mut region| {
                region.constrain_equal(g_d.x().cell(), sum.x().cell())?;
                region.constrain_equal(g_d.y().cell(), sum.y().cell())
            },
        )?;
        let ivk = shared.select_ivk(layouter.namespace(|| "input ivk"), self.scope, ivks)?;
        let pk_d =
            curve.multiply_variable_base_field(layouter.namespace(|| "[ivk] gd"), &g_d, &ivk)?;

        // The shared secret that encrypts the note.
        let epk = curve.nonidentity_point(layouter.namespace(|| "ephemeral key"), self.epk)?;
        let secret =
            curve.multiply_variable_base_field(layouter.namespace(|| "[ivk] epk"), &epk, &ivk)?;

        // Old note commitment integrity.
        let psi = reduction.reduce::<Fp>(layouter.namespace(|| "psi"), psi)?;
        let rcm = reduction.reduce::<Scalar>(layouter.namespace(|| "rcm"), rcm)?;
        let psi_bits = reduction.limb_bits(layouter.namespace(|| "psi bits"), &psi)?;
        let message = [
            point_bits(reduction, layouter.namespace(|| "encoded gd"), &g_d.into())?,
            point_bits(reduction, layouter.namespace(|| "encoded pkd"), &pk_d)?,
            reduction.limb_bits(
                layouter.namespace(|| "value bits"),
                core::slice::from_ref(value),
            )?,
            base_bits(reduction, layouter.namespace(|| "rho bits"), &rho)?,
            psi_bits[..L_ORCHARD_BASE].to_vec(),
        ]
        .concat();
        let blinder = reduction.limb_bits(layouter.namespace(|| "rcm bits"), &rcm)?;
        let (q, r) = commit_bases(OrchardCommitDomains::NoteCommit);
        let commitment = curve.sinsemilla_commit(
            layouter.namespace(|| "NoteCommit"),
            q,
            r,
            &message,
            &blinder,
        )?;

        // Nullifier integrity, for a note with a value. See the module for one without.
        let value = (**value).clone();
        let no_value = zero.is_zero(layouter.namespace(|| "no value"), &value)?;
        let psi = reduction.base_from_words(layouter.namespace(|| "psi"), &psi)?;
        let nullifier = shared.derive_nullifier(
            layouter.namespace(|| "nullifier"),
            nk,
            &rho,
            &psi,
            &commitment,
            Some(&no_value),
        )?;

        let fields: [Cell; FIELDS] = [
            epk.x(),
            epk.y(),
            secret.x(),
            secret.y(),
            commitment.x(),
            rho,
        ];
        layouter.assign_region(
            || FIELDS_REGION,
            |mut region| {
                for (row, field) in fields.iter().enumerate() {
                    field.copy_advice(|| "hashed field", &mut region, shared.membership, row)?;
                }
                Ok(())
            },
        )?;
        shared.root.bind(
            layouter.namespace(|| "recovery root"),
            self.path
                .as_ref()
                .and_then(|path| path.root(Pool::Orchard))
                .map_or_else(Value::unknown, Value::known),
            &value,
        )?;
        Ok((nullifier, value))
    }
}

impl Circuit<Fp> for OrchardRecovery {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            sk: Value::unknown(),
            inputs: core::array::from_fn(|_| InputNote {
                note: Value::unknown(),
                epk: Value::unknown(),
                scope: Value::unknown(),
                path: None,
            }),
        }
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        Config::configure(meta)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let shared = &config.shared;
        shared.input_hashes[0].load_table(&mut layouter)?;
        shared.curve.load(&mut layouter)?;
        let sk = self.sk.as_ref().map(|sk| *sk.to_bytes());
        let keys = derive_keys(shared, layouter.namespace(|| "shared keys"), sk)?;
        let (nk, ivks) = viewing_keys(shared, layouter.namespace(|| "viewing keys"), &keys, None)?;

        config.spend(layouter, &self.inputs, &nk, &ivks)
    }
}

/// Public inputs to the OrchardRecovery circuit.
struct Instance {
    /// The anchor of the static tree of the Orchard pool.
    anchor: RecoveryAnchor,
    /// What each input reveals: its Orchard nullifier, if it has a value.
    nullifiers: [Nullifier; NOTES],
    /// The transaction digest that the proof is made over.
    sighash: [u8; SIGHASH_BYTES],
    /// The value leaving the Orchard pool, which is never negative.
    orchard_balance: ValueSum,
}

impl Instance {
    /// The instance columns: the limbs of the anchor and then what each input reveals, the
    /// transaction digest, and the balance.
    fn to_halo2_instance(&self) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.extend(self.nullifiers.map(|nullifier| nullifier.inner()));
        instance_columns(primary, &self.sighash, &[self.orchard_balance])
    }
}
