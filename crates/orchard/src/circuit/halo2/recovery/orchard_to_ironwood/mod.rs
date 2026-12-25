//! A model of the OrchardToIronwood statement, which recovers the notes of the closed
//! Orchard pool into Ironwood.
//!
//! An Orchard note has no `rcm` that binds its fields, so its commitment alone does not
//! say which note it is once discrete logarithms are easy to find. This statement gets the
//! note from its ciphertext on the chain instead. The leaves of the pool's [`static_tree`]
//! hash each note commitment with its ephemeral key and ciphertext. For each input, the
//! circuit:
//!
//! - derives the key of the note ciphertext from the incoming viewing key and the
//!   ephemeral key, and so the diversifier, the value and the `rseed` of the note;
//! - derives the address, `psi` and `rcm` from those, and recomputes the commitment;
//! - checks the path of the leaf to the public anchor, unless the note has no value.
//!
//! The derivation of the keys and the output notes are those of the [IronwoodJoinSplit]
//! statement, except for the `rho` of an output. Two notes with one `rho` can share a
//! nullifier, and an Ironwood note takes its `rho` from an Ironwood nullifier. An Orchard
//! nullifier might equal one of those. So the `rho` here is a hash of the Orchard nullifier
//! to the x-coordinates of Pallas's quadratic twist, which no nullifier can be. Orchard and
//! Ironwood each have a public value balance.
//!
//! # Division between the relations
//!
//! `binary` holds every hash of an input, in one chain from the fields that it shares with
//! the Pallas relation. The Pallas relation holds the rest: the curve operations, the
//! reductions, both maps from hashes to x-coordinates, Poseidon and the balances. The
//! diversifier, `rseed`, the ciphertext and its key stay in the binary relation.
//!
//! # What the model leaves open
//!
//! - The specification is a draft. It leaves open the ZIP numbers in the hashes' domains,
//!   the height of the tree, and the numbers of inputs and outputs. The [`static_tree`]
//!   says how its hash differs from the specification's.
//! - An input whose output `rho` comes from a zero field element has no witness, nor does
//!   one whose diversified base is the identity. The specification gives constants for these
//!   cases. No input is known that reaches one.
//! - The statement does not check the authentication tag of the ciphertext, the memo, or
//!   that the ephemeral key derives from `rseed`.
//! - The notes under `sinsemilla_commit` are those that Orchard's own circuit accepted. A
//!   hash that is undefined has no witness.
//!
//! The rest of what [`super`] leaves open applies here too.
//!
//! [IronwoodJoinSplit]: super
//! [`static_tree`]: super::gadget::static_tree

use alloc::{format, vec::Vec};

use crate::backend::ff::{FromUniformBytes, PrimeField};
use crate::backend::halo2_gadgets::{
    ecc::chip::{SimplifiedSwuConfig, twist_abscissa},
    utilities::hinoki::{
        blake2b::DIGEST_WORDS, bound_words::BoundWordsConfig, hash_to_field::integers,
        reduction::CheckedWord,
    },
};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, ConstraintSystem, Error},
};
use crate::backend::pasta_curves::pallas::{self, Base as Fp, Scalar};
use crate::circuit::assign_free_advice;
use crate::constants::{KEY_DIVERSIFICATION_PERSONALIZATION, L_ORCHARD_BASE, OrchardCommitDomains};
use crate::keys::{Scope, SpendingKey};
use crate::note::{ExtractedNoteCommitment, Note, Nullifier, Rho};
use crate::value::ValueSum;
use zcash_spec::PrfExpand;

use super::{
    gadget::{
        NOTES,
        static_tree::{Pool, StaticPath},
    },
    ironwood_join_split::{
        BALANCE_ROW, Cell, Config as SharedConfig, NULLIFIER_ROW, OutputNote, SIGHASH_BYTES,
        WORD_BYTES, commit_bases, commitment_row, derive_keys,
        note::{base_bits, point_bits},
        public_columns,
        tree::RecoveryAnchor,
        viewing_keys,
    },
};

mod binary;
mod proof;
mod testing;
#[cfg(test)]
mod tests;

pub use testing::OrchardRecoveryBenchmarkFixture;

/// The group whose hash to the base field every hash to an x-coordinate uses.
const CURVE_ID: &str = "pallas";
/// The domain of the hash from a nullifier to an output `rho`. It stands for the number of
/// a ZIP that is not assigned yet.
const OUTPUT_RHO_DOMAIN: &str = "z.cash:ZIP-XXXX-rho";
/// The byte length of the pool identifier in the hash to an output `rho`.
const OUTPUT_RHO_POOL_BYTES: usize = 8;

/// The rows of the balance column.
const ORCHARD_BALANCE_ROW: usize = BALANCE_ROW;
const IRONWOOD_BALANCE_ROW: usize = ORCHARD_BALANCE_ROW + 1;
const BALANCES: usize = IRONWOOD_BALANCE_ROW + 1;

/// The region with the field elements of an input that the binary relation hashes: the
/// coordinates of the ephemeral key and of the shared secret, the extracted commitment,
/// `rho` and the nullifier.
const FIELDS_REGION: &str = "Orchard recovery fields";
const FIELDS: usize = 7;

/// The regions with the words that the binary relation gives for an input: its value, the
/// digests for `psi` and `rcm`, and the integers for the diversified base, then the integer
/// for the output `rho`.
const WORDS_REGION: &str = "Orchard recovery words";
const NOTE_WORDS: usize = 1 + 4 * DIGEST_WORDS;
const INPUT_WORDS: usize = NOTE_WORDS + DIGEST_WORDS;

/// The message of the hash from an Orchard nullifier to an output `rho`.
fn output_rho_message(nullifier: Fp) -> Vec<u8> {
    let mut message = Pool::Orchard.name().as_bytes().to_vec();
    message.resize(OUTPUT_RHO_POOL_BYTES, 0);
    message.extend_from_slice(&nullifier.to_repr());
    message
}

/// The integer that the hash from an Orchard nullifier to an output `rho` reduces.
fn output_rho_integer(nullifier: Fp) -> [u64; DIGEST_WORDS] {
    integers(OUTPUT_RHO_DOMAIN, CURVE_ID, &output_rho_message(nullifier))
        .expect("the domain separator is short")[0]
}

/// The `rho` of the output that takes the place of the Orchard note with `nullifier`, or
/// `None` if the hash is zero.
fn output_rho(nullifier: &Nullifier) -> Option<Rho> {
    let mut bytes = [0; DIGEST_WORDS * WORD_BYTES];
    let integer = output_rho_integer(nullifier.inner());
    for (bytes, word) in bytes.as_chunks_mut().0.iter_mut().zip(integer) {
        *bytes = word.to_le_bytes();
    }
    let rho = twist_abscissa(Fp::from_uniform_bytes(&bytes))?;
    Rho::from_bytes(&rho.to_repr()).into_option()
}

/// The first words of an input in [`WORDS_REGION`], from the note.
fn note_words(note: &Note) -> [u64; NOTE_WORDS] {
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
    let mut words = [0; NOTE_WORDS];
    words[0] = note.value().inner();
    words[1..].copy_from_slice(digests.as_flattened());
    words
}

/// Configuration of the OrchardToIronwood circuit.
#[derive(Clone)]
struct Config {
    shared: SharedConfig<NOTES>,
    swu: SimplifiedSwuConfig,
    words: BoundWordsConfig,
}

/// The private inputs for one Orchard note.
struct InputNote {
    note: Value<Note>,
    /// The ephemeral key that the note was sent with.
    epk: Value<pallas::Affine>,
    /// The scope of the incoming viewing key that the address of the note is under.
    scope: Value<Scope>,
    /// The path from the leaf of the note to the anchor of the pool's tree.
    path: Option<StaticPath>,
}

/// The OrchardToIronwood circuit, with its private inputs.
struct OrchardToIronwood {
    /// The spending key that every input is under.
    sk: Value<SpendingKey>,
    inputs: [InputNote; NOTES],
    outputs: [OutputNote; NOTES],
}

/// What an input gives to the rest of the statement.
struct OpenedNote {
    nullifier: Cell,
    value: Cell,
    /// The `rho` of the output at the same index.
    output_rho: Cell,
}

impl InputNote {
    /// Open the note under one of the shared incoming viewing keys.
    fn open(
        &self,
        config: &Config,
        mut layouter: impl Layouter<Fp>,
        nk: &Cell,
        ivks: &[Cell; 2],
    ) -> Result<OpenedNote, Error> {
        let Config { shared, swu, words } = config;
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
        let g_d =
            curve.nonidentity_point(layouter.namespace(|| "diversified base"), sum.point())?;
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

        // Nullifier integrity.
        let psi = reduction.base_from_words(layouter.namespace(|| "psi"), &psi)?;
        let nullifier = shared.derive_nullifier(
            layouter.namespace(|| "nullifier"),
            nk,
            &rho,
            &psi,
            &commitment,
        )?;

        let fields: [Cell; FIELDS] = [
            epk.x(),
            epk.y(),
            secret.x(),
            secret.y(),
            commitment.x(),
            rho,
            nullifier.clone(),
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
        let value = (**value).clone();
        shared.root.bind(
            layouter.namespace(|| "recovery root"),
            self.path
                .as_ref()
                .and_then(|path| path.root(Pool::Orchard))
                .map_or_else(Value::unknown, Value::known),
            &value,
        )?;

        let integer = words.witness(
            layouter.namespace(|| "output rho words"),
            WORDS_REGION,
            nullifier.value().copied().map(output_rho_integer),
        )?;
        let u = reduction.reduce::<Fp>(layouter.namespace(|| "output rho hash"), &integer)?;
        let u = reduction.base_from_words(layouter.namespace(|| "output rho hash"), &u)?;
        let output_rho = swu.map_to_twist(layouter.namespace(|| "output rho"), &u)?;
        Ok(OpenedNote {
            nullifier,
            value,
            output_rho,
        })
    }
}

impl Circuit<Fp> for OrchardToIronwood {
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
            outputs: core::array::from_fn(|_| OutputNote::unknown()),
        }
    }

    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let shared = SharedConfig::configure::<true>(meta);
        let [swu @ .., _] = shared.advices;
        let swu = SimplifiedSwuConfig::configure(meta, swu);
        Config {
            shared,
            swu,
            words: BoundWordsConfig::configure(meta),
        }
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
        let (nk, ivks) = viewing_keys(shared, layouter.namespace(|| "viewing keys"), &keys)?;

        let mut inputs = Vec::with_capacity(NOTES);
        let mut outputs = Vec::with_capacity(NOTES);
        for (index, (input, output)) in self.inputs.iter().zip(&self.outputs).enumerate() {
            let input = input.open(
                &config,
                layouter.namespace(|| format!("input {index}")),
                &nk,
                &ivks,
            )?;
            layouter.constrain_instance(
                input.nullifier.cell(),
                shared.primary,
                NULLIFIER_ROW + index,
            )?;
            inputs.push(input.value);

            let (commitment, value) = output.commit(
                shared,
                layouter.namespace(|| format!("output {index}")),
                &input.output_rho,
                &shared.output_hashes[index],
            )?;
            layouter.constrain_instance(
                commitment.cell(),
                shared.primary,
                commitment_row(NOTES) + index,
            )?;
            outputs.push(value);
        }

        let balance = &shared.payment.balance;
        balance.enforce(
            layouter.namespace(|| "Orchard balance"),
            &inputs,
            &[],
            ORCHARD_BALANCE_ROW,
        )?;
        balance.enforce(
            layouter.namespace(|| "Ironwood balance"),
            &[],
            &outputs,
            IRONWOOD_BALANCE_ROW,
        )
    }
}

/// Public inputs to the OrchardToIronwood circuit.
struct Instance {
    /// The anchor of the static tree of the Orchard pool.
    anchor: RecoveryAnchor,
    /// The Orchard nullifier of each input.
    nullifiers: [Nullifier; NOTES],
    /// The extracted commitment of each Ironwood output.
    commitments: [ExtractedNoteCommitment; NOTES],
    /// The transaction digest that the proof is made over.
    sighash: [u8; SIGHASH_BYTES],
    /// The value leaving the Orchard pool.
    orchard_balance: ValueSum,
    /// The value leaving the Ironwood pool, which is never positive.
    ironwood_balance: ValueSum,
}

impl Instance {
    fn to_halo2_instance(&self) -> Vec<Vec<Fp>> {
        let mut balances = [ValueSum::zero(); BALANCES];
        balances[ORCHARD_BALANCE_ROW] = self.orchard_balance;
        balances[IRONWOOD_BALANCE_ROW] = self.ironwood_balance;
        public_columns(
            self.anchor,
            &self.nullifiers,
            &self.commitments,
            &self.sighash,
            &balances,
        )
    }
}
