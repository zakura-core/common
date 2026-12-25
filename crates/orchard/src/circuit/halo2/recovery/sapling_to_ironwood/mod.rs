//! A model of the SaplingToIronwood statement, which recovers the notes of the closed
//! Sapling pool into Ironwood.
//!
//! A Sapling note commitment is a Pedersen commitment, which opens to any note once
//! discrete logarithms are easy to find. This statement gets the note from its ciphertext
//! on the chain instead. The leaves of the pool's [`static_tree`] hash each note
//! commitment with its ephemeral key and ciphertext. Once, the circuit derives the spend
//! authorizing key by hashing, from a spending key or by one step of ZIP 32 from a
//! parent's key, unless the statement is [pre-quantum](#pre-quantum-statements). For each
//! input, it:
//!
//! - takes a nullifier deriving key in the subgroup, and derives the incoming viewing key;
//! - derives the key of the note ciphertext from that key and the ephemeral key, and so
//!   the lead byte, the diversifier, the value and the `rseed` of the note;
//! - derives the diversified base, the transmission key and `rcm` from those, and
//!   recomputes the commitment;
//! - checks the path of the leaf to the public anchor, unless the note has no value;
//! - derives the nullifier, which is public. That of a note with a value is its Sapling
//!   nullifier.
//!
//! The output notes are those of the [IronwoodJoinSplit] statement, with the `rho` of
//! [`output_rho`](mod@output_rho). Sapling and Ironwood each have a public value balance.
//!
//! # Pre-quantum statements
//!
//! A user can have a spend authorizing key and not the secret it derives from, such as an
//! extended spending key that was exported without its wallet's seed. A public flag marks a
//! statement that takes the key itself. Whoever can find discrete logarithms and has a
//! note's full viewing key can make such a statement for it, so consensus has to limit the
//! total that they take out of the Sapling pool, which is the sum of their public Sapling
//! balances. The flag does not affect the balances: an address still fixes the viewing key
//! and the nullifier of its notes. The key cannot be zero, as the spend validating key of a
//! Sapling spend cannot be the identity.
//!
//! # Division between the relations
//!
//! Hinoki proves relations over the Pallas base field, and Sapling's curve, Jubjub, is
//! over another field. The Pallas relation holds Jubjub's arithmetic on limbs of that
//! field, through [`EdwardsConfig`], with the output notes, the reductions and the
//! balances. `binary` holds every hash of the key derivation and of an input, the
//! selections between the two derivations and between the two lead bytes, and every
//! comparison. The relations share the bits of each scalar, as the digits that select
//! points, and the encoding of each point that is hashed, as its coordinates below the
//! modulus.
//!
//! # What the model leaves open
//!
//! - The specification is a draft. It leaves open the ZIP numbers in the hashes' domains,
//!   the height of the tree, the numbers of inputs and outputs, and which lead byte is
//!   allowed at which position. This model allows both everywhere. The [`static_tree`]
//!   says how its hash differs from the specification's.
//! - The specification has a limit on the Sapling balance of each statement as a public
//!   input, and no flag. Here the limit on pre-quantum statements is for consensus to keep.
//! - An ephemeral key or a diversified base that is not encoded canonically in its leaf
//!   or its hash has no witness, as in the protocol since NU5 (ZIP 216). What the
//!   statement needs of points of small order is not settled.
//! - An input without a value proves no membership, so that a recovery can have fewer
//!   notes than inputs, and its nullifier deriving key is a witness. The specification
//!   gives it a Sapling nullifier all the same. This model hashes its nullifier under a
//!   personalization of its own, so that it cannot be the nullifier of a note of another
//!   key. See `NO_VALUE_NF_BYTE` in `native`.
//! - An input whose output `rho` comes from a zero field element has no witness. The
//!   specification gives a constant for this case. No input is known that reaches it.
//! - The statement does not check the authentication tag of the ciphertext, the memo, or
//!   that the ephemeral key derives from `rseed`.
//!
//! The rest of what [`super`] leaves open applies here too.
//!
//! [IronwoodJoinSplit]: super
//! [`static_tree`]: super::gadget::static_tree

use alloc::{format, vec::Vec};

use jubjub::{AffinePoint, Fq, Fr};

use crate::backend::ff::PrimeField;
use crate::backend::halo2_gadgets::{
    ecc::chip::SimplifiedSwuConfig,
    utilities::hinoki::{
        blake2b::{DIGEST_WORDS, binary::message_bits},
        bound_words::BoundWordsConfig,
        edwards::{Edwards, EdwardsConfig, EdwardsPoint, FIXED_WINDOW, VARIABLE_WINDOW},
        reduction::CheckedWord,
        rigidity::Witness,
    },
};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    plonk::{Circuit, ConstraintSystem, Error},
};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::note::{ExtractedNoteCommitment, Rho};
use crate::value::ValueSum;

use super::{
    gadget::{NOTES, output_rho, static_tree::Pool},
    ironwood_join_split::{
        BALANCE_ROW, Cell, Config as SharedConfig, FIELD_BYTES, FIELD_WORDS, NULLIFIER_ROW,
        OutputNote, SIGHASH_BYTES, instance_columns,
        tree::{ROOT_LIMBS, RecoveryAnchor},
    },
};

mod binary;
mod native;
mod proof;
mod testing;
#[cfg(test)]
mod tests;

pub use testing::SaplingRecoveryBenchmarkFixture;

use native::{
    Bases, IVK_DIGITS, InputNote, Opened, POSITION_DIGITS, SCALAR_DIGITS, SpendAuthority, digits,
    scalar_digits, words,
};

// The rows of the primary column after the anchor: the limbs of each nullifier, the
// commitment of each output, and the pre-quantum flag.
const COMMITMENT_ROW: usize = NULLIFIER_ROW + NOTES * ROOT_LIMBS;
const PRE_QUANTUM_ROW: usize = COMMITMENT_ROW + NOTES;

/// The rows of the balance column.
const SAPLING_BALANCE_ROW: usize = BALANCE_ROW;
const IRONWOOD_BALANCE_ROW: usize = SAPLING_BALANCE_ROW + 1;
const BALANCES: usize = IRONWOOD_BALANCE_ROW + 1;

// The regions whose cells the binary relation binds, in the order in which the circuit
// assigns them.

/// A coordinate below the modulus of Jubjub's base field, of a point that is hashed.
const COORDINATE_REGION: &str = "Sapling recovery coordinate";
/// The digits of `ivk`.
const VARIABLE_DIGITS_REGION: &str = "Sapling recovery variable base digits";
/// The digits of `ask`, of a note commitment, and of a position.
const FIXED_DIGITS_REGION: &str = "Sapling recovery fixed base digits";
/// The words of each hash that the Pallas relation reduces, of each scalar that it gives
/// back, and of a value.
const WORDS_REGION: &str = "Sapling recovery words";
/// The limbs of a nullifier.
const NULLIFIER_REGION: &str = "Sapling recovery nullifier";
/// The flag of a pre-quantum statement.
const PRE_QUANTUM_REGION: &str = "Sapling recovery pre-quantum flag";
/// A cell that is one. The binary relation binds it to the conjunction of its conditions.
const CONDITIONS_REGION: &str = "Sapling recovery conditions";

/// The `rho` of the output that takes the place of the Sapling note with `nullifier`, or
/// `None` if the hash is zero.
fn output_rho(nullifier: &[u8; FIELD_BYTES]) -> Option<Rho> {
    output_rho::output_rho(Pool::Sapling, nullifier)
}

/// The limbs of a nullifier, as public inputs. A nullifier is as long as an anchor, and has
/// the limbs of one.
fn nullifier_limbs(nullifier: [u8; FIELD_BYTES]) -> [Fp; ROOT_LIMBS] {
    RecoveryAnchor { root: nullifier }.limbs()
}

/// Configuration of the SaplingToIronwood circuit.
#[derive(Clone)]
struct Config {
    shared: SharedConfig<NOTES>,
    swu: SimplifiedSwuConfig,
    words: BoundWordsConfig,
    edwards: EdwardsConfig<Fq>,
}

impl Config {
    /// Reduce a hash modulo the order of Jubjub's subgroup, and give the binary relation
    /// the scalar, whose digits it binds.
    fn to_scalar(
        &self,
        mut layouter: impl Layouter<Fp>,
        hash: &[CheckedWord; DIGEST_WORDS],
    ) -> Result<(), Error> {
        let reduction = &self.shared.reduction;
        let scalar = reduction.reduce::<Fr>(layouter.namespace(|| "reduce"), hash)?;
        let mut values = Value::known([0; FIELD_WORDS]);
        for (index, word) in scalar.iter().enumerate() {
            values = values.zip(word.value()).map(|(mut values, word)| {
                values[index] = words::<1>(&word.to_repr())[0];
                values
            });
        }
        let copies = self
            .words
            .witness(layouter.namespace(|| "scalar"), WORDS_REGION, values)?;
        layouter.assign_region(
            || "the scalar is the reduced hash",
            |mut region| {
                for (copy, word) in copies.iter().zip(scalar.iter()) {
                    region.constrain_equal(copy.cell(), word.cell())?;
                }
                Ok(())
            },
        )
    }
}

/// Give the binary relation the encoding of a point.
fn encode(
    edwards: &Edwards<Fq>,
    mut layouter: impl Layouter<Fp>,
    point: &EdwardsPoint,
) -> Result<(), Error> {
    for coordinate in [point.u(), point.v()] {
        edwards.canonical(
            layouter.namespace(|| "coordinate"),
            COORDINATE_REGION,
            coordinate,
        )?;
    }
    Ok(())
}

/// Witness a point that the binary relation hashes, as its encoding.
fn encoded(
    edwards: &Edwards<Fq>,
    mut layouter: impl Layouter<Fp>,
    point: Value<AffinePoint>,
) -> Result<EdwardsPoint, Error> {
    let u = edwards.bound_coordinate(
        layouter.namespace(|| "u"),
        COORDINATE_REGION,
        point.map(|point| point.get_u()),
    )?;
    let v = edwards.bound_coordinate(
        layouter.namespace(|| "v"),
        COORDINATE_REGION,
        point.map(|point| point.get_v()),
    )?;
    edwards.point(layouter.namespace(|| "point"), u, v)
}

/// The multiple of a point by the cofactor of Jubjub.
fn clear_cofactor(
    edwards: &Edwards<Fq>,
    mut layouter: impl Layouter<Fp>,
    point: &EdwardsPoint,
) -> Result<EdwardsPoint, Error> {
    let mut point = point.clone();
    for _ in 0..3 {
        point = edwards.double(layouter.namespace(|| "double"), &point)?;
    }
    Ok(point)
}

/// The SaplingToIronwood circuit, with its private inputs.
struct SaplingToIronwood {
    /// Whether the statement takes `ask` without its derivation.
    pre_quantum: Value<bool>,
    authority: Value<SpendAuthority>,
    /// Each input note, with what the statement derives for it.
    inputs: [Value<(InputNote, Opened)>; NOTES],
    outputs: [OutputNote; NOTES],
}

/// What an input gives to the rest of the statement.
struct OpenedNote {
    nullifier: [Cell; ROOT_LIMBS],
    value: Cell,
    /// The `rho` of the output at the same index.
    output_rho: Cell,
}

impl SaplingToIronwood {
    /// The circuit that recovers `inputs` under `authority`, or `None` if one of them
    /// does not open.
    fn new(
        authority: SpendAuthority,
        inputs: [InputNote; NOTES],
        outputs: [OutputNote; NOTES],
    ) -> Option<Self> {
        let ak = authority.ak();
        let [first, second] = inputs.map(|input| {
            let opened = input.open(&ak)?;
            Some(Value::known((input, opened)))
        });
        Some(Self {
            pre_quantum: Value::known(matches!(authority, SpendAuthority::Underived(_))),
            authority: Value::known(authority),
            inputs: [first?, second?],
            outputs,
        })
    }

    /// Spend authority: give the binary relation the flag that says whether `ask` has to be
    /// derived, what it needs to derive it by hashing, and `ak`.
    fn derive_ak(
        &self,
        config: &Config,
        mut layouter: impl Layouter<Fp>,
        edwards: &Edwards<Fq>,
    ) -> Result<(), Error> {
        let shared = &config.shared;
        let pre_quantum = layouter.assign_region(
            || PRE_QUANTUM_REGION,
            |mut region| {
                region.witness(
                    || "pre-quantum flag",
                    shared.membership,
                    0,
                    || self.pre_quantum.map(|flag| Fp::from(u64::from(flag))),
                )
            },
        )?;
        layouter.constrain_instance(pre_quantum.cell(), shared.primary, PRE_QUANTUM_ROW)?;

        let derived = self.authority.as_ref().map(SpendAuthority::ask);
        let hash = config.words.witness(
            layouter.namespace(|| "ask hash"),
            WORDS_REGION,
            derived.map(|(hash, _)| words(&hash)),
        )?;
        config.to_scalar(layouter.namespace(|| "reduced ask hash"), &hash)?;
        let digits = edwards.fixed_digits(
            layouter.namespace(|| "ask digits"),
            FIXED_DIGITS_REGION,
            SCALAR_DIGITS,
            derived.map(|(_, ask)| scalar_digits(&ask)),
        )?;
        let ak = edwards.fixed_sum(layouter.namespace(|| "ak"), &Bases::get().spend, &digits)?;
        // Sapling refuses an `ak` of small order. This one is a multiple of a generator of
        // the subgroup, so that leaves the identity, which a pre-quantum statement could
        // reach with an `ask` of zero.
        edwards.nonzero(layouter.namespace(|| "ak is not the identity"), ak.u())?;
        encode(edwards, layouter.namespace(|| "encoded ak"), &ak)
    }

    /// Open one note under the incoming viewing key of `ak` and its own `nk`.
    fn open(
        &self,
        index: usize,
        config: &Config,
        mut layouter: impl Layouter<Fp>,
        edwards: &Edwards<Fq>,
    ) -> Result<OpenedNote, Error> {
        let Config {
            shared, swu, words, ..
        } = config;
        let note = self.inputs[index].as_ref();
        let input = note.map(|(input, _)| input);
        let opened = note.map(|(_, opened)| opened);
        // The nullifier deriving key is in the subgroup.
        let pre_nk = input.map(|input| input.pre_nk);
        let u = edwards.coordinate(
            layouter.namespace(|| "pre_nk u"),
            pre_nk.map(|point| point.get_u()),
        )?;
        let v = edwards.coordinate(
            layouter.namespace(|| "pre_nk v"),
            pre_nk.map(|point| point.get_v()),
        )?;
        let pre_nk = edwards.point(layouter.namespace(|| "pre_nk"), u, v)?;
        let nk = clear_cofactor(edwards, layouter.namespace(|| "nk"), &pre_nk)?;
        encode(edwards, layouter.namespace(|| "encoded nk"), &nk)?;

        // The binary relation hashes `ak` and `nk` to these digits of `ivk`.
        let ivk = edwards.variable_digits(
            layouter.namespace(|| "ivk digits"),
            VARIABLE_DIGITS_REGION,
            IVK_DIGITS,
            opened.map(|opened| {
                digits(
                    message_bits(&opened.ivk.to_repr()),
                    VARIABLE_WINDOW,
                    IVK_DIGITS,
                )
            }),
        )?;

        // The shared secret that encrypts the note.
        let epk = encoded(
            edwards,
            layouter.namespace(|| "ephemeral key"),
            opened.map(|opened| opened.epk),
        )?;
        let secret = edwards.mul(layouter.namespace(|| "[ivk] epk"), &epk, &ivk)?;
        let secret = clear_cofactor(edwards, layouter.namespace(|| "shared secret"), &secret)?;
        encode(
            edwards,
            layouter.namespace(|| "encoded shared secret"),
            &secret,
        )?;

        // The diversified base is the group hash of the diversifier.
        let hashed = encoded(
            edwards,
            layouter.namespace(|| "hash of the diversifier"),
            opened.map(|opened| opened.hashed),
        )?;
        let g_d = clear_cofactor(edwards, layouter.namespace(|| "gd"), &hashed)?;
        edwards.nonzero(layouter.namespace(|| "gd is not the identity"), g_d.u())?;
        encode(edwards, layouter.namespace(|| "encoded gd"), &g_d)?;

        // Diversified address integrity. The address is in the subgroup, so `ivk` is not
        // zero if it is not the identity.
        let pk_d = edwards.mul(layouter.namespace(|| "[ivk] gd"), &g_d, &ivk)?;
        edwards.nonzero(layouter.namespace(|| "ivk is not zero"), pk_d.u())?;
        encode(edwards, layouter.namespace(|| "encoded pkd"), &pk_d)?;

        // The binary relation gives the value, and the integer that `rcm` reduces.
        let note_words: [_; 1 + DIGEST_WORDS] = words.witness(
            layouter.namespace(|| "note words"),
            WORDS_REGION,
            note.map(|(input, opened)| {
                let mut words = [input.value; 1 + DIGEST_WORDS];
                words[1..].copy_from_slice(&native::words::<DIGEST_WORDS>(&opened.rcm_integer));
                words
            }),
        )?;
        let (value, rcm) = note_words.split_first().expect("the value comes first");
        let rcm = rcm.try_into().expect("the words of an integer");
        config.to_scalar(layouter.namespace(|| "rcm"), rcm)?;

        // Old note commitment integrity.
        let bases = Bases::get();
        let commit = edwards.fixed_digits(
            layouter.namespace(|| "NoteCommit digits"),
            FIXED_DIGITS_REGION,
            bases.commit.len(),
            note.map(|(input, opened)| input.commit_digits(opened)),
        )?;
        let cm = edwards.fixed_sum(layouter.namespace(|| "NoteCommit"), &bases.commit, &commit)?;
        edwards.canonical(
            layouter.namespace(|| "extracted commitment"),
            COORDINATE_REGION,
            cm.u(),
        )?;

        // Nullifier integrity. The binary relation hashes `nk` and this point.
        let position = edwards.fixed_digits(
            layouter.namespace(|| "position digits"),
            FIXED_DIGITS_REGION,
            POSITION_DIGITS,
            input.map(|input| {
                digits(
                    message_bits(&input.path.position.to_le_bytes()),
                    FIXED_WINDOW,
                    POSITION_DIGITS,
                )
            }),
        )?;
        let mask =
            edwards.fixed_sum(layouter.namespace(|| "[pos] J"), &bases.position, &position)?;
        let mask = edwards.operand(layouter.namespace(|| "mask"), &mask)?;
        let rho = edwards.add(layouter.namespace(|| "mixing hash"), &cm, &mask)?;
        encode(edwards, layouter.namespace(|| "encoded mixing hash"), &rho)?;

        let value = (**value).clone();
        shared.root.bind(
            layouter.namespace(|| "recovery root"),
            input.and_then(|input| {
                let root = input.path.root(Pool::Sapling);
                root.map_or_else(Value::unknown, Value::known)
            }),
            &value,
        )?;
        let limbs = opened
            .map(|opened| nullifier_limbs(opened.nullifier))
            .transpose_array();
        let nullifier = layouter.assign_region(
            || NULLIFIER_REGION,
            |mut region| {
                let mut cells = Vec::with_capacity(ROOT_LIMBS);
                for (row, limb) in limbs.iter().enumerate() {
                    cells.push(region.witness(
                        || "nullifier limb",
                        shared.membership,
                        row,
                        || *limb,
                    )?);
                }
                Ok(cells.try_into().expect("every limb"))
            },
        )?;

        let integer = words.witness(
            layouter.namespace(|| "output rho words"),
            WORDS_REGION,
            opened.map(|opened| output_rho::integer(Pool::Sapling, &opened.nullifier)),
        )?;
        let output_rho = output_rho::map(
            &shared.reduction,
            swu,
            layouter.namespace(|| "output rho"),
            &integer,
        )?;
        Ok(OpenedNote {
            nullifier,
            value,
            output_rho,
        })
    }
}

impl Circuit<Fp> for SaplingToIronwood {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            pre_quantum: Value::unknown(),
            authority: Value::unknown(),
            inputs: core::array::from_fn(|_| Value::unknown()),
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
            edwards: EdwardsConfig::configure(meta, native::edwards_d()),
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
        let edwards = config
            .edwards
            .load(layouter.namespace(|| "Jubjub constants"))?;
        self.derive_ak(&config, layouter.namespace(|| "ak"), &edwards)?;

        let mut inputs = Vec::with_capacity(NOTES);
        let mut outputs = Vec::with_capacity(NOTES);
        for (index, output) in self.outputs.iter().enumerate() {
            let input = self.open(
                index,
                &config,
                layouter.namespace(|| format!("input {index}")),
                &edwards,
            )?;
            for (limb, cell) in input.nullifier.iter().enumerate() {
                let row = NULLIFIER_ROW + index * ROOT_LIMBS + limb;
                layouter.constrain_instance(cell.cell(), shared.primary, row)?;
            }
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
                COMMITMENT_ROW + index,
            )?;
            outputs.push(value);
        }

        let balance = &shared.payment.balance;
        balance.enforce(
            layouter.namespace(|| "Sapling balance"),
            &inputs,
            &[],
            SAPLING_BALANCE_ROW,
        )?;
        balance.enforce(
            layouter.namespace(|| "Ironwood balance"),
            &[],
            &outputs,
            IRONWOOD_BALANCE_ROW,
        )?;
        layouter.assign_region(
            || CONDITIONS_REGION,
            |mut region| {
                // A witness that is then fixed, so that a test can lie about it.
                let one = || Value::known(Fp::one());
                let hold = region.witness(|| "hold", shared.membership, 0, one)?;
                region.constrain_constant(hold.cell(), Fp::one())
            },
        )
    }
}

/// Public inputs to the SaplingToIronwood circuit.
struct Instance {
    /// The anchor of the static tree of the Sapling pool.
    anchor: RecoveryAnchor,
    /// The Sapling nullifier of each input.
    nullifiers: [[u8; FIELD_BYTES]; NOTES],
    /// The extracted commitment of each Ironwood output.
    commitments: [ExtractedNoteCommitment; NOTES],
    /// Whether the statement takes a spend authorizing key without its derivation. Consensus
    /// has to limit the total of `sapling_balance` over these.
    pre_quantum: bool,
    /// The transaction digest that the proof is made over.
    sighash: [u8; SIGHASH_BYTES],
    /// The value leaving the Sapling pool.
    sapling_balance: ValueSum,
    /// The value leaving the Ironwood pool, which is never positive.
    ironwood_balance: ValueSum,
}

impl Instance {
    /// The instance columns: the limbs of the anchor and of each nullifier, the commitments
    /// and then the pre-quantum flag, the transaction digest, and the balances.
    fn to_halo2_instance(&self) -> Vec<Vec<Fp>> {
        let mut primary = self.anchor.limbs().to_vec();
        primary.extend(self.nullifiers.iter().flat_map(|nf| nullifier_limbs(*nf)));
        primary.extend(self.commitments.iter().map(|cmx| cmx.inner()));
        primary.push(Fp::from(u64::from(self.pre_quantum)));
        let mut balances = [ValueSum::zero(); BALANCES];
        balances[SAPLING_BALANCE_ROW] = self.sapling_balance;
        balances[IRONWOOD_BALANCE_ROW] = self.ironwood_balance;
        instance_columns(primary, &self.sighash, &balances)
    }
}
